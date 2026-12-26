//! Comments as HTML. They are written as Markdown of the smallest kind: paragraphs, lists, headings, blocks of code, and code between backquotes. All
//! else stands there as it is written.

/// `text` as it can stand in HTML, also in an attribute.
pub fn html(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            c => out.push(c),
        }
    }
    out
}

/// A part of a comment.
enum Part<'a> {
    Paragraph(Vec<&'a str>),
    Heading(&'a str),
    Items(Vec<Vec<&'a str>>),
    /// The word behind the backquotes, and the lines.
    Code(&'a str, Vec<&'a str>),
}

fn item(line: &str) -> Option<&str> {
    let line = line.trim_start();
    let digits = line.trim_start_matches(|c: char| c.is_ascii_digit());
    let numbered = if digits.len() < line.len() { digits.strip_prefix(". ") } else { None };
    line.strip_prefix("- ").or_else(|| line.strip_prefix("* ")).or(numbered)
}

fn parts(text: &str) -> Vec<Part<'_>> {
    let mut out = Vec::new();
    // Whether the last part can go on in the next line.
    let mut open = false;
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        if let Some(word) = line.trim_start().strip_prefix("```") {
            let code = lines.by_ref().take_while(|l| l.trim() != "```").collect();
            out.push(Part::Code(word.trim(), code));
            open = false;
        } else if line.trim().is_empty() {
            open = false;
        } else if let Some(h) = line.strip_prefix('#').map(|h| h.trim_start_matches('#')).and_then(|h| h.strip_prefix(' ')) {
            out.push(Part::Heading(h));
            open = false;
        } else if let Some(i) = item(line) {
            match out.last_mut() {
                Some(Part::Items(all)) => all.push(vec![i]),
                _ => out.push(Part::Items(vec![vec![i]])),
            }
            open = true;
        } else {
            match out.last_mut() {
                Some(Part::Paragraph(lines)) if open => lines.push(line.trim()),
                Some(Part::Items(all)) if open => all.last_mut().into_iter().for_each(|i| i.push(line.trim())),
                _ => out.push(Part::Paragraph(vec![line.trim()])),
            }
            open = true;
        }
    }
    out
}

/// A line of text, with `link` for a name between backquotes: it gives the address of its place, if it has one.
fn inline(text: &str, link: &dyn Fn(&str) -> Option<String>) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some((before, (code, after))) = rest.split_once('`').and_then(|(b, r)| Some((b, r.split_once('`')?))) {
        out += &html(before);
        // `f(x)` is about `f`.
        let name = code.split('(').next().unwrap_or(code);
        out += &match link(name) {
            Some(to) => format!("<a href=\"{}\"><code>{}</code></a>", html(&to), html(code)),
            None => format!("<code>{}</code>", html(code)),
        };
        rest = after;
    }
    out + &html(rest)
}

/// A comment. What gives code its links is `link`.
pub fn to_html(text: &str, link: &dyn Fn(&str) -> Option<String>) -> String {
    let mut out = String::new();
    for p in parts(text) {
        out += &match p {
            Part::Paragraph(lines) => format!("<p>{}</p>\n", inline(&lines.join(" "), link)),
            Part::Heading(h) => format!("<h4>{}</h4>\n", inline(h, link)),
            Part::Items(all) => {
                let all: String = all.iter().map(|i| format!("<li>{}</li>\n", inline(&i.join(" "), link))).collect();
                format!("<ul>\n{all}</ul>\n")
            }
            Part::Code(word, lines) => {
                let class = if word == "vow" { "example" } else { "output" };
                format!("<pre class=\"{class}\"><code>{}</code></pre>\n", html(&lines.join("\n")))
            }
        };
    }
    out
}

/// The first sentence, for a list.
pub fn first_sentence(text: &str) -> String {
    let Some(Part::Paragraph(lines)) = parts(text).into_iter().next() else { return String::new() };
    let text = lines.join(" ");
    let ends = text.match_indices(['.', ':']).map(|(i, _)| i + 1).find(|i| text[*i..].starts_with(' ') || text.len() == *i);
    // Not between backquotes.
    match ends {
        Some(i) if text[..i].matches('`').count() % 2 == 0 => text[..i].trim_end_matches(':').to_string(),
        _ => text,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_comment_becomes_html_and_nothing_in_it_is_html() {
        let text =
            "Takes `f(x)` <b>apart</b>. And\nmore.\n\n- one\n  goes on\n- `two`\n\n# Head\n```vow\nlet a = b < c;\n\n```\nThe `end & `.";
        let link = |n: &str| (n == "f").then(|| "m.html#f".to_string());
        assert_eq!(
            to_html(text, &link),
            "<p>Takes <a href=\"m.html#f\"><code>f(x)</code></a> &lt;b&gt;apart&lt;/b&gt;. And more.</p>\n\
             <ul>\n<li>one goes on</li>\n<li><code>two</code></li>\n</ul>\n<h4>Head</h4>\n\
             <pre class=\"example\"><code>let a = b &lt; c;\n</code></pre>\n<p>The <code>end &amp; </code>.</p>\n"
        );
        assert_eq!(first_sentence(text), "Takes `f(x)` <b>apart</b>.");
        assert_eq!(first_sentence("Version 1.2 of it"), "Version 1.2 of it");
        // A block without an end goes to the end.
        assert_eq!(to_html("```\n<script>", &link), "<pre class=\"output\"><code>&lt;script&gt;</code></pre>\n");
    }
}
