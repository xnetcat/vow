//! `vow completions SHELL`: what a shell needs to complete the commands and their options, from the table of the help.

use super::help::{Command, ALL};
use super::Failure;
use crate::say;

const SHELLS: &str = "bash, zsh or fish";
const TARGETS: &str =
    "wasm wasi wasi2 component linux-x86_64 linux-arm64 macos-arm64 macos-x86_64 windows-x86_64 windows-arm64 freebsd-x86_64 web";
const KINDS: &str = "obj lib shared";
const HELP: &str = "help";

/// `text` as one word of a shell.
fn quoted(text: &str) -> String {
    format!("'{}'", text.replace('\'', "'\\''"))
}

/// The first sentence of what a command does.
fn about(c: &Command) -> String {
    let text = c.about().split_whitespace().collect::<Vec<_>>().join(" ");
    text.split_once(". ").map_or(text.trim_end_matches('.').to_string(), |(first, _)| first.to_string())
}

fn names() -> String {
    ALL.iter().map(|c| c.name).chain([HELP]).collect::<Vec<_>>().join(" ")
}

fn bash() -> String {
    let options: String = ALL.iter().map(|c| format!("        {}) words={} ;;\n", c.name, quoted(&c.words().join(" ")))).collect();
    format!(
        r#"# vow completions bash
_vow() {{
  local cur=${{COMP_WORDS[COMP_CWORD]}} prev=${{COMP_WORDS[COMP_CWORD-1]}} words= i
  local IFS=$' \t\n'
  COMPREPLY=()
  if [ "$COMP_CWORD" -eq 1 ]; then
    COMPREPLY=($(compgen -W {names} -- "$cur"))
    return
  fi
  # What follows `--` is for the program.
  for ((i = 2; i < COMP_CWORD; i++)); do
    if [ "${{COMP_WORDS[i]}}" = -- ]; then
      IFS=$'\n'
      COMPREPLY=($(compgen -f -- "$cur"))
      return
    fi
  done
  case "${{COMP_WORDS[1]}} $prev" in
    *" --target") COMPREPLY=($(compgen -W {targets} -- "$cur")); return ;;
    *" --emit") COMPREPLY=($(compgen -W {kinds} -- "$cur")); return ;;
    "help "*) COMPREPLY=($(compgen -W {names} -- "$cur")); return ;;
    "completions "*) COMPREPLY=($(compgen -W 'bash zsh fish' -- "$cur")); return ;;
  esac
  case "$cur" in
    -*)
      case "${{COMP_WORDS[1]}}" in
{options}      esac
      COMPREPLY=($(compgen -W "$words" -- "$cur"))
      ;;
    *)
      IFS=$'\n'
      COMPREPLY=($(compgen -f -X '!*.vow' -- "$cur") $(compgen -d -- "$cur"))
      ;;
  esac
}}
complete -o filenames -F _vow vow
"#,
        names = quoted(&names()),
        targets = quoted(TARGETS),
        kinds = quoted(KINDS),
    )
}

fn zsh() -> String {
    let commands: String = ALL.iter().map(|c| format!("    {}\n", quoted(&format!("{}:{}", c.name, about(c))))).collect();
    let options: String = ALL.iter().map(|c| format!("    {}) words=({}) ;;\n", c.name, c.words().join(" "))).collect();
    format!(
        r#"#compdef vow
# vow completions zsh
_vow() {{
  local -a commands words_of
  local -a words_=("${{words[@]}}")
  commands=(
{commands}    'help:What a command does'
  )
  if (( CURRENT == 2 )); then
    _describe command commands
    return
  fi
  if (( ${{words_[(I)--]}} && ${{words_[(I)--]}} < CURRENT )); then
    _files
    return
  fi
  if [[ ${{words_[CURRENT-1]}} == --target ]]; then
    compadd {TARGETS}
    return
  fi
  if [[ ${{words_[CURRENT-1]}} == --emit ]]; then
    compadd {KINDS}
    return
  fi
  case ${{words_[2]}} in
    help) _describe command commands; return ;;
    completions) compadd bash zsh fish; return ;;
  esac
  if [[ ${{words_[CURRENT]}} != -* ]]; then
    _files -g '*.vow'
    return
  fi
  local -a words
  case ${{words_[2]}} in
{options}  esac
  compadd -- $words
}}
if [ "$funcstack[1]" = _vow ]; then _vow "$@"; else compdef _vow vow; fi
"#
    )
}

fn fish() -> String {
    let mut out = String::from("# vow completions fish\ncomplete -c vow -f\n");
    for c in ALL {
        out += &format!("complete -c vow -n __fish_use_subcommand -a {} -d {}\n", c.name, quoted(&about(c)).replace("'\\''", "\\'"));
    }
    out += "complete -c vow -n __fish_use_subcommand -a help -d 'What a command does'\n";
    for c in ALL {
        for o in c.words() {
            let seen = format!("complete -c vow -n '__fish_seen_subcommand_from {}'", c.name);
            out += &match o.strip_prefix("--") {
                Some("target") => format!("{seen} -l target -xa '{TARGETS}'\n"),
                Some("emit") => format!("{seen} -l emit -xa '{KINDS}'\n"),
                Some(long) => format!("{seen} -l {long}\n"),
                None => format!("{seen} -s {} -r\n", o.trim_start_matches('-')),
            };
        }
    }
    out += &format!("complete -c vow -n '__fish_seen_subcommand_from help' -a '{}'\n", names());
    out += "complete -c vow -n '__fish_seen_subcommand_from completions' -a 'bash zsh fish'\n";
    out += "complete -c vow -n 'not __fish_use_subcommand' -k -a '(__fish_complete_suffix .vow)'\n";
    out
}

pub fn completions(argv: &[String]) -> Result<u8, Failure> {
    let [shell] = argv else { return Err(Failure::Usage(format!("expected one shell: {SHELLS}"))) };
    let text = match shell.as_str() {
        "bash" => bash(),
        "zsh" => zsh(),
        "fish" => fish(),
        other => return Err(Failure::Usage(format!("`{other}` is not known; expected {SHELLS}"))),
    };
    say!("{}", text.trim_end());
    Ok(0)
}

#[cfg(test)]
mod tests {
    #[test]
    fn every_target_is_offered() {
        let names: Vec<&str> = crate::Target::ALL.iter().map(|(n, _)| *n).chain(["web"]).collect();
        assert_eq!(super::TARGETS.split(' ').collect::<Vec<_>>(), names);
    }
}
