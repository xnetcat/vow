//! Random schemas, rows and queries for sql_check.rs. A query is mostly made so that its types fit, and now and then not: what the check
//! refuses costs little, and what it accepts has to run.

/// xorshift64*.
pub struct Rng(pub u64);

impl Rng {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize % n.max(1)
    }

    /// Whether one of `n` times.
    pub fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    pub fn pick<'a, T: ?Sized>(&mut self, of: &[&'a T]) -> &'a T {
        of[self.below(of.len())]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Int,
    Real,
    Text,
    Blob,
    Any,
}

use Kind::*;

#[derive(Clone)]
pub struct Col {
    pub name: String,
    pub kind: Kind,
    pub null: bool,
    /// It has a value of its own.
    own: bool,
}

#[derive(Clone)]
pub struct Table {
    pub name: String,
    pub cols: Vec<Col>,
    /// The columns of a key, for `on conflict`.
    keys: Vec<Vec<usize>>,
}

pub struct Schema {
    pub text: String,
    pub rows: String,
    pub tables: Vec<Table>,
}

/// A value of the kind as SQL writes it. `odd`: any value that SQLite takes for such a column.
fn literal(r: &mut Rng, kind: Kind, odd: bool) -> String {
    let kind = if kind == Any || odd && r.one_in(4) { [Int, Real, Text, Blob][r.below(4)] } else { kind };
    match kind {
        Int => r.pick(&["0", "1", "2", "3", "-1", "7", "100"]).to_string(),
        Real => r.pick(&["0.0", "1.5", "-2.25", "3.0", "1e3"]).to_string(),
        Text => r.pick(&["''", "'a'", "'b'", "'abc'", "'12'", "'1.5'", "'2020-01-02'", "'x y'"]).to_string(),
        _ => r.pick(&["x''", "x'61'", "x'3132'"]).to_string(),
    }
}

/// `odd`: with values that do not have the type of their column.
pub fn schema(r: &mut Rng, odd: bool) -> Schema {
    let (mut text, mut rows, mut tables) = (String::new(), String::new(), Vec::new());
    for t in 0..2 + r.below(3) {
        let mut table = Table { name: format!("t{t}"), cols: Vec::new(), keys: Vec::new() };
        let mut parts = Vec::new();
        let mut names = vec!["a", "b", "c", "d", "e", "f"];
        let mut main = false;
        if r.one_in(2) {
            main = true;
            let auto = if r.one_in(3) { " autoincrement" } else { "" };
            parts.push(format!("id integer {}primary key{auto}", r.pick(&["", "not null "])));
            table.cols.push(Col { name: "id".into(), kind: Int, null: false, own: true });
            table.keys.push(vec![0]);
        }
        for _ in 0..2 + r.below(4) {
            let name = names.remove(r.below(names.len()));
            let (ty, kind) = [
                ("integer", Int),
                ("int", Int),
                ("bigint", Int),
                ("real", Real),
                ("double precision", Real),
                ("text", Text),
                ("varchar(10)", Text),
                ("blob", Blob),
                ("date", Any),
                ("numeric", Any),
                ("boolean", Int),
            ][r.below(11)];
            let mut col = Col { name: name.into(), kind, null: true, own: false };
            let mut part = format!("{name} {ty}");
            let at = table.cols.len();
            if r.one_in(3) {
                let v = literal(r, kind, false);
                part.push_str(&format!(" default {v}"));
                col.own = true;
            }
            if r.one_in(2) {
                part.push_str(" not null");
                col.null = false;
            }
            if r.one_in(8) {
                part.push_str(" unique");
                table.keys.push(vec![at]);
            }
            if !main && r.one_in(8) {
                part.push_str(" primary key");
                main = true;
                table.keys.push(vec![at]);
                // `integer primary key` is the number of the row.
                if ty == "integer" {
                    col.null = false;
                    col.own = true;
                }
            }
            parts.push(part);
            table.cols.push(col);
        }
        if r.one_in(4) {
            let (a, b) = (0, table.cols.len() - 1);
            let what = if main { "unique" } else { "primary key" };
            parts.push(format!("{what}({}, {})", table.cols[a].name, table.cols[b].name));
            table.keys.push(vec![a, b]);
        }
        text.push_str(&format!("create table {}({}); ", table.name, parts.join(", ")));
        // One table in four stays empty.
        for _ in 0..if r.one_in(4) { 0 } else { 1 + r.below(4) } {
            let names: Vec<&str> = table.cols.iter().map(|c| &*c.name).collect();
            let values: Vec<String> = table
                .cols
                .iter()
                .map(|c| {
                    let row = c.name == "id" || c.kind == Int && c.own;
                    if c.null && r.one_in(3) {
                        "null".into()
                    } else {
                        literal(r, c.kind, odd && !row)
                    }
                })
                .collect();
            rows.push_str(&format!("insert or ignore into {}({}) values ({}); ", table.name, names.join(", "), values.join(", ")));
        }
        tables.push(table);
    }
    Schema { text, rows, tables }
}

/// Writes one query. `scope`: the names of tables with the table, the select that they belong to last.
pub struct Writer<'a> {
    pub r: &'a mut Rng,
    pub tables: &'a [Table],
    pub params: Vec<String>,
    scope: Vec<Vec<(String, Table)>>,
    /// How many functions over rows stand around.
    sums: bool,
}

impl<'a> Writer<'a> {
    pub fn new(r: &'a mut Rng, tables: &'a [Table]) -> Writer<'a> {
        Writer { r, tables, params: Vec::new(), scope: Vec::new(), sums: false }
    }

    fn param(&mut self, kind: Kind) -> String {
        let kind = if kind == Any { [Int, Real, Text][self.r.below(3)] } else { kind };
        let v = match kind {
            Int => self.r.pick(&["i0", "i1", "i2", "i7", "b1"]),
            Real => self.r.pick(&["r1.5", "r-2.0"]),
            Text => self.r.pick(&["ta", "tabc", "t12"]),
            _ => self.r.pick(&["xa", "x12"]),
        };
        // A capital letter: it may be null, and sometimes is.
        let v = match self.r.below(8) {
            0 => v[..1].to_uppercase(),
            1 => v[..1].to_uppercase() + &v[1..],
            _ => v.to_string(),
        };
        self.params.push(v);
        "?".into()
    }

    fn column(&mut self, kind: Kind) -> Option<String> {
        let level = if self.scope.len() > 1 && self.r.one_in(4) { self.scope.len() - 2 } else { self.scope.len().checked_sub(1)? };
        let mut all = Vec::new();
        for (name, t) in &self.scope[level] {
            all.extend(t.cols.iter().filter(|c| kind == Any || c.kind == kind).map(|c| (name.clone(), c.name.clone())));
        }
        if all.is_empty() {
            return None;
        }
        let (t, c) = all[self.r.below(all.len())].clone();
        Some(match self.r.below(12) {
            0 => format!("\"{c}\""),
            1..=4 => c,
            _ => format!("{t}.{c}"),
        })
    }

    fn list(&mut self, kind: Kind, deep: usize) -> String {
        let n = 1 + self.r.below(3);
        (0..n).map(|_| self.expr(kind, deep)).collect::<Vec<_>>().join(", ")
    }

    fn inner(&mut self, kind: Kind, deep: usize) -> String {
        let sums = std::mem::replace(&mut self.sums, false);
        let s = self.select(Some(kind), deep);
        self.sums = sums;
        s
    }

    pub fn expr(&mut self, kind: Kind, deep: usize) -> String {
        let kind = if self.r.one_in(25) { [Int, Real, Text, Blob, Any][self.r.below(5)] } else { kind };
        if deep == 0 || self.r.one_in(3) {
            return match self.r.below(10) {
                0 => self.param(kind),
                1 => "null".into(),
                2 | 3 => literal(self.r, kind, false),
                _ => match self.column(kind) {
                    Some(c) => c,
                    None => literal(self.r, kind, false),
                },
            };
        }
        let d = deep - 1;
        if self.sums && self.r.one_in(3) {
            self.sums = false;
            let of = match kind {
                Int if self.r.one_in(2) => {
                    if self.r.one_in(2) {
                        "count(*)".to_string()
                    } else {
                        let k = self.any();
                        format!("count({}{})", self.r.pick(&["", "distinct "]), self.expr(k, d))
                    }
                }
                Int => format!("{}({})", self.r.pick(&["sum", "min", "max"]), self.expr(Int, d)),
                Real => format!("{}({})", self.r.pick(&["sum", "min", "max", "avg"]), self.expr(Real, d)),
                k => format!("{}({})", self.r.pick(&["min", "max"]), self.expr(k, d)),
            };
            self.sums = true;
            return of;
        }
        match self.r.below(9) {
            0 => return format!("coalesce({}, {})", self.expr(kind, d), self.list(kind, d)),
            1 => return format!("{}({}, {})", self.r.pick(&["ifnull", "nullif"]), self.expr(kind, d), self.expr(kind, d)),
            2 => {
                let mut s = if self.r.one_in(3) {
                    let on = self.any();
                    format!("case {} when {}", self.expr(on, d), self.expr(on, d))
                } else {
                    format!("case when {}", self.truth(d))
                };
                s.push_str(&format!(" then {}", self.expr(kind, d)));
                if !self.r.one_in(3) {
                    s.push_str(&format!(" else {}", self.expr(kind, d)));
                }
                return s + " end";
            }
            3 if self.r.one_in(2) => return format!("({})", self.inner(kind, d.min(1))),
            _ => {}
        }
        match kind {
            Int => match self.r.below(9) {
                0..=2 => format!("({} {} {})", self.expr(Int, d), self.r.pick(&["+", "-", "*", "/", "%"]), self.expr(Int, d)),
                3 | 4 => format!("({})", self.truth(d)),
                5 => format!("length({})", self.expr(Text, d)),
                6 => format!("{}({})", self.r.pick(&["abs", "sign"]), self.expr(Int, d)),
                7 => {
                    let k = self.any();
                    format!("cast({} as integer)", self.expr(k, d))
                }
                _ => match self.r.below(3) {
                    0 => format!("unicode({})", self.expr(Text, d)),
                    1 => format!("instr({}, {})", self.expr(Text, d), self.expr(Text, d)),
                    _ => format!("-{}", self.expr(Int, 0)),
                },
            },
            Real => match self.r.below(6) {
                0 | 1 => format!("({} {} {})", self.expr(Real, d), self.r.pick(&["+", "-", "*", "/"]), self.expr(Int, d)),
                2 => format!("round({}, {})", self.expr(Real, d), self.expr(Int, 0)),
                3 | 4 => format!("{}({})", self.r.pick(&["round", "floor", "ceil", "sqrt", "abs"]), self.expr(Real, d)),
                _ => {
                    let k = self.any();
                    format!("cast({} as real)", self.expr(k, d))
                }
            },
            Text => match self.r.below(8) {
                0 | 1 => {
                    let k = self.any();
                    format!("({} || {})", self.expr(Text, d), self.expr(k, d))
                }
                2 => format!("{}({})", self.r.pick(&["lower", "upper", "trim", "ltrim", "rtrim"]), self.expr(Text, d)),
                3 => format!("substr({}, {}, {})", self.expr(Text, d), self.expr(Int, 0), self.expr(Int, 0)),
                4 => format!("replace({}, {}, {})", self.expr(Text, d), self.expr(Text, 0), self.expr(Text, 0)),
                5 => {
                    let k = self.any();
                    format!("hex({})", self.expr(k, d))
                }
                6 => format!("{}({})", self.r.pick(&["date", "datetime"]), self.expr(Text, 0)),
                _ => {
                    let k = self.any();
                    format!("cast({} as text)", self.expr(k, d))
                }
            },
            Blob => match self.r.below(2) {
                0 => format!("cast({} as blob)", self.expr(Text, d)),
                _ => literal(self.r, Blob, false),
            },
            Any => {
                let k = self.any();
                self.expr(k, d)
            }
        }
    }

    fn any(&mut self) -> Kind {
        [Int, Int, Real, Text, Text, Blob, Any][self.r.below(7)]
    }

    pub fn truth(&mut self, deep: usize) -> String {
        let d = deep.saturating_sub(1);
        let k = self.any();
        match self.r.below(12) {
            0..=3 => format!("{} {} {}", self.expr(k, d), self.r.pick(&["=", "<", ">", "<=", ">=", "<>", "!=", "=="]), self.expr(k, d)),
            4 if deep > 0 => format!("({} {} {})", self.truth(d), self.r.pick(&["and", "or"]), self.truth(d)),
            5 if deep > 0 => format!("not ({})", self.truth(d)),
            6 => format!("{} is {}null", self.expr(k, d), self.r.pick(&["", "not "])),
            7 => format!("{} {}in ({})", self.expr(k, 0), self.r.pick(&["", "not "]), self.list(k, d)),
            8 if deep > 0 => format!("{} {}in ({})", self.expr(k, 0), self.r.pick(&["", "not "]), self.inner(k, d.min(1))),
            9 => format!("{} {}like {}", self.expr(Text, 0), self.r.pick(&["", "not "]), self.expr(Text, 0)),
            10 => format!("{} {}between {} and {}", self.expr(k, 0), self.r.pick(&["", "not "]), self.expr(k, 0), self.expr(k, 0)),
            11 if deep > 0 => format!("exists ({})", self.inner(k, d.min(1))),
            _ => self.expr(Int, d),
        }
    }

    /// `one`: it has one column of this kind.
    pub fn select(&mut self, one: Option<Kind>, deep: usize) -> String {
        if self.r.one_in(12) {
            self.scope.push(Vec::new());
            let k = one.unwrap_or(Any);
            let s = format!("select {}", self.expr(k, deep));
            self.scope.pop();
            return s;
        }
        self.scope.push(Vec::new());
        let mut from = String::new();
        for i in 0..1 + self.r.below(3) {
            let t = self.tables[self.r.below(self.tables.len())].clone();
            let level = self.scope.len();
            let alias = if self.r.one_in(3) { t.name.clone() } else { format!("{}{level}{i}", self.r.pick(&["p", "q"])) };
            let named = if alias == t.name { t.name.clone() } else { format!("{} {alias}", t.name) };
            let last = self.scope.len() - 1;
            if i == 0 {
                self.scope[last].push((alias, t));
                from = named;
                continue;
            }
            let join = self.r.pick(&["join", "left join", "join", "inner join", "cross join", ","]);
            self.scope[last].push((alias, t));
            from.push_str(&if join == "," { format!(", {named}") } else { format!(" {join} {named}") });
            if join != "," && !self.r.one_in(6) {
                from.push_str(&format!(" on {}", self.truth(1)));
            }
        }
        let grouped = self.r.one_in(4);
        self.sums = grouped || self.r.one_in(3);
        let mut items = Vec::new();
        let mut kinds = Vec::new();
        for i in 0..if one.is_some() { 1 } else { 1 + self.r.below(3) } {
            if one.is_none() && self.r.one_in(8) {
                let level = self.scope.len() - 1;
                let n = self.r.below(self.scope[level].len());
                let t = self.scope[level][n].0.clone();
                items.push(if self.r.one_in(2) { "*".to_string() } else { format!("{t}.*") });
                continue;
            }
            let k = match one {
                Some(k) => k,
                None => self.any(),
            };
            let e = self.expr(k, deep);
            items.push(match self.r.below(4) {
                0 => format!("{e} as z{i}"),
                1 => format!("{e} z{i}"),
                _ => e,
            });
            kinds.push(k);
        }
        let mut s = format!("select {}{} from {from}", if self.r.one_in(6) { "distinct " } else { "" }, items.join(", "));
        let sums = std::mem::replace(&mut self.sums, false);
        if self.r.one_in(2) {
            s.push_str(&format!(" where {}", self.truth(deep)));
        }
        if grouped {
            let k = self.any();
            s.push_str(&format!(" group by {}", if self.r.one_in(5) { "1".into() } else { self.expr(k, 0) }));
            if self.r.one_in(3) {
                self.sums = true;
                s.push_str(&format!(" having {}", self.truth(1)));
            }
        }
        self.sums = sums;
        if self.r.one_in(3) {
            let k = self.any();
            let by = match self.r.below(5) {
                0 => "1".to_string(),
                1 => "z0".to_string(),
                2 => "2".to_string(),
                _ => self.expr(k, 1),
            };
            s.push_str(&format!(" order by {by}{}", self.r.pick(&["", " desc", " asc nulls last"])));
        }
        if self.r.one_in(6) {
            s.push_str(&format!(" limit {}", self.r.pick(&["0", "1", "3", "1.5", "null", "?", "'a'"])));
            if s.ends_with('?') {
                self.params.push(self.r.pick(&["i1", "I", "I2", "r1.5"]).to_string());
            }
            if self.r.one_in(3) {
                s.push_str(self.r.pick(&[" offset 1", " offset 0", ", 1"]));
            }
        }
        self.sums = false;
        self.scope.pop();
        s
    }

    fn returning(&mut self) -> String {
        if self.r.one_in(2) {
            return String::new();
        }
        let k = self.any();
        format!(" returning {}", if self.r.one_in(3) { "*".into() } else { self.expr(k, 1) })
    }

    fn sets(&mut self, t: &Table) -> String {
        let mut all = Vec::new();
        for _ in 0..1 + self.r.below(2) {
            let c = t.cols[self.r.below(t.cols.len())].clone();
            all.push(format!("{} = {}", c.name, self.expr(c.kind, 1)));
        }
        all.join(", ")
    }

    pub fn statement(&mut self) -> String {
        if !self.r.one_in(3) {
            return self.select(None, 2);
        }
        let t = self.tables[self.r.below(self.tables.len())].clone();
        match self.r.below(4) {
            0 | 1 => {
                let mut cols: Vec<Col> = t.cols.iter().filter(|c| !c.own && !c.null || self.r.one_in(2)).cloned().collect();
                let named = !self.r.one_in(5);
                if !named {
                    cols = t.cols.clone();
                }
                if cols.is_empty() {
                    cols.push(t.cols[0].clone());
                }
                let names: Vec<String> = cols.iter().map(|c| c.name.clone()).collect();
                let mut s = format!("insert into {}{}", t.name, if named { format!("({})", names.join(", ")) } else { String::new() });
                if self.r.one_in(4) {
                    let from = self.tables[self.r.below(self.tables.len())].clone();
                    self.scope.push(vec![(from.name.clone(), from.clone())]);
                    let items: Vec<String> = cols.iter().map(|c| self.expr(c.kind, 1)).collect();
                    s.push_str(&format!(" select {} from {}", items.join(", "), from.name));
                    if self.r.one_in(2) {
                        s.push_str(&format!(" where {}", self.truth(1)));
                    }
                    self.scope.pop();
                } else {
                    let rows: Vec<String> = (0..1 + self.r.below(2))
                        .map(|_| {
                            let row: Vec<String> = cols
                                .iter()
                                .map(|c| {
                                    if c.name == "id" {
                                        return ["null".to_string(), format!("{}", 50 + self.r.below(50))][self.r.below(2)].clone();
                                    }
                                    self.expr(c.kind, 1)
                                })
                                .collect();
                            format!("({})", row.join(", "))
                        })
                        .collect();
                    s.push_str(&format!(" values {}", rows.join(", ")));
                }
                self.scope.push(vec![(t.name.clone(), t.clone())]);
                if self.r.one_in(3) {
                    let target = if !t.keys.is_empty() && !self.r.one_in(4) {
                        let key = t.keys[self.r.below(t.keys.len())].clone();
                        let names: Vec<&str> = key.iter().map(|k| &*t.cols[*k].name).collect();
                        format!("({})", names.join(", "))
                    } else {
                        String::new()
                    };
                    s.push_str(&format!(" on conflict{target} do "));
                    if self.r.one_in(2) {
                        s.push_str("nothing");
                    } else {
                        self.scope[0].push(("excluded".into(), t.clone()));
                        s.push_str(&format!("update set {}", self.sets(&t)));
                        if self.r.one_in(3) {
                            s.push_str(&format!(" where {}", self.truth(1)));
                        }
                        self.scope[0].pop();
                    }
                }
                s.push_str(&self.returning());
                self.scope.pop();
                s
            }
            n => {
                self.scope.push(vec![(t.name.clone(), t.clone())]);
                let mut s = if n == 2 { format!("update {} set {}", t.name, self.sets(&t)) } else { format!("delete from {}", t.name) };
                if !self.r.one_in(3) {
                    s.push_str(&format!(" where {}", self.truth(2)));
                }
                s.push_str(&self.returning());
                self.scope.pop();
                s
            }
        }
    }
}
