cd "$(dirname "$0")"; export XDG_CACHE_HOME=$PWD/x
F='proc(n: i64) -> i64'; K="proc(f: $F) -> i64"; B="proc(x: $K, y: $K) -> i64"
lib() { cat > lib.vow <<E
import "std/fun.vow";
proc l.nothing(e: Unit) -> Unit { Unit.unit }
proc l.keep(f: $F) -> i64 { let p = fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, n: i64) => f(n), l.nothing); fun.drop(i64, i64, p); 1 }
proc l.calls(f: $F) -> i64 { f(1) }
proc l.tx(b: $B) -> i64 { let s = Str.concat("a", "b"); let r = $1; Str.drop(s); r }
E
}
L="proc(g: $F) => g(1) + Str.len(s)"
cat > mid.vow <<E
import "lib.vow";
proc m.go(n: i64, b: $B) -> i64 { if n > 0 { l.tx(b) } else { m.two(b) } }
proc m.two(b: $B) -> i64 { l.tx(b) }
E
# order: two before go
python3 - <<'E'
t=open('mid.vow').read().split('\n'); t[1],t[2]=t[2],t[1]; open('mid.vow','w').write('\n'.join(t))
E
cat > main.vow <<E
import "mid.vow";
proc j(x: $K, y: $K) -> i64 { x(proc(n: i64) => y(proc(m: i64) => m)) }
proc main() -> i64 { let r = m.go(1, j); r - r }
E
cat > main2.vow <<E
import "mid.vow";
proc j(x: $K, y: $K) -> i64 { y(proc(n: i64) => x(proc(m: i64) => m)) }
proc main() -> i64 { let r = m.go(1, j); r - r }
E
v() { for m in main main2; do o=$(../vow-new2 check $m.vow 2>&1); echo "$1 $m: $? $(echo "$o" | grep -o 'error\[E[0-9]*\]' | sort | uniq -c | tr '\n' ' ') $(echo "$o" | tail -1 | grep -o '[0-9]* reused.*second' )"; done; }
lib "b($L, l.calls) + b(l.calls, l.keep)"; v "apart(ok,ok)"; v "again(ok,ok)"
lib "b($L, l.keep)"; v "0->1 (bad: y borrows? see below)"
lib "b(l.keep, $L)"; v "1->0"
lib "b($L, l.calls) + b(l.calls, l.keep) + b(l.keep, l.calls) + b(l.calls, $L)"; v "all four apart(ok,ok)"
lib "b($L, l.calls) + b(l.calls, l.keep) + b(l.keep, l.calls) + b(l.calls, $L) + b($L, l.keep)"; v "+01"
lib "b($L, l.calls) + b(l.calls, l.keep) + b(l.keep, l.calls) + b(l.calls, $L) + b(l.keep, $L)"; v "+10"
../vow-new2 check main.vow 2>&1 | cut -c1-240; ../vow-new2 check main2.vow 2>&1 | cut -c1-240
