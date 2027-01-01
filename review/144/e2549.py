"""Random right programs in which a call has more arguments than the written type of what is called shows. Usage: e2549.py N SEED"""
import random,subprocess,sys,re,os
n,seed=int(sys.argv[1]),int(sys.argv[2]); r=random.Random(seed); cnt={}
here=os.path.dirname(os.path.abspath(__file__))
P={"n":("x: i64","2"),"s":("x: Str",'Str.from_i64(3)'),"g":("ghost x: i64","7"),"v":("x: vec.Vec(i64)","vec.new(i64)"),"r":("ref x: Str","t")}
def prog():
    ks=[r.choice("nnsgvsr" if r.random()<.25 else "nnsgvs") for _ in range(r.randint(1,4))]
    cut=r.randint(1,len(ks)) if r.random()<.4 else len(ks)
    ps=[P[k][0].replace("x:",f"x{i}:") for i,k in enumerate(ks)]
    ty="("+", ".join(ps[:cut])+") -> "+("("+", ".join(ps[cut:])+") -> i64" if cut<len(ks) else "i64")
    use="".join({"n":f" + x{i}","s":f" + eat(x{i})","v":f" + all(x{i})","g":"","r":f" + Str.len(x{i})"}[k] for i,k in enumerate(ks))
    # what is linear may not be held by the second stage
    if cut<len(ks) and any(k in "svr" for k in ks[:cut]): cut=len(ks); ty="("+", ".join(ps)+") -> i64"
    fn="fn(" +", ".join(ps[:cut])+") => "+("fn("+", ".join(ps[cut:])+") => " if cut<len(ks) else "")+"1"+use
    T=r.choice([ty,"F0()","E(true)","El(Pk.pk(F0()))","Id(F0())"])
    args=", ".join(P[k][1] for k in ks)
    call=r.choice([f"same({T}, f0, {args})",f"same({T}, f0)({args})",f"same(Id({ty}), same({T}, f0), {args})",f"ap(i64, {T}, fn(n: i64) => f0, 1, {args})",
       f"k({T}, f0, {args})",f"k2(Pk.pk({T}), f0, {args})",f"(fn(ghost T: Type, h: T) => h)({T}, f0, {args})",f"{{ let h = same({T}); h(f0, {args}) }}",f"{{ let h = same({T}, f0); h({args}) }}",
       f"(match b as z returns {T} {{ true => f0, false => f0 }})({args})",f"Eq.elim(Type, {T}, {ty}, fn(X: Type, e: Eq(Type, {T}, X)) => X, refl(Type, {ty}), f0)({args})"])
    wrap=r.choice(["{c}","if b {{ {c} }} else {{ 1 }}","{{ let q = {c}; q + 1 }}","{c} + {c}","match o {{ some(m) => {c} + m, none => {c} }}","(fn(m: i64) => {c} + m)(1)"]).format(c=call)
    src='import "std/vec.vow"; import "std/option.vow";\n'+f"""type Pk : Type(1) {{ pk(A: Type) }}
fn El(p: Pk) -> Type {{ match p {{ pk(A) => A }} }}
fn Id(X: Type) -> Type {{ X }}
fn F0() -> Type {{ {ty} }}
fn E(b: Bool) -> Type {{ if b {{ F0() }} else {{ i64 }} }}
fn same(ghost T: Type, x: T) -> T {{ x }}
fn ap(ghost A: Type, ghost B: Type, f: (a: A) -> B, a: A) -> B {{ f(a) }}
fn eat(s: Str) -> i64 {{ let n = Str.len(s); Str.drop(s); n }}
fn all(v: vec.Vec(i64)) -> i64 {{ let n = vec.len(v); vec.drop(v); n }}
fn f0({', '.join(ps[:cut])}) -> {ty.split(') -> ',1)[1]} {{ {fn.split(') => ',1)[1]} }}
fn run(k: (ghost R: Type, a: R) -> R, k2: (ghost p: Pk, a: El(p)) -> El(p), ref t: Str, b: Bool, o: option.Option(i64)) -> i64 {{ {wrap} }}
proc main() -> i64 {{ 0 }}
"""
    return src,"r" in ks
p=f"{here}/a/e{seed}{os.environ.get("V","")}.vow"
for i in range(n):
    src,ref=prog(); open(p,"w").write(src)
    o=subprocess.run([here+"/"+os.environ.get("V","vow-new"),"check",p],capture_output=True,text=True,timeout=60); t=o.stdout+o.stderr
    c=",".join(sorted(set(re.findall(r"error\[(E\d+)\]",t)))) or ("ok" if o.returncode==0 else "??")
    key=("ref " if ref else "")+c; cnt[key]=cnt.get(key,0)+1
    if c in("E2549","??") or "E4" in c or (c!="ok" and not ref and cnt[key]<=2): print(key,t[:500],"\n",src.splitlines()[-2])
print(cnt)
