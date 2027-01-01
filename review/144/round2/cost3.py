import subprocess,os,sys
F='proc(n: i64) -> i64'; K=f'proc(f: {F}) -> i64'
def T(i): return K if i%2==0 else F
def go(name,src):
    f=f"q/{name}.vow"; open(f,"w").write(src); line=f"{name} {len(src)}B"
    for v in ("new2","main"):
        env=dict(os.environ,XDG_CACHE_HOME=os.path.abspath(f"q/cache-{v}-{name}"))
        try:
            r=subprocess.run(["/usr/bin/time","-f","%es %MKB","./vow-"+v,"check",f],capture_output=True,text=True,timeout=30,env=env)
            o=(r.stdout+r.stderr); code=[w for w in o.replace("["," ").replace("]"," ").split() if w[:2] in("E2","E0","E1","E4") and len(w)==5]
            line+=f" | {v}: exit {r.returncode} {code[:1]} {o.strip().splitlines()[-1]}"
        except subprocess.TimeoutExpired: line+=f" | {v}: over 30 s"
    print(line,flush=True)
for p,c in [(20,2000),(30,1000)]:
    go(f"c{p}_{c}",subprocess.run([sys.executable,"out/review/144/cost.py",str(p),str(c)],capture_output=True,text=True).stdout)
for P,C in [(20,200),(40,200),(60,200)]:
    ps=', '.join(f'a{i}: {T(i)}' for i in range(P)); B=f'proc({ps}) -> i64'; xs=', '.join(f'a{i}' for i in range(P))
    go(f"call{P}_{C}",f"proc a({ps}, b: {B}) -> i64 {{ "+' '.join(f'let r{i} = b({xs});' for i in range(C))+" 1 }\n")
    # bodies in lambdas: each mixes its own and those around
    go(f"lam{P}_{C}",f"proc go(b: proc(f: {F}, k: {K}) -> i64) -> i64 {{ b(proc(n: i64) => n, proc(f: {F}) => f(1)) }}\nproc a({ps}, b: {B}) -> i64 {{ "+' '.join(f'let r{i} = go(proc(f: {F}, k: {K}) => b('+', '.join(('k' if j==0 else 'f' if j==1 else f'a{j}') for j in range(P))+'));' for i in range(C))+" 1 }\n")
    bs=', '.join(f'b{i}: {B}' for i in range(P))
    go(f"many{P}",f"proc a({ps}, {bs}) -> i64 {{ "+' '.join(f'let r{i} = b{i}({xs});' for i in range(P))+" 1 }\n"+f"proc c({bs}) -> i64 {{ a("+', '.join(('proc(f: '+F+') => f(1)') if i%2==0 else 'proc(n: i64) => n' for i in range(P))+', '+', '.join(f'b{i}' for i in range(P))+") }\n")
