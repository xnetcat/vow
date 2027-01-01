import subprocess,os,time,sys
for p,c in [(20,400),(30,200),(40,100),(40,200),(50,50),(50,10),(60,5)]:
    src=subprocess.run([sys.executable,"out/review/144/cost.py",str(p),str(c)],capture_output=True,text=True).stdout
    f=f"q/c{p}_{c}.vow"; open(f,"w").write(src)
    line=f"P={p} C={c} {len(src)}B"
    for v in ("new2","main"):
        env=dict(os.environ,XDG_CACHE_HOME=os.path.abspath(f"q/cache-{v}-{p}-{c}"))
        try:
            r=subprocess.run(["/usr/bin/time","-f","%es %MKB","./vow-"+v,"check",f],capture_output=True,text=True,timeout=30,env=env)
            o=(r.stdout+r.stderr); code=[w for w in o.replace("["," ").replace("]"," ").split() if w.startswith("E2") and len(w)==5]
            line+=f" | {v}: exit {r.returncode} {code[:1]} {o.strip().splitlines()[-1]}"
        except subprocess.TimeoutExpired: line+=f" | {v}: over 30 s"
    print(line,flush=True)
