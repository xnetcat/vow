#!/usr/bin/env python3
"""run.py FILE..: each FILE has `#### HEAD` text then `//// want name` cases. want: bad|ok. Prints check (both checkers) and build."""
import sys,subprocess,re,os,tempfile
here=os.path.dirname(os.path.abspath(__file__))
V=os.environ.get("VOW",here+"/vow-new")
only=os.environ.get("ONLY")
def run(a,t=60):
    try:
        p=subprocess.run(["bash","-c","ulimit -v 6000000; exec \"$@\"","x"]+a,capture_output=True,text=True,timeout=t,errors="replace")
        return p.returncode,p.stdout+p.stderr
    except subprocess.TimeoutExpired: return -99,"TIMEOUT"
def codes(o): return ",".join(sorted(set(re.findall(r"error(?: internal)?\[(E\d+)\]",o)))) or ("ok" if "error" not in o and "panick" not in o else "??"+o[:200])
for f in sys.argv[1:]:
    head=""
    parts=re.split(r"(?m)^(####|////) ?(.*)\n",open(f).read())
    for k,name,body in zip(parts[1::3],parts[2::3],parts[3::3]):
        if k=="####": head=body; continue
        if only and only not in name: continue
        want,title=name.split(" ",1)
        src=(head+body).replace("$L","proc(n: i64) => n + Str.len(s)").replace("$F","proc(n: i64) -> i64").replace("$K","proc(f: proc(n: i64) -> i64) -> i64")
        src=re.sub(r"\$MAIN\((.*)\)\$",lambda m:'proc main() -> i64 { let s = Str.concat("a", "b"); let r = '+m.group(1)+'; Str.drop(s); r - r }',src)
        d=here+"/a/t"; os.makedirs(d,exist_ok=True); p=d+"/p.vow"; open(p,"w").write(src)
        c,o=run([V,"check",p]); b,bo=run([V,"build",p,"-o",d+"/p"]) 
        r=""
        if b==0: rc,ro=run([d+"/p"],20); r=f"run={rc}"
        cc,bc=codes(o),codes(bo)
        flag="" 
        if want=="bad" and c==0: flag="<<<< ACCEPTED"
        if want=="ok" and c!=0: flag="<<<< REFUSED"
        if c==0 and b!=0: flag+=" <<<< BUILD REFUSES"
        if "E4107" in o or "E2549" in o or "4099" in o: flag+=" <<<< DISAGREE/INTERNAL"
        print(f"{want:4} {title:60} check={cc} build={bc} {r} {flag}")
        if os.environ.get("SHOW") or (("E2521" not in cc) and cc!="ok"): print("     "+"\n     ".join(o.strip().splitlines()[:int(os.environ.get('N','6'))]))
