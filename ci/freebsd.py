#!/usr/bin/env python3
"""Runs programs for FreeBSD, and the tests of the compiler and the library, in virtual machines with FreeBSD.

    python3 ci/freebsd.py build          makes target/freebsd/work.tar: the tests, `vow` and examples/ for FreeBSD
    python3 ci/freebsd.py run 14.5 15.2  runs them in a machine of each release, all at once

It needs a Linux on x86-64 with /dev/kvm, qemu-system-x86_64, qemu-img, genisoimage and clang, and about 12 GB of space. The images and
the base system are those of the FreeBSD project, and their SHA-256 are below. Standard library only."""

import concurrent.futures
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORK = os.path.join(ROOT, "target", "freebsd")
TARGET = "x86_64-unknown-freebsd"
SITE = "https://download.freebsd.org/releases"
# The image of each release, unpacked by `xz`, and its base system.
RELEASES = {
    "14.5": ("a2a8cd84cd59077225a0e75ead852e8a08fe26f9ab251a96d5a4fd4fe1db4454",
             "d16b68fe0e9e136ce67ab1084042c848bbffecd1eb295f206bd1c6785deb45a4"),
    "15.2": ("e07479cac65f61f44623b3251aeae53223887e0fc2347d84ed190f01e9d1425b",
             "832a89c513861f73a8e5c13ef36be481dc06e4d3375c82c306ec76c239437a17"),
}
# The tests that ask the system for something, by package.
TESTS = {
    "vow-backend": "data ends halves host limits memory par programs room stack stops sys".split(),
    "vow-cli": "db dirs freebsd http http2 http_more io net order parallel processors sqlite stack tasks term threads tls websocket work".split(),
}
# What the tests use beside the system, from the packages of FreeBSD.
PACKAGES = "bash curl git-lite lsof node22 openssl python3"
MINUTES = int(os.environ.get("VOW_FREEBSD_MINUTES", "27"))
# In seconds: how long a group of tests may take, and after how many a look is taken at it. The machine calculates with them, so `10m` ends here and not there.
LIMIT = int(os.environ.get("VOW_FREEBSD_LIMIT", "600"))
STUCK = int(os.environ.get("VOW_FREEBSD_STUCK", "540"))


def run(*command, **more):
    print("+", *command, flush=True)
    return subprocess.run(command, check=True, cwd=ROOT, **more)


def fetch(url, sha256):
    """The file at `url`, which has to be the known one."""
    path = os.path.join(WORK, "files", sha256[:12] + "-" + url.rsplit("/", 1)[1])
    if not os.path.exists(path):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        run("curl", "-fsSL", "--retry", "3", "-o", path + ".part", url)
        with open(path + ".part", "rb") as f:
            found = hashlib.file_digest(f, "sha256").hexdigest()
        if found != sha256:
            sys.exit(f"{url} has the SHA-256 {found}, not {sha256}")
        os.rename(path + ".part", path)
    return path


def sysroot(release):
    """The headers and libraries of a release."""
    to = os.path.join(WORK, "sys-" + release)
    if not os.path.isdir(to):
        base = fetch(f"{SITE}/amd64/amd64/{release}-RELEASE/base.txz", RELEASES[release][1])
        os.makedirs(to + ".part", exist_ok=True)
        run("tar", "--warning=no-unknown-keyword", "-xJf", base, "-C", to + ".part", "./usr/include", "./usr/lib", "./lib")
        os.rename(to + ".part", to)
    return to


def programs():
    """The examples with an expected output that call no C: the name and the file."""
    for path in sorted(glob.glob(os.path.join(ROOT, "examples", "*.expected")) + glob.glob(os.path.join(ROOT, "examples", "*", "main.expected"))):
        source = path[: -len(".expected")] + ".vow"
        package = os.path.join(os.path.dirname(path), "vow.pkg")
        if not (os.path.exists(package) and re.search(r"^link ", open(package, encoding="utf-8").read(), re.M)):
            yield os.path.relpath(source, os.path.join(ROOT, "examples"))[: -len(".vow")].replace(os.sep, "_"), source


def build():
    os.makedirs(WORK, exist_ok=True)
    run(sys.executable, "-I", "ci/freebsd_constants.py", *map(sysroot, RELEASES))
    lld = glob.glob(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip() + "/lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld")
    flags = ["--target=" + TARGET, "--sysroot=" + sysroot(min(RELEASES)), "-fuse-ld=lld", *("-B" + d for d in lld)]
    name = "CARGO_TARGET_" + TARGET.upper().replace("-", "_")
    env = dict(os.environ, CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_DEV_STRIP="symbols")
    env.update({name + "_LINKER": "clang", name + "_RUSTFLAGS": " ".join([*("-Clink-arg=" + f for f in flags), os.environ.get("VOW_FREEBSD_RUSTFLAGS", "")])})
    tests = [a for package, names in TESTS.items() for a in ("-p", package, *(x for n in names for x in ("--test", n)))]
    print("+ cargo test --no-run ..", flush=True)
    made = subprocess.run(["cargo", "test", "--locked", "--no-run", "--target", TARGET, "--message-format=json-render-diagnostics", *tests],
                          cwd=ROOT, env=env, stdout=subprocess.PIPE, text=True, check=True).stdout
    found, vow = [], None
    for line in made.splitlines():
        m = json.loads(line)
        if m.get("reason") == "compiler-artifact" and m.get("executable"):
            package = os.path.dirname(m["manifest_path"])
            if m["profile"]["test"]:
                # Cargo takes a name from every package that has it.
                if m["target"]["name"] in TESTS["vow-" + os.path.basename(package)]:
                    found.append((os.path.basename(package) + "-" + m["target"]["name"], package, m["executable"]))
            elif m["target"]["name"] == "vow":
                vow = m["executable"]
    if len(found) != sum(map(len, TESTS.values())) or not vow:
        sys.exit(f"cargo made {len(found)} tests and {vow}")

    # The examples are built here, and again there, where the files have to be the same.
    here = os.path.join(ROOT, "target", "release", "vow")
    out = os.path.join(WORK, "programs")
    shutil.rmtree(out, ignore_errors=True)
    os.makedirs(out)

    def example(job):
        name, source = job
        for target in ("freebsd-x86_64", "linux-x86_64"):
            subprocess.run([here, "build", source, "--target", target, "-o", os.path.join(out, name + "." + target)], check=True, capture_output=True)
        done = subprocess.run([os.path.join(out, name + ".linux-x86_64")], capture_output=True, cwd=out, timeout=600)
        with open(os.path.join(out, name + ".want"), "wb") as f:
            f.write(done.stdout + b"status %d\n" % (done.returncode % 256))
        os.remove(os.path.join(out, name + ".linux-x86_64"))
        return f"{name} {source}\n"

    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        listed = list(pool.map(example, programs()))
    with open(os.path.join(out, "list"), "w", encoding="utf-8") as f:
        f.writelines(listed)
    with open(os.path.join(out, "count"), "w", encoding="utf-8") as f:
        f.write(str(len(listed)))
    with open(os.path.join(out, "tests"), "w", encoding="utf-8") as f:
        f.writelines(" ".join(t) + "\n" for t in sorted(found))
    with open(os.path.join(out, "vow-path"), "w", encoding="utf-8") as f:
        f.write(vow)
    with tarfile.open(os.path.join(WORK, "work.tar"), "w") as tar:
        # Everything has the same place there: the tests know it.
        for path in subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT, text=True).split("\0"):
            if path and os.path.lexists(os.path.join(ROOT, path)):
                tar.add(os.path.join(ROOT, path))
        for path in [out, vow, *(e for _, _, e in found)]:
            tar.add(path)
    print(f"{len(found)} tests and {len(listed)} programs")


# What a machine does once it has started. `/dev/vtbd1` has the work, and what is written to `/dev/vtbd2` is read here.
GUEST = r"""#!/bin/sh
exec < /dev/null > /dev/console 2>&1
say() { echo "vow: $*"; }
say "started $(freebsd-version -ku | tr '\n' ' ')"
tar xpf /dev/vtbd1 -C / || say "no work"
pw useradd vow -m -s /bin/sh
mkdir -p @ROOT@/target/@TARGET@/tmp @ROOT@/target/tmp /results
chown -R vow:vow @TOP@ /results
# Tests crash programs by the hundred: what the system says of each would hide the rest.
sysctl kern.corefile=/dev/null kern.coredump=0 kern.logsigexit=0 > /dev/null
# `kcmp` of a process with itself, by which locks of files know their file, has to work without the right to look into other processes.
sysctl security.bsd.unprivileged_proc_debug=0 > /dev/null
export ASSUME_ALWAYS_YES=yes
export PATH="$PATH:/usr/local/sbin:/usr/local/bin"
pkg install @PACKAGES@ > /results/packages 2>&1 &&
  pkg install "$(python3 -c 'import sys; print("py3%d-sqlite3" % sys.version_info[1])')" >> /results/packages 2>&1 ||
  { say "FAILED packages"; tail -5 /results/packages; }
ln -s /usr/local/bin/bash /bin/bash
# The certificates of 14.5 are files of their own, and `docs/TLS.md` says what to do about it.
[ -e /etc/ssl/cert.pem ] || cat /usr/share/certs/trusted/*.pem > /etc/ssl/cert.pem
# How many connections may wait at a listener. There are 128 otherwise, whatever the program asks for.
sysctl kern.ipc.soacceptqueue=1024 > /dev/null
say "ready"
cat > /tmp/programs.sh <<'END'
cd @ROOT@/target/freebsd/programs
vow=@VOW@
export VOW_CACHE_DIR=/tmp/vow-cache
"$vow" --version > /results/version 2>&1 || echo "vow: FAILED vow --version"
while read name source; do
  { timeout 300 ./$name.freebsd-x86_64; echo "status $?"; } < /dev/null > /results/$name.out 2> /results/$name.err
  if cmp -s $name.want /results/$name.out; then echo "ok program $name"; else echo "FAILED program $name"; fi
  timeout 600 "$vow" build $source -o /tmp/again < /dev/null > /results/$name.build 2>&1
  cmp $name.freebsd-x86_64 /tmp/again || echo "FAILED program $name is another when it is built here"
done < list > /results/programs
echo "vow: programs: $(grep -c ^ok /results/programs) of $(wc -l < list | tr -d ' ') right"
grep ^FAILED /results/programs | sed 's/^/vow: /'
END
cat > /tmp/tests.sh <<'END'
cd @ROOT@/target/freebsd/programs
run_test() {
  cd "$2"
  began=$(date +%s) limit=@LIMIT@
  # It takes 300 to 600 seconds.
  [ "$1" != backend-par ] || limit=$((limit * 3 / 2))
  if CARGO_MANIFEST_DIR="$2" timeout -k 10 $limit "$3" < /dev/null > "/results/test-$1" 2>&1; then
    echo "vow: ok $1 ($(($(date +%s) - began)) s)"
  else
    echo "vow: FAILED $1, status $? ($(($(date +%s) - began)) s): $(grep '^test .* FAILED' /results/test-$1 | cut -d' ' -f2 | tr '\n' ' ')"
  fi
}
grep -E "^(@TESTS@) " tests | grep "^$1-" > "/tmp/tests-$1"
while read name dir exe; do run_test "$name" "$dir" "$exe"; done < "/tmp/tests-$1"
END
# What begins with the system does so without SIGHUP and SIGTSTP, and a shell gives that to what it starts.
as_user() {
  python3 -c 'import os, signal, sys
for s in signal.valid_signals():
    if s not in (signal.SIGKILL, signal.SIGSTOP):
        try: signal.signal(s, signal.SIG_DFL)
        except OSError: pass
os.execvp("su", ["su", "-l", "vow", "-c", "sh " + sys.argv[1]])' "$1"
}
# What a test that does not end waits for, and who takes the memory: only root can ask for all of it.
cat > /tmp/look.sh <<'END'
while sleep 10; do
  { echo "== $(date '+%T')"; top -b -o res 8 | tail -15; netstat -m | head -3; } >> /results/memory 2>&1
  ps -axwwo etimes,command | sed 's/^ *//' | grep "^[0-9]* @ROOT@/target/@TARGET@/" | while read age command; do
    name=$(basename "${command%% *}")
    [ "$age" -lt @STUCK@ ] || [ -e "/results/stuck-$name" ] ||
      { echo "$name after $age s"; ps -axwwdo pid,ppid,state,wchan,vsz,rss,etimes,command -U vow; procstat -kk $(pgrep -U vow); netstat -anp tcp | grep -v TIME_WAIT; } > "/results/stuck-$name" 2>&1
  done
done
END
sh /tmp/look.sh &
# The programs run with every protection that there is; Node needs pages that can be written and executed.
strict="kern.elf64.allow_wx kern.elf64.aslr.enable kern.elf64.aslr.stack"
usual=$(sysctl -e $strict)
sysctl kern.elf64.allow_wx=0 kern.elf64.aslr.enable=1 kern.elf64.aslr.stack=1 > /results/strict 2>&1 || say "FAILED settings: $(cat /results/strict)"
as_user /tmp/programs.sh
sysctl $usual > /dev/null
# Most of these tests wait more than they compute. (`su` in the background stops for the terminal.)
echo 'sh /tmp/tests.sh backend & sh /tmp/tests.sh cli; wait' > /tmp/rows.sh
as_user /tmp/rows.sh
ran=$(ls /results | grep -c ^test-) all=$(grep -cE "^(@TESTS@) " @ROOT@/target/freebsd/programs/tests)
[ "$ran" = "$all" ] || say "FAILED: only $ran of $all tests have run"
dmesg > /results/kernel
tar cf /dev/vtbd2 -C / results
say "finished"
shutdown -p now
"""


def least_free(text):
    """The three of the samples of `top` in `text` with the least free memory."""
    def free(sample):
        found = re.search(r"^Mem:.*?(\d+)([KMG]) Free", sample, re.M)
        return int(found[1]) << {"K": 10, "M": 20, "G": 30}[found[2]] if found else sys.maxsize
    samples = re.split(r"^(?=== )", text, flags=re.M)
    return "".join(sorted(sorted(samples, key=free)[:3]))


def machine(release):
    """Runs the work in a machine of one release. What went wrong there."""
    image = fetch(f"{SITE}/VM-IMAGES/{release}-RELEASE/amd64/Latest/FreeBSD-{release}-RELEASE-amd64-BASIC-CLOUDINIT-ufs.qcow2.xz",
                  RELEASES[release][0])
    here = os.path.join(WORK, "machine-" + release)
    shutil.rmtree(here, ignore_errors=True)
    os.makedirs(os.path.join(here, "seed"))
    disk, results = os.path.join(here, "disk.qcow2"), os.path.join(here, "results.raw")
    with open(disk, "wb") as f:
        run("xz", "-dc", "-T0", image, stdout=f)
    run("qemu-img", "resize", "-q", disk, "+8G")
    with open(results, "wb") as f:
        f.truncate(256 << 20)
    with open(os.path.join(WORK, "programs", "vow-path"), encoding="utf-8") as f:
        vow = f.read()
    script = GUEST
    for name, value in {"ROOT": ROOT, "TOP": os.sep.join(ROOT.split(os.sep)[:3]),
                        "TARGET": TARGET, "PACKAGES": PACKAGES, "VOW": vow, "LIMIT": str(LIMIT),
                        "STUCK": str(STUCK), "TESTS": os.environ.get("VOW_FREEBSD_TESTS", ".*")}.items():
        script = script.replace(f"@{name}@", value)
    with open(os.path.join(here, "seed", "user-data"), "w", encoding="utf-8") as f:
        f.write(script)
    with open(os.path.join(here, "seed", "meta-data"), "w", encoding="utf-8") as f:
        f.write("instance-id: vow\nlocal-hostname: vow\n")
    seed = os.path.join(here, "seed.iso")
    run("genisoimage", "-quiet", "-output", seed, "-volid", "cidata", "-joliet", "-rock", os.path.join(here, "seed"))
    drive = lambda file, kind: ["-drive", f"file={file},format={kind},if=virtio,cache=unsafe"]
    command = ["qemu-system-x86_64", "-enable-kvm", "-cpu", "host", "-smp", os.environ.get("VOW_FREEBSD_CPUS", "4"),
               "-m", os.environ.get("VOW_FREEBSD_MEMORY", "10G"), "-display", "none",
               "-serial", "stdio", "-monitor", "none", "-no-reboot",
               *drive(disk, "qcow2"), *drive(os.path.join(WORK, "work.tar") + ",readonly=on", "raw"), *drive(results, "raw"),
               "-cdrom", seed, "-nic", "user,model=virtio-net-pci"]
    wrong, finished, programs, began = [], False, None, time.monotonic()
    with open(os.path.join(here, "console"), "w", encoding="utf-8") as log:
        child = subprocess.Popen(["timeout", str(60 * MINUTES), *command], stdout=subprocess.PIPE, stdin=subprocess.DEVNULL, text=True, errors="replace")
        for line in child.stdout:
            log.write(line)
            log.flush()
            found = re.search(r"vow: (.*)", line)
            if found:
                text = found[1].rstrip()
                print(f"{release} {time.monotonic() - began:5.0f} s: {text}", flush=True)
                finished = finished or text == "finished"
                programs = programs or re.fullmatch(r"programs: (\d+) of (\d+) right", text)
                if text.startswith("FAILED"):
                    wrong.append(text)
        child.wait()
    # What did not run says nothing. The number of programs is that of the machine that made them.
    with open(os.path.join(WORK, "programs", "count"), encoding="utf-8") as f:
        count = f.read()
    if not programs or not programs[1] == programs[2] == count:
        wrong.append(f"{programs[0] if programs else 'no word of the programs'}, and there are {count}")
    if finished:
        run("tar", "xf", results, "-C", here)
    else:
        wrong.append("the machine did not come to an end")
        with open(os.path.join(here, "console"), encoding="utf-8") as f:
            print("".join(f.readlines()[-60:]))
    for path in sorted(glob.glob(os.path.join(here, "results", "test-*"))):
        with open(path, encoding="utf-8", errors="replace") as f:
            text = f.read()
        if "test result: ok" not in text:
            print(f"----- {release}: {os.path.basename(path)}\n{text[-20000:]}")
        for line in sorted(set(re.findall(r"skipped: .*", text))):
            print(f"{release} {os.path.basename(path)[5:]}: {line}")
    if wrong:
        # The last of what the system said, who had the memory when the least was free, and what did not end.
        for path in [os.path.join(here, "results", name) for name in ("kernel", "memory")] + sorted(glob.glob(os.path.join(here, "results", "stuck-*"))):
            if os.path.exists(path):
                with open(path, encoding="utf-8", errors="replace") as f:
                    text = f.read()
                name = os.path.basename(path)
                print(f"----- {release}: {name}\n{text[-3000:] if name == 'kernel' else least_free(text) if name == 'memory' else text[:20000]}")
    return [f"{release}: {w}" for w in wrong]


def main():
    if sys.argv[1:] == ["build"]:
        build()
    elif sys.argv[1:2] == ["run"] and sys.argv[2:] and all(r in RELEASES for r in sys.argv[2:]):
        with concurrent.futures.ThreadPoolExecutor() as pool:
            wrong = [w for ws in pool.map(machine, sys.argv[2:]) for w in ws]
        print("\n".join(wrong))
        sys.exit(bool(wrong))
    else:
        sys.exit(__doc__)


main()
