#!/usr/bin/env python3
"""Tries install.sh, or install.ps1 on Windows, with an archive of target/release/vow and a server on this machine.

    cargo build --release -p vow-cli && python3 ci/try_installer.py

It installs into an empty directory, once more over that while the installed `vow` runs, and must refuse an archive
with another checksum and a release without an archive for this system. On Windows it also installs a tool of apps/
(for install.sh that is in crates/cli/tests/apps/install.rs). PATH and everything else outside of a
temporary directory stays as it is. Standard library only."""

import functools
import hashlib
import http.server
import os
import platform
import subprocess
import sys
import tarfile
import tempfile
import threading

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WINDOWS = os.name == "nt"
VOW = "vow.exe" if WINDOWS else "vow"
TARGETS = {("Linux", "x86_64"): "x86_64-unknown-linux-musl", ("Linux", "aarch64"): "aarch64-unknown-linux-musl",
           ("Darwin", "arm64"): "aarch64-apple-darwin", ("Darwin", "x86_64"): "x86_64-apple-darwin",
           ("Windows", "AMD64"): "x86_64-pc-windows-msvc", ("Windows", "ARM64"): "aarch64-pc-windows-msvc"}


class Quiet(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *_):
        pass


def shells():
    """The commands that run the installer."""
    if not WINDOWS:
        return [["sh", os.path.join(ROOT, "install.sh")]]
    script = os.path.join(ROOT, "install.ps1")
    # As in the documentation, the text is evaluated and not run as a file, which Windows may forbid.
    text = f"$ErrorActionPreference = 'Stop'; Get-Content -Raw -LiteralPath '{script}' | Invoke-Expression"
    return [[shell, "-NoProfile", "-NonInteractive", "-Command", text] for shell in ("powershell", "pwsh")]


def attempt(shell, site, into, **more):
    env = dict(os.environ, VOW_BASE_URL=site, VOW_INSTALL_DIR=into, VOW_KEEP_PATH="1", **more)
    # A pattern for PowerShell, and letters that no code page of the West has.
    temp = os.path.join(os.path.dirname(os.path.dirname(into)), "Łódź [x]")
    os.makedirs(temp, exist_ok=True)
    env.update(TMPDIR=temp, TEMP=temp, TMP=temp)
    # PowerShell 7 names its modules there, and Windows PowerShell cannot load them.
    env = {k: v for k, v in env.items() if k.upper() != "PSMODULEPATH"}
    done = subprocess.run(shell, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    left = [name for name in os.listdir(temp) if "vow" in name]
    assert not left, f"{shell[0]} leaves {left}"
    return done.returncode, done.stdout.decode(errors="replace")


def try_with(shell, tmp, site, sums):
    # A name with a blank, and one that is not ASCII and a pattern.
    into = os.path.join(tmp, "somewhere else", "üŁ[x]")
    installed = os.path.join(into, VOW)

    def version():
        return subprocess.run([installed, "--version"], capture_output=True, text=True, check=True).stdout

    for text, says in ((sums.replace(sums[:8], "00000000", 1), "checksum"), ("0" * 64 + "  other.tar.gz\n", "no vow-")):
        with open(os.path.join(tmp, "site", "SHA256SUMS"), "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        status, out = attempt(shell, site, into)
        assert status != 0 and says in out, f"{shell[0]}: status {status}, {out}"
        assert not os.path.exists(installed), out
    if WINDOWS:
        # An archive without the program in it, and something that is none: `tar` says why.
        for name, says in (("empty", "does not hold the file"), ("broken", "ended with the status 1 and said: tar.exe: ")):
            status, out = attempt(shell, f"{site}/{name}", into)
            assert status != 0 and says in " ".join(out.split()), f"{shell[0]}: status {status}, {out}"
    with open(os.path.join(tmp, "site", "SHA256SUMS"), "w", encoding="utf-8", newline="\n") as f:
        f.write(sums)

    status, out = attempt(shell, site, into)
    assert status == 0 and "installed" in out and "is not in PATH" in out, f"{shell[0]}: status {status}, {out}"
    assert version().startswith("vow "), version()
    # `vow lsp` runs until its input ends.
    running = subprocess.Popen([installed, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.DEVNULL)
    try:
        status, out = attempt(shell, site, into)
        assert status == 0, f"{shell[0]}, while vow runs: status {status}, {out}"
        assert running.poll() is None and version().startswith("vow ")
    finally:
        running.kill()
        running.wait()
    # And what was in use is gone the next time.
    assert attempt(shell, site, into)[0] == 0
    assert os.listdir(into) == [VOW], os.listdir(into)
    if WINDOWS:
        try_tools(shell, site, into)
    os.remove(installed)
    print(f"ok   {shell[0]}")


def try_tools(shell, site, into):
    tool = os.path.join(into, "vwc.exe")

    def content():
        with open(tool, "rb") as f:
            return f.read()

    def install(how, says):
        status, out = attempt(shell, site, into, VOW_TOOLS=how)
        assert status == 0 and says in out, f"{shell[0]}, VOW_TOOLS={how}: status {status}, {out}"
        assert sorted(os.listdir(into)) == [".vow-tools", VOW, "vwc.exe"], os.listdir(into)

    with open(tool, "wb") as f:
        f.write(b"of somebody else")
    install("1", "did not install it")
    assert content() == b"of somebody else"
    install("force", "installed vwc.exe")
    good = content()
    assert subprocess.run([tool, "-c"], input=b"four", capture_output=True, check=True).stdout.strip() == b"4"
    # It is known now.
    install("1", "installed vwc.exe")
    assert content() == good
    status, out = attempt(shell, site, into, VOW_TOOLS="yes")
    assert status != 0 and "VOW_TOOLS" in out, out
    os.remove(tool)
    os.remove(os.path.join(into, ".vow-tools"))


def main():
    target = TARGETS.get((platform.system(), platform.machine()))
    if not target:
        sys.exit("there is no release for this system")
    with tempfile.TemporaryDirectory() as tmp:
        os.mkdir(os.path.join(tmp, "site"))
        vow = os.path.join(ROOT, "target", "release", VOW)
        archives = {f"vow-{target}.tar.gz": (vow, VOW)}
        if WINDOWS:
            tool = os.path.join(tmp, "vwc.exe")
            subprocess.run([vow, "build", os.path.join(ROOT, "apps", "vwc", "main.vow"), "-o", tool], check=True, stdout=subprocess.DEVNULL)
            archives[f"vow-tools-{target}.tar.gz"] = (tool, "vwc.exe")
        sums = ""
        for archive, (file, name) in archives.items():
            path = os.path.join(tmp, "site", archive)
            with tarfile.open(path, "w:gz") as tar:
                tar.add(file, name)
            with open(path, "rb") as f:
                sums += f"{hashlib.sha256(f.read()).hexdigest()}  {archive}\n"
        archive = f"vow-{target}.tar.gz"
        for name in ("empty", "broken"):
            path = os.path.join(tmp, "site", name)
            os.mkdir(path)
            with tarfile.open(os.path.join(path, archive), "w:gz") as tar:
                tar.add(__file__, "something")
            if name == "broken":
                with open(os.path.join(path, archive), "wb") as f:
                    f.write(b"this is no archive")
            with open(os.path.join(path, archive), "rb") as f, open(os.path.join(path, "SHA256SUMS"), "w", encoding="utf-8") as to:
                to.write(f"{hashlib.sha256(f.read()).hexdigest()}  {archive}\n")
        handler = functools.partial(Quiet, directory=os.path.join(tmp, "site"))
        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
            threading.Thread(target=server.serve_forever, daemon=True).start()
            try:
                for shell in shells():
                    try_with(shell, tmp, f"http://127.0.0.1:{server.server_port}", sums)
            finally:
                server.shutdown()


if __name__ == "__main__":
    main()
