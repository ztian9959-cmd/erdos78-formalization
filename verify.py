#!/usr/bin/env python3
"""Fast structural, line-ending, sorry-free, and optional Lean upstream-alignment verification."""
import argparse, os, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def strip_lean_comments(src: str) -> str:
    """Strip nested /- ... -/ block comments and -- line comments."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-":
                depth += 1; i += 2
            elif src[i:i+2] == "-/":
                depth -= 1; i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i:i+2] == "/-":
                depth = 1; i += 2
            elif src[i:i+2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(src[i]); i += 1
    return "".join(out)

def check_files():
    cohen_files = sorted((ROOT / "Cohen" / "Proofs").glob("*.lean"))
    li_reds = sorted((ROOT / "Li" / "reductions").glob("*.lean"))
    li_proofs = sorted((ROOT / "Li" / "proofs").glob("*.lean"))
    overlap_files = sorted((ROOT / "Overlap").glob("*.lean"))

    assert len(cohen_files) == 207, f"Expected 207 Cohen files, got {len(cohen_files)}"
    assert (ROOT / "Cohen" / "VerifyUpstream.lean").exists()
    assert len(li_reds) == 12, f"Expected 12 Li reductions, got {len(li_reds)}"
    assert len(li_proofs) == 18, f"Expected 18 Li proofs, got {len(li_proofs)}"
    assert len(overlap_files) == 6, f"Expected 6 Overlap files, got {len(overlap_files)}"

    all_lean = (
        cohen_files
        + [ROOT / "Cohen" / "VerifyUpstream.lean"]
        + li_reds
        + li_proofs
        + [ROOT / "Li" / "Complete.lean"]
        + overlap_files
    )
    crlf, sorries = [], []
    sorry_re = re.compile(r"(?<![A-Za-z0-9_])sorry(?![A-Za-z0-9_])")
    for p in all_lean:
        raw = p.read_bytes()
        if b"\r\n" in raw:
            crlf.append(str(p.relative_to(ROOT)))
        code = strip_lean_comments(raw.decode("utf-8"))
        for i, line in enumerate(code.splitlines(), 1):
            if sorry_re.search(line):
                sorries.append(f"{p.relative_to(ROOT)}:{i}")

    assert not crlf, f"CRLF found in: {crlf[:5]}"
    assert not sorries, f"Unexpected sorry token in: {sorries[:5]}"
    print(f"Structure OK: Cohen={len(cohen_files)}+1, Li={len(li_reds)}+{len(li_proofs)}+1, Overlap={len(overlap_files)} (all LF, 0 sorry in code)")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check-cohen-upstream", action="store_true",
                    help="Compile Cohen/VerifyUpstream.lean using prebuilt LEAN_PATH")
    ap.add_argument("--fc-dir", default=os.path.expanduser("~/open-math-agents/.oma/formal-conjectures"))
    ap.add_argument("--cohen-oleans", default=f"{os.path.expanduser('~/oma_review_78')}:{os.path.expanduser('~/oma_review_78/.rebuild-yn6vkwtg')}")
    args = ap.parse_args()

    check_files()
    if args.check_cohen_upstream:
        lean = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
        lake = os.path.expanduser("~/.elan/bin/lake")
        fc_lib = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=args.fc_dir, text=True).strip()
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{args.cohen_oleans}:{fc_lib}"
        r = subprocess.run([lean, str(ROOT / "Cohen" / "VerifyUpstream.lean")], env=env, text=True, capture_output=True)
        print(r.stdout.strip())
        if r.stderr.strip():
            print(r.stderr.strip(), file=sys.stderr)
        sys.exit(r.returncode)

if __name__ == "__main__":
    main()
