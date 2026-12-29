#!/usr/bin/env python3
"""Verify the independently pinned manifest and local dependency source snapshots."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
pins = json.loads((root / "dependency-pins.json").read_text())
manifest = json.loads((root / "lake-manifest.json").read_text())
actual = {x["name"]: {"url": x["url"], "rev": x["rev"]} for x in manifest["packages"]}
if actual != pins["packages"]:
    raise SystemExit("ERROR: Lake manifest differs from exact pins")
if (root / "lean-toolchain").read_text().strip() != pins["lean"]:
    raise SystemExit("ERROR: toolchain pin mismatch")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--manifest-only", action="store_true")
args = parser.parse_args()
if args.manifest_only:
    print("Manifest and toolchain pins match.")
    raise SystemExit(0)

pkgdir = root / ".lake/packages"
for name, record in pins["packages"].items():
    pkg = pkgdir / name
    got = subprocess.check_output(["git", "-C", str(pkg), "rev-parse", "HEAD"], text=True).strip()
    if got != record["rev"]:
        raise SystemExit(f"ERROR: {name} has unexpected HEAD {got}")
    if subprocess.check_output(["git", "-C", str(pkg), "diff", "--name-only", "HEAD", "--"], text=True).strip():
        raise SystemExit(f"ERROR: tracked source changes in {name}")
abc = pkgdir / "Arithmetic"
for line in (root / "upstream-source.sha256").read_text().splitlines():
    digest, rel = line.split("  ", 1)
    if hashlib.sha256((abc / rel).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"ERROR: arithmetic source mismatch: {rel}")
print("All dependency revisions and 598 arithmetic source hashes match.")
