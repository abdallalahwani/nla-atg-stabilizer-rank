"""Rebuild the upstream dependency at its pinned revision using Python 3.10+."""
import hashlib
import io
import re
import sys
import tarfile
import urllib.request
from pathlib import Path

PIN = "639bc593ecc93f4f34983acaf6c1266f64f1c86f"
URL = f"https://codeload.github.com/unitaryfoundation/stabrank-research/tar.gz/{PIN}"
EXPECTED = "a94c01f12aee931a5d2060784853f3ca949489f5c66f8641f8f03dae172c43ab"
ROOT = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    dest = ROOT / "Origin.lean"
    if dest.exists():
        if digest(dest.read_bytes()) == EXPECTED:
            print("Origin.lean is already present and matches the verified dependency.")
            return
        raise SystemExit("Origin.lean exists with different contents. Use a fresh directory.")
    if len(sys.argv) > 1:
        archive = Path(sys.argv[1]).read_bytes()
    else:
        print(f"Fetching {URL}", flush=True)
        with urllib.request.urlopen(URL, timeout=120) as response:
            archive = response.read()
    # Only read Lean files as text, without extracting paths or running code.
    sources = {}
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as tar:
        for member in tar:
            m = re.fullmatch(r"[^/]+/lean-projector/Projector/(\w+)\.lean", member.name)
            if m and member.isfile():
                sources[m[1]] = tar.extractfile(member).read().decode("utf-8")
    seen = []

    def walk(name):
        if name in seen:
            return
        for dep in re.findall(r"^import Projector\.(\w+)", sources[name], re.M):
            walk(dep)
        seen.append(name)

    walk("LinearFidelity")
    walk("Comparison")
    result = "import Mathlib\n"
    for name in seen:
        body = sources[name]
        result += f"\n-- {name}\nsection\n" + re.sub(r"^import .+", "", body, flags=re.M)
        result += "\n" + "end\n" * (1 + body.count("noncomputable section"))
    data = result.encode("utf-8")
    if digest(data) != EXPECTED:
        raise SystemExit("Pinned upstream sources did not reproduce Origin.lean.")
    dest.write_bytes(data)
    print(f"Verified {len(seen)} upstream modules. Origin.lean SHA-256 {EXPECTED}")


if __name__ == "__main__":
    main()
