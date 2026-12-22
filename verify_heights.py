"""Match the coefficients used by InputRows.witness against heights.txt."""
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
SHA256 = "a41be8756fd9aa408cb656cd148dbdbf9b6c1564db23badff1a7af2325ac6532"


def expression(parts):
    if len(parts) == 1:
        return parts[0]
    n = len(parts) // 2
    return f"({expression(parts[:n])} + ({expression(parts[n:])} <<< {32256*n}))"


def heights():
    lines = (ROOT / "Overlap/Packed.lean").read_text(encoding="utf-8").splitlines()
    order = ", ".join(f"a{i}" for i in range(107))
    rows = [s for s in lines if s.startswith("def a")]
    if len(rows) != 107 or [s for s in lines if s.startswith("def A ")] != [
        f"def A : List Nat := [{order}]"
    ]:
        raise SystemExit("Expected A = [a0, ..., a106] in ascending order")
    for i, row in enumerate(rows):
        parts = re.findall(r"0x[0-9a-fA-F]+", row)
        if len(parts) != 8 or row != f"def a{i} : Nat := {expression(parts)}":
            raise SystemExit(f"Unexpected expression at a{i}")
        for part in parts:
            value = int(part, 16)
            if value.bit_length() > 32256:
                raise SystemExit(f"Overlapping coefficients at a{i}")
            for _ in range(256):
                yield value % (1 << 126)
                value >>= 126


def main():
    raw = (ROOT / "heights.txt").read_bytes()
    lines = raw.split(b"\n")
    if lines.pop() != b"":
        raise SystemExit("Missing final LF")
    if len(lines) != 219136:
        raise SystemExit(f"Expected 219136 heights, found {len(lines)}")
    for i, (v, line) in enumerate(zip(heights(), lines, strict=True)):
        if str(v).encode("ascii") != line:
            raise SystemExit(f"Index {i}: Lean={v}, file={line!r}")
    digest = hashlib.sha256(raw).hexdigest()
    if digest != SHA256:
        raise SystemExit(f"Unexpected heights.txt SHA-256: {digest}")
    print(f"OK: {len(lines)} heights match in order. SHA-256 {digest}")


if __name__ == "__main__":
    main()
