"""Check source identity from an offline checkout, without executing external code."""
from hashlib import sha256
import json
from pathlib import Path
import sys

PIN = "7ab4f7d8784064866316540d42d7ca482fd7b85b"
RECEIPT = "docs/verification/ruzsa-uniform-20261213/receipt.json"
RECEIPT_DIGEST = "45c53f94739c695b03f7603052fe814776c4cef201c1b4dbbdea2265ffcf78a8"


def check(root):
    data = (root / RECEIPT).read_bytes()
    if sha256(data).hexdigest() != RECEIPT_DIGEST:
        raise ValueError(f"Expected receipt from commit {PIN}")
    report = json.loads(data)
    if report["status"] != "PASS" or "Conjectures.Ruzsa.ruzsa" not in report["required_endpoints"]:
        raise ValueError("Unexpected upstream endpoint or verification status")
    for group, expected in [("source_sha256", 29), ("input_sha256", 35)]:
        hashes = report[group]
        if len(hashes) != expected:
            raise ValueError(group)
        for filename, digest in hashes.items():
            if sha256((root / filename).read_bytes()).hexdigest() != digest:
                raise ValueError(filename)
    print("Match: 29 source modules and all 35 recorded inputs. No proof build was run by this script.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Pass the local path of the solved-conjectures checkout")
    check(Path(sys.argv[1]))
