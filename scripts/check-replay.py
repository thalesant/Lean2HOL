"""Compare one fresh HOL startup log with the handoff's printed conclusions."""
from pathlib import Path
import re
import sys


root = Path(__file__).resolve().parents[1]
handoff = root / "Lean-HOL-Light"
expected = (handoff / "details/hol-light/results.txt").read_text(encoding="utf-8")
log = Path(sys.argv[1]) if len(sys.argv) > 1 else root / ".local/replay.log"
output = log.read_text(encoding="utf-8")

error = re.search(r"(?im)^\s*(?:exception:|error:|error in included file|fatal error:).*", output)
if error:
    sys.exit(error.group().strip())

ready = f"READY 13 | HOL Light 3.2.0+ | {handoff}"
startup, found, _ = output.partition(ready)
if not found:
    sys.exit(f"Missing readiness marker for this project: {ready}")

marker = "PASS stock axiom check"
if startup.count(marker) != 1 or expected.count("|-") != 13:
    sys.exit("Expected one stock audit and a 13-theorem reference")
printed = startup[:startup.index(marker) + len(marker)]
if not " ".join(printed.split()).endswith(" ".join(expected.split())):
    sys.exit("Printed conclusions differ from the handoff")
print("Matched 13 conclusions, stock audit and project path.")
