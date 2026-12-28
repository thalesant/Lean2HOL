# Stage 0 replay record

The clean run passed with all 13 statements matching, no open hypotheses and exactly the three stock axioms. Run `bash scripts/replay.sh` in Ubuntu 24.04 on the pinned stock HOL Light build. The local transcript is `.local/hol-replay.OP5OJqis.log`. The handoff itself is identical to `d7eddc3`.

The launcher checks [the archive manifest](../Lean-HOL-Light/SHA256SUMS.txt) via the wrapper, initializes the stock cardinal library and then loads the original proof. The [driver](replay.ml) checks the initial state. The [comparator](../scripts/check-replay.py) compares the ordered proof output to the [13 expected conclusions](../Lean-HOL-Light/details/hol-light/results.txt) up to whitespace and verifies the project path. This stage adds no logical declarations.

In the isolated development pane, `lh_check` accepted `OC_MODEL` against its own conclusion. The following negative controls were rejected for the indicated reasons.

| Input to `lh_check` | Failure |
|---|---|
| `OC_INSERT` against the conclusion of `OC_MODEL` | Wrong statement |
| `ASSUME` applied to truth, against truth | Open hypotheses |

The stock check passed again after the controls. No axiom was installed for testing.
