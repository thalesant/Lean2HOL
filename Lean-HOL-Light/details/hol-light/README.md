# A live HOL Light session

The [proof source](coherence.ml) rebuilds all **13 theorems** in a clean HOL Light process. [Printed statements](results.txt) give the expected results in the same order. The last one, `OC_MODEL`, uses one witness for coding, membership and packing. Its size condition is an implication premise. The general interpretation in the manuscript still has a mathematical proof.

## First check for an existing session

In Linux or WSL, use `tmux ls`. If `lean-hol` exists, attach with `tmux attach -t lean-hol`, confirm the project directory and follow **Resume** below. A new project starts clean. The archive contains sources and evidence, with no running state or dependency on a previous project.

## First installation

| Component | Pin |
|---|---|
| [HOL Light](https://github.com/jrh13/hol-light/tree/096417cac706ff0818f739bbc19f2ed499e43283) | **3.2.0+** at `096417cac706ff0818f739bbc19f2ed499e43283`. The plus is part of the version. The commit selects the source. |
| [Lean](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) | **4.36.0** at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The archive's `lean-toolchain` selects this release in Elan. Lean is needed only for source experiments. |
| Interactive replay environment | Ubuntu 24.04 under WSL, OCaml 5.5.2, Camlp5 8.05.03, Zarith 1.14, OCamlfind and tmux. |

Start in the `Lean-HOL-Light/` directory containing `SHA256SUMS.txt`. Use a Linux filesystem and a path without spaces for the HOL Light build. Install Bash, a C build toolchain, GNU Make, opam, GMP development headers, pkg-config, tmux, curl, tar and coreutils if missing. The first installation fetches ordinary external dependencies. A later start can use the existing build offline.

```bash
sha256sum -c SHA256SUMS.txt
# First use of opam only
opam init --bare
# Create this switch once, or use an existing compatible switch
opam switch create lean-hol-552 ocaml-base-compiler.5.5.2
eval "$(opam env --switch=lean-hol-552 --set-switch)"
opam install ocamlfind camlp5.8.05.03 zarith.1.14
```

Build from the pinned source once. Stop if a command fails. Keep the stock tree separate from your proof files. This example uses a fresh directory and verifies the downloaded archive before extracting it.

```bash
(
  set -eu
  pin=096417cac706ff0818f739bbc19f2ed499e43283
  H="$HOME/hol-light-096417ca"
  mkdir "$H"
  cd "$H"
  curl -fLsS "https://codeload.github.com/jrh13/hol-light/tar.gz/$pin" -o hol.tar.gz
  echo 'b214ec9cf686b7169ea07d1931ad57a6a45ccc5b814fc989c37dd2bd751ab456  hol.tar.gz' | sha256sum -c -
  tar -xzf hol.tar.gz --strip-components=1
  make
  ./hol.sh -version
)
```

The [upstream build](https://github.com/jrh13/hol-light/blob/096417cac706ff0818f739bbc19f2ed499e43283/Makefile) can report `commit unknown` for a source archive. The archive hash and the source checks in the launcher identify that build. A clean Git checkout at the same commit also works. If you move a built directory, rebuild it to refresh paths in `hol.sh`.

For Lean experiments, with Elan installed run `elan toolchain install leanprover/lean4:v4.36.0` once. Run `lean --version` at the archive root and check the commit. Try `lean details/evidence/motives/Compute.lean`. Some other examples intentionally fail. Their expected diagnostics are in the evidence folders. A second release mentioned in one comparison is only a test case.

## Start

From the project root in a terminal, run `tmux new-session -s lean-hol`. **Inside** that shell run

```bash
eval "$(opam env --switch=lean-hol-552 --set-switch)"
bash details/hol-light/start.sh "$HOME/hol-light-096417ca"
```

The [launcher](start.sh) checks key source hashes and starts the stock toplevel. Its [initialization file](session.ml) loads the full `Library/card.ml` and then `coherence.ml`. Allow time for the standard library. Look for both `PASS stock axiom check` and `READY 13 | HOL Light 3.2.0+` followed by your project root. Reject a run with a load error or exception, even if a prompt returns. At the HOL prompt enter

```ocaml
check_coherence ();;
OC_MODEL;;
```

Compare the conclusion with the last [printed result](results.txt). The [health check](health.ml) checks the version, proof-file digest, stock axioms, empty hypothesis lists and the current thirteen conclusions against their first checked bindings in this process. It does not certify later work. Running `needs "Library/card.ml";;` and then `loadt "/absolute/path/to/coherence.ml";;` in a clean stock session also replays the proofs without the helper.

## Resume and maintain

1. **Detach** with Ctrl-b then d. Keep the process and its WSL instance running. Closing HOL with Ctrl-d, shutting down WSL or rebooting loses the in-memory state. The process cannot move with a ZIP.
2. **Resume** with `tmux attach -t lean-hol`. At the HOL prompt inspect `project_root;;`, run `check_coherence ();;` and print the last accepted project theorem. Compare its statement, hypotheses and recorded inputs with your session note. From a noninteractive shell, `tmux capture-pane -p -t lean-hol -S -60` shows recent output without typing into the session.
3. **Extend** by keeping new proofs in project files. For example, after creating `proofs/next.ml`, enter `loadt (Filename.concat project_root "proofs/next.ml");;`. Inspect the resulting theorem, its hypotheses and the axiom list. Keep a small driver in dependency order and a note with the session name, tool versions, Git revision, file hashes, last accepted theorem and next test. Retain the command and output for each accepted change.
4. **Protect the known good state.** Use a second tmux session for risky loads. A failed file can leave definitions behind. A successful `needs` can skip an already loaded file. Neither command rolls back a changed dependency. If the baseline, a dependency or the axiom policy changes, start clean and replay the driver through every affected consumer. Keep the original process until the new one passes. Printed statements or saved OCaml values cannot restore checked theorems.
5. **Keep the generic session stock.** Put the application axiom below only in a separate application session after the generic checks pass. That session must audit its own axiom list. A stock-only health check should then reject it.

### From a noninteractive shell

If a chat has shell access but cannot attach interactively, inspect the pane first. When the dedicated session is idle at its HOL prompt, this sends a complete phrase including both semicolons. Read the **new** response beneath the command. An old success line is insufficient.

~~~bash
printf '%s' 'check_coherence ();;' | tmux load-buffer -b hol-probe -
tmux paste-buffer -d -b hol-probe -t lean-hol
tmux send-keys -t lean-hol Enter
tmux capture-pane -p -t lean-hol -S -25
~~~

Wait for the prompt and capture the pane again if necessary. Keep one writer per session.

## What the proof checks

The stock script defines four constants, proves thirteen results, calls `check_axioms ()`, checks for open hypotheses and prints the results. The retained [transcript](results.txt) came from a compiled stock run with the cardinal library through [CARD_LE_UNIONS](https://github.com/jrh13/hol-light/blob/096417cac706ff0818f739bbc19f2ed499e43283/Library/card.ml#L1377-L1385). The interactive replay uses the full library. Both runs leave the size axiom out.

The fresh interactive replay on 25 December 2026 matched all thirteen printed statements after whitespace normalization. The final theorem had no local hypotheses and the global list contained three stock axioms. After reconnecting, two deliberate changes were detected separately. Rebinding `OC_MODEL` to `OC_INSERT` failed the statement comparison. Editing the checked file on disk failed the digest check. Restoring each input restored the success signal.

## Notation

* `k i` is the paper's 𝕀ᵢ. `oc_small (k i)` is the class of its subsets of strictly smaller cardinality. The class is a predicate on predicates.
* `b n` in the general lemmas becomes `oc_small (k (SUC n))`. The shift accounts for the empty zero slot. `oc_stage (b n) c` is the paper's W at level n+1. The definition quantifies over every closed predicate, including ones with arbitrary values outside that stage.
* `OC_SEGMENTS`, `OC_COFINAL` and `OC_BOUND` prove the bound for a predicate within an arbitrary type. `OC_SHELL` removes the preceding level. `OC_FIRST`, `OC_DISJOINT` and `OC_GLUE` choose a single function. `OC_COHERENCE` applies them to the size sequence.
* `OC_WF` works for any family of supported predicates with cross-level injectivity. `OC_INTRO` and `OC_PACK` prove that a supported family of valid members has a valid code with exactly those members. `OC_MODEL` joins these proofs. Its statement needs only the forward size bound. The manuscript also proves a converse for the particular first-level construction. The remaining closure properties and the interpretation above them have paper proofs.

## Where to introduce the size axiom

Keep the generic file and its audit separate. In an application theory the following would be the two foundational declarations after the definitions have been loaded. This fragment is **outside the checked script**.

```ocaml
new_type ("lean_carrier",0);;
let LEAN_SIZES_AX = new_axiom
  `?k:num->lean_carrier->bool. oc_sizes k`;;
```

Use a fresh type name in a clean theory. In the [kernel operations for instantiation and axioms](https://github.com/jrh13/hol-light/blob/096417cac706ff0818f739bbc19f2ed499e43283/fusion.ml#L559-L579), type instantiation acts on a theorem. An axiom with a free type variable would also assert the size condition at `bool`, which is impossible. See [INST_TYPE](https://hol-light.github.io/references/HTML/INST_TYPE.html). The type parameter of the conditional theorem is safe for exactly the same reason. At `bool` its premise fails.

Apply choice to the existential axiom once. Instantiate the generic results at that carrier and sequence. For a final theorem check the exact conclusion, the local hypotheses, and the global axiom inventory against the three standard axioms plus this one closed sentence. A clean `check_axioms ()` in the generic session and this four-axiom audit in the application theory serve different purposes.
