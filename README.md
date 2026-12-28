# A declarative calculus for Lean and its interpretation in HOL Light

[**Read the preprint (PDF)**](docs/Lean-interpretation-preprint.pdf) · [LaTeX source](docs/Lean-interpretation-preprint.tex) · [Source calculus](Lean-HOL-Light/details/lean-source-calculus.md) · [Proof guide](proofs/README.md)

This repository gives a formal interpretation of a bounded, declarative type theory for Lean in HOL Light. It constructs a model as declarations are added, preserves the meanings of earlier declarations, and proves that typing and definitional equality are sound in the model.

**Theorem 9.5** in the preprint gives the uniform interpretation theorem. **Theorem 9.6** rules out a closed proof of `∀ P : Prop, P` under the stated assumptions. The [scope guide](docs/interpretation-scope.md) explains the treatment of primitive operations, postulates, and the differences from Lean 4.36.0. The theorem concerns the specified calculus. Applying it to a particular Lean file would require a checked connection to that calculus.

The generic proofs use the three stock HOL Light axioms and take the size condition as a hypothesis. A separate application adds one closed size axiom on a fixed type. The model handles nested mutual inductive families, proof irrelevance, propositional extensionality, choice and quotients. Examples carry source proofs and computations through to HOL theorems about addition, nested trees and quotients.

## Install and check the proofs

The tested environment is Ubuntu 24.04 on x86-64 under WSL2. Use a Bash shell on Linux or in WSL. Choose a path without spaces. No Lean installation is needed to replay the HOL Light development.

### 1. Install the tools and clone this repository

```bash
sudo apt-get update
sudo apt-get install -y build-essential ca-certificates curl git libgmp-dev \
  opam pkg-config python3 tar unzip
git clone https://github.com/thalesant/Lean2HOL.git
cd Lean2HOL
```

### 2. Prepare OCaml

Run `opam init --bare` once if you have never initialized opam. Create the dedicated switch once and install the dependencies.

```bash
opam switch create hol-universe-fork-5.5.2 ocaml-base-compiler.5.5.2
eval "$(opam env --switch=hol-universe-fork-5.5.2 --set-switch)"
opam install ocamlfind camlp5.8.05.03 camlp-streams.5.0.1 zarith.1.14 num.1.6
```

If you already have a compatible switch with these packages, set `LH_SWITCH` to its name, for example `export LH_SWITCH=my-switch`. The build and replay scripts use that variable.

### 3. Download and build the pinned HOL Light release

```bash
bash scripts/install-hol-light.sh
```

The [installer](scripts/install-hol-light.sh) downloads the kernel and standard libraries directly from [John Harrison's HOL Light repository](https://github.com/jrh13/hol-light/tree/096417cac706ff0818f739bbc19f2ed499e43283) at commit `096417cac706ff0818f739bbc19f2ed499e43283`. It verifies the [source archive](https://codeload.github.com/jrh13/hol-light/tar.gz/096417cac706ff0818f739bbc19f2ed499e43283) against the pinned SHA-256 digest before extraction and builds in `hol-light/`. It leaves an existing `hol-light/` directory untouched. The upstream build can report `commit unknown` when built from a tarball.

### 4. Replay the complete development

```bash
bash scripts/replay.sh --with-application --paper
```

Allow tens of minutes. The command starts a fresh HOL Light process. It checks the generic proofs, the fixed-carrier application, the preprint examples, and the theorem and axiom audits. It prints the paths of the transcripts in `.local/`. Check the command's exit status. The following lines appear across the main and child logs on a successful run.

```text
GENERIC | ETA_AX SELECT_AX INFINITY_AX | oc_sizes k is a premise
APPLICATION | ETA_AX SELECT_AX INFINITY_AX LEAN_SIZES_AX | 4 axioms
PASS transports | data rows, parity and Boolean quotients | 3 stock axioms
PASS native transports | parity and Boolean quotients | 4 axioms
PASS paper parent | 3 stock axioms
```

For the generic proof alone, run `bash scripts/replay.sh`. The [reproduction guide](docs/reproduction.md) gives the manual build, measured resources, log checks, and instructions for rebuilding the manuscripts.

## Reading the development

| Start with | What it covers |
|---|---|
| [Preprint](docs/Lean-interpretation-preprint.pdf) · [TeX](docs/Lean-interpretation-preprint.tex) | The complete source calculus, model and proofs. Appendix F maps the numbered results to HOL modules. Appendix G prints the central definitions. |
| [Mathematical account](docs/Lean-interpretation.pdf) · [TeX](docs/Lean-interpretation.tex) | The interpretation and its proofs, assuming familiarity with the [source calculus](Lean-HOL-Light/details/lean-source-calculus.md). |
| [Uniform soundness](proofs/uniform/soundness.ml) · [Consistency](scripts/check-paper.ml) | The formal conclusions and their hypotheses. |
| [Application](proofs/application/size_audit.ml) · [Examples](scripts/check-transports.ml) | The fixed size axiom and worked transports to HOL. |
| [Formalization plan](docs/formalization-plan.md) · [Proof inventory](docs/proof-obligations.md) | Architecture, dependencies and the 690 selected audit entries. |
| [Kernel comparisons](docs/interpretation-scope.md#what-the-kernel-probes-establish) | What Lean 4.36.0 accepts in the controlled experiments and how the declarative rules differ. |

The `Lean-HOL-Light/` directory holds the original specification, comparison evidence and checked starting lemmas. The separately built `hol-light/` directory contains the upstream prover. This public repository starts with a single snapshot. Development notes refer to earlier stage identifiers and local logs as historical context. Those earlier commits and private transcripts are outside the public repository.

## Optional Lean experiments

With [Elan](https://github.com/leanprover/elan) installed, use the pinned Lean release for the experiments in Appendix C.

```bash
elan toolchain install leanprover/lean4:v4.36.0
lean +leanprover/lean4:v4.36.0 scripts/kernel-comparison.lean
lean +leanprover/lean4:v4.36.0 scripts/kernel-comparison-abc.lean
lean +leanprover/lean4:v4.36.0 --run scripts/kernel-survey.lean
```

Experiment A constructs an isolated environment with a replacement arithmetic declaration. B and C test recursor reduction and universe specialization. The survey counts syntactic shapes in Init. It does not validate entire library histories.

## Resume or restart in WSL

For interactive work, start the [launcher](Lean-HOL-Light/details/hol-light/README.md) from the repository root, optionally inside a `tmux` session.

```bash
opam exec --switch="${LH_SWITCH:-hol-universe-fork-5.5.2}" -- \
  bash Lean-HOL-Light/details/hol-light/start.sh "$PWD/hol-light"
```

After `READY 13`, load the cumulative proof driver at the HOL prompt.

```ocaml
loadt (Filename.concat (Filename.dirname project_root) "proofs/replay.ml");;
```

See the [proof guide](proofs/README.md) for the dependency order and the [paper supplement instructions](docs/interpretation-scope.md#where-to-check-the-mathematical-consequences) for the isolated native application.

## Licenses and acknowledgments

The project code is distributed under the [MIT license](LICENSE). The documentation and preprint are distributed under [CC BY 4.0](LICENSE-docs.md). The external [HOL Light distribution](https://github.com/jrh13/hol-light/blob/096417cac706ff0818f739bbc19f2ed499e43283/LICENSE) retains its own license notices.

The [con-leche project](https://github.com/leanprover/con-leche) was an inspiration and a guiding influence. The preprint gives references and includes an AI use statement at the end.
