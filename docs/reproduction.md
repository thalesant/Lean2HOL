# Reproducing the preprint

Start from a clone of [the public repository](https://github.com/thalesant/Lean2HOL) in a path without spaces. Record the revision with `git rev-parse HEAD`. The repository contains the proof sources, audit lock and both manuscripts. The [README](../README.md#install-and-check-the-proofs) gives the standard installation, including the download of HOL Light from upstream. This guide gives the equivalent manual steps and explains the audits.

## Environment

The review machine used Ubuntu 24.04.4 under x86-64 WSL2, an Intel Core Ultra 9 285, about 31 GiB available to Linux, Bash, opam 2.6.1 and Python 3.12.3. The switch `hol-universe-fork-5.5.2` contained OCaml 5.5.2, Camlp5 8.05.03, camlp-streams 5.0.1, Zarith 1.14, num 1.6 and ocamlfind 1.9.9~preview. The implementation uses Unix fork.

Follow the [installation instructions](../Lean-HOL-Light/details/hol-light/README.md#first-installation) for prerequisites. From the extracted project root, verify the handoff with `(cd Lean-HOL-Light && sha256sum -c SHA256SUMS.txt)`. For a new opam installation initialize opam first. Use the following manual alternative only if you have not already prepared a switch and run the installer.

```bash
set -eu
switch=hol-universe-fork-5.5.2
opam switch create "$switch" ocaml-base-compiler.5.5.2
eval "$(opam env --switch="$switch" --set-switch)"
opam install ocamlfind camlp5.8.05.03 camlp-streams.5.0.1 zarith.1.14 num.1.6
pin=096417cac706ff0818f739bbc19f2ed499e43283
mkdir hol-light
mkdir -p .local
curl -fLsS "https://codeload.github.com/jrh13/hol-light/tar.gz/$pin" -o .local/hol.tar.gz
echo 'b214ec9cf686b7169ea07d1931ad57a6a45ccc5b814fc989c37dd2bd751ab456  .local/hol.tar.gz' | sha256sum -c -
tar -xzf .local/hol.tar.gz --strip-components=1 -C hol-light
(cd hol-light && make)
```

The pinned HOL Light is 3.2.0+. The launcher checks source hashes. Use `LH_SWITCH` to select a differently named compatible switch.

## Proofs and expected audits

Run `bash scripts/replay.sh --with-application --paper` at the root. This starts a fresh prover. The stock [driver](../proofs/replay.ml) checks the generic development. The first child runs the size application, including zero plus. The parent checks the [three example histories and consistency](../scripts/check-paper.ml) and [two transports](../scripts/check-transports.ml). A second child specializes the transports to the fixed carrier. The script compares input hashes, audits both branches and reports log paths under `.local/`. A successful OCaml exit by itself is insufficient.

* The stock list consists of `ETA_AX`, `SELECT_AX` and `INFINITY_AX`. The stock result has an explicit `oc_sizes k` premise.
* Both application processes check the four-axiom list below. Each introduces the same closed axiom independently. The fourth axiom is on a fixed type and neither child changes its parent.
* The historical register has 690 audited entries. The separate supplement checks additional conclusions, including `DT_ACTION`, `DT_PARITY` and `QT_RELATIONS`, without changing that register.

```text
APPLICATION | ETA_AX SELECT_AX INFINITY_AX LEAN_SIZES_AX | 4 axioms
SIZE AXIOM | ?k:num->lean_carrier->bool. oc_sizes k
FIXED | LH_FIXED_SOUND | closed instance of LH_UNIFORM_SOUND
```

Look for the following additional markers across the main and native logs.

```text
PASS paper | consistency, separation and three nested histories
PASS transports | data rows, parity and Boolean quotients | 3 stock axioms
Checked DT_PARITY_NATIVE
Checked QT_RELATIONS_NATIVE
PASS native transports | parity and Boolean quotients | 4 axioms
PASS paper parent | 3 stock axioms
```

### Measured resources and scope of the replay

Allow tens of minutes for the full command. The earlier cumulative run with the three installation examples took about 22 minutes. In this revision the unchanged stock and application logs passed the release checks again. The revised paper files ran on the live stock checkpoint. The three installation examples and the new generic transports together took about 13 minutes 24 seconds, including the large shared mutual example. The first attempt then stopped at a malformed lexer directive in the child launcher. After correcting it, replaying the transport file and isolated application took 6.67 seconds in total. The Linux high-water mark of this latter parent process was 4,806,016 KiB, including its inherited stock state. A sample during the larger installation showed about 8.7 GiB resident. These are separate observations, not a fresh end-to-end memory bound. Timings exclude dependency installation.

For incremental use see the [stock-session commands](interpretation-scope.md#where-to-check-the-mathematical-consequences). With the paper histories already loaded, start at `check-transports.ml`. Load Unix once per session. Avoid loading the size axiom in the shared stock process.

## Lean comparisons and manuscripts

Lean is needed only for the experiments. Verify commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` with the first command. The archive includes the [comparison cases](../scripts/kernel-comparison.lean), the [three additional experiments](../scripts/kernel-comparison-abc.lean) and the [stored declaration survey](../scripts/kernel-survey.lean).

```bash
lean +leanprover/lean4:v4.36.0 --version
lean +leanprover/lean4:v4.36.0 scripts/kernel-comparison.lean
lean +leanprover/lean4:v4.36.0 scripts/kernel-comparison-abc.lean
lean +leanprover/lean4:v4.36.0 --run scripts/kernel-survey.lean
```

The negative controls in A and C are expected. The recursor printed in B should include an induction hypothesis. The survey imports Init, counts stored inductive constants and checks the syntactic conditions in Appendix C.10. It is independent of the HOL proof.

The manuscripts are standalone pdfLaTeX sources. For a rebuild run the following with an up-to-date LaTeX distribution, Python 3.10 or newer and Poppler's `pdftotext` and `pdfinfo` available.

```bash
for paper in Lean-interpretation Lean-interpretation-preprint; do
  for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory=docs "docs/$paper.tex"
  done
done
python3 scripts/check-manuscripts.py --pdf
```

The checker compares the archive digest, shared statement and proof blocks, bibliography keys, HOL quotations, the result guide, [generated definitions](../scripts/paper_definitions.py) and embedded links. These checks do not judge the correctness of mathematical prose or prove a correspondence with Lean's executable kernel.
