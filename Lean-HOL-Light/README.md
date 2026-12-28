# Interpreting bounded Lean in HOL Light

**For the mathematics**, start with [the paper](../docs/Lean-interpretation.pdf) and the [source calculus](details/lean-source-calculus.md). The [LaTeX source](../docs/Lean-interpretation.tex) is self-contained.

**For formalization**, follow the [live HOL Light instructions](details/hol-light/README.md). They cover a fresh installation, startup, reconnecting, testing changes and recovering after a restart. The archive supplies the [13 kernel-checked proofs](details/hol-light/coherence.ml) and their [statements](details/hol-light/results.txt). Install the pinned external tools separately. No files or running processes from an earlier project are needed.

| Tool | Version | Exact revision |
|---|---|---|
| HOL Light | **3.2.0+** | [`096417cac706ff0818f739bbc19f2ed499e43283`](https://github.com/jrh13/hol-light/tree/096417cac706ff0818f739bbc19f2ed499e43283) |
| Lean | **4.36.0** | [`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) |

The checked starting point is `OC_MODEL`. It proves coherent coding, well-founded membership and packing under a size premise. The remainder of the interpretation, including the uniform theorem, is a mathematical proof. The [review](details/review.md) identifies the next formalization task. The [scope note](details/lean-source-limitations.md) and [comparison](details/lean-source-comparison.md) explain what the theorem covers and how the written rules relate to the Lean kernel. The linked examples and test transcripts are reference material.

## Reading order

| Question | Where to look |
|---|---|
| What is the theorem, and why do the assignment and ceiling matter? | §§1 and 9.3. Proposition 9.4 states the source result. |
| How can one HOL type contain every needed level? | §2.1 gives the axiom, the coherent coding theorem and the exact rule for packing a predicate. §§2.2–3 define the tags, decoding and function operations. |
| Which parts of soundness are independent of a particular model? | §4 gives the language, signature, evaluation and relative theorem. A realization is supplied separately. |
| What takes the place of a new recursion theorem for each declaration? | §§5–6 give dependent recursion and a size bound for each fiber. |
| How can one recover a shared earlier specialization? | §7, especially Theorems 7.4 and 7.6. Read [one list, two induction hypotheses](details/one-list-two-motives.md) first. |
| Where are the public equations and choices justified? | §§8–9.4. Source axioms are tested in their actual prefixes. |
| Can one quantify over the whole input in HOL Light? | §9.5, Theorem 9.5. The common coding is chosen before the input. |
| How does a proof become a theorem marked `|-`? | §10. Relating the conclusion to native arithmetic is an additional mathematical step. |

## Reproduction

The project maintains one manuscript in `docs/`. Run `pdflatex -no-shell-escape Lean-interpretation.tex` three times there to rebuild the PDF. Git revision `d7eddc3` preserves the original archive. The [checksums](SHA256SUMS.txt) cover every other file in this directory tree, using paths relative to this file.
