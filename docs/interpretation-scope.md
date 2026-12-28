# Which interpretation has been checked?

Read the [preprint](Lean-interpretation-preprint.pdf) for the rules and mathematical proofs. The [shorter manuscript](Lean-interpretation.pdf) has the same numbered mathematical results. The [source document](../Lean-HOL-Light/details/lean-source-calculus.md) is unchanged, Git blob `e1370abdc2cb9d95dc586aed75b135f9e1e49ef6`. The following conventions specify the instance of that document used here. They also identify what has to be proved before a result about these judgments can be applied to an exported library.

## Where the boundary is

* **Designation.** The source gives computation rules for designated declarations and leaves their identification as input. The history theorem uses [lh_catalog](../proofs/primitives/catalog.ml) in the [submitted transactions](../proofs/history/written_block.ml). It does not quantify over arbitrary identifications of a binary function with primitive addition. Both the numerical rule and unfolding would then apply. Designating the first projection would imply `0 ≡ add 0 1 ≡ succ (add 0 0) ≡ 1`. A family of propositions on naturals that is true at zero and false at successors converts this into a proof of falsehood. This counterexample concerns the unrestricted reading. A separate [HOL negative test](../proofs/primitives/bodies.ml) rejects the constant-zero body under its predecessor hypotheses.
* **Transparent implementations.** Numeric operations can be bodyless. For a transparent one the predecessor supplies the designated natural numbers and constructors, plus Booleans for comparisons. Ordinary typing, freshness and the binary scheme still apply. With the listed dependencies and the checked natural recursor at one, the submitted body may be the reference expression or be proved convertible to it. Alternatively supply the binary typing and typed computations at every pair of numerals. The judgments have arity zero and range over assignments, with ceilings allowed to depend on the test. A finite list of examples cannot replace this universal obligation. In §§S5.3 and 8.3 of the preprint the two routes are grouped by whether they use a reference expression. The [arithmetic audit](source-audit.md#transparent-arithmetic-and-designation) counts literal equality and typed conversion separately. The [local semantic criterion](../proofs/primitives/installation.ml) is exact at a fixed table. The syntactic certificates used for histories are sufficient. There is no completeness theorem for them.
* **Text.** In the [primitive schemes](../proofs/source/schemes.ml) the roles for `Char`, `String`, `Char.ofNat` and `String.ofList` are bodyless. The model supplies their values and validates the literal equations. The bodyless marker at a builtin has different consequences from an ordinary axiom with that marker. Only the latter needs a value from the raw postulate table. The Lean library's actual structures and defining bodies require a translation.
* **Reconstruction.** Read “nonrecursive” in the structure rules as the [member test](../proofs/source/blocks.ml) on the admitted expanded views. All fields of each of that original member's constructors must be ordinary. [Rebuilding](../proofs/source/judgments.ml) requires a unique constructor, no indices, a typed subject, all legal typed projections and the typed constructor application. [Contraction by rebuilding](../proofs/source/recursors.ml) also requires positive height and an all-ordinary selected expanded row. Specialization can create recursion. Projection typing does not imply reconstruction.

These readings clarify where the proof starts. They add no axiom to either the handoff or the HOL theory. A history requiring a different designation policy is outside this theorem until a connection is proved.

## Judgments, admission and choice

The objects of judgment retain written level expressions throughout. The caller's arity, assignment and ceiling are parameters. Two levels that happen to agree need not pass the universal equality test. For the empty environment the manuscripts give a mathematical revaluation argument in §4. It does not apply generally in the presence of numerical grants and projection tests.

The [finite inference rules](../proofs/source/head.ml) and the [history predicate](../proofs/history/written_grants.ml) play different roles. A ground derivation has a finite premise tree. Even a finite history can require a [proof-field check at every assignment](../proofs/history/status_bound.ml) or universally quantified [arithmetic computations](../proofs/primitives/catalog.ml). Applying relative consistency to an individual history requires target proofs of all the relevant premises.

[Uniform soundness](../proofs/uniform/soundness.ml) fixes the records, sizes and raw values before quantifying over callers. Earlier vocabulary is preserved. Polymorphic admission allows the records and threshold to depend on the assignment. [Finite-support replacement](../proofs/uniform/claims.ml) preserves the table. Coherence of arbitrary choices of records on common keys is open. The chosen descriptions of recursive fields determine the peer signatures. Derivations justifying a fixed description are not parameters of the table.

Theorem 7.6 uses [history evidence](../proofs/history/history_copy_data.ml) at the installed originals and [restores the copies and induction](../proofs/history/frozen.ml) there. The [pointwise comparison for arbitrary provisional vectors](../proofs/nested/predicates.ml) is conditional on closure and copy evidence at every vector.

## What the kernel probes establish

Run `lean +leanprover/lean4:v4.36.0 scripts/kernel-comparison.lean`. The [test file](../scripts/kernel-comparison.lean) checks its negative control with `#guard_msgs`. The axiom in that file is a local control. It contributes no postulate to a HOL history.

| Probe | Result in Lean 4.36.0 | Consequence for the specification |
|---|---|---|
| Compare `a = imax u v` and `imax a v` as sort levels | The kernel succeeds on self-comparison and returns false in both cross-comparisons. | At zero both sides vanish. At positive `v` they agree by idempotence of maximum. Our universal level criterion accepts this equation. |
| Submit a family at the alias `Fam := Nat → Type` | The kernel accepts it and creates an indexed recursor. | Our record already supplies the index telescope. Exposing it is work for an importer. |
| Compute a proposition by eliminating a proof of a conjunction | With the theorem the kernel exposes the result and accepts the recursive constructor. With the axiom the head stays stuck and positivity fails. | [Theorem bodies are sealed](../proofs/source/history.ml). Proof irrelevance at a shared type is insufficient to perform that directed step. The same written exposure is unavailable. |
| Rebuild a one-field structure whose field type reduces from `erase H` to `Nat` | The kernel sets the recursive flag and rejects the eta comparison. With the field written as `Nat` it clears the flag and accepts the comparison. | Our field can be ordinary after exposure. The remaining reconstruction premises still apply. |

The [additional tests](../scripts/kernel-comparison-abc.lean) use the same pinned release. See Appendix C.8 of the preprint for the declarations and the direction of each difference.

| Probe | Lean 4.36.0 | Declarative rule |
|---|---|---|
| A. Replace addition with the first projection in a fresh checked environment | The name `Nat.add` permits a closed proof of `∀ P : Prop, P`. Renaming to `Other.add` makes the last submission fail. The normal Prelude is outside this experiment. | As designated addition the body fails the catalogue contract. It remains an ordinary function. |
| B. Reconstruct `b : Box Tree` to expose a field of a later inductive | Lean admits the block and generates a recursive hypothesis. Automatic size generation is disabled for this test. | The selected box row has a child after specialization, blocking the additional directed contraction. |
| C. Eliminate `PUnit.{u}` in a field | Lean accepts the symbolic declaration and its zero instance. The literal-zero resubmission fails. | At zero the positive-height test fails. Symbolic `u` also fails universal zero for K. |

The [Init survey](../scripts/kernel-survey.lean) counts 606 stored inductive constants. It sets aside the nested `Lean.Syntax`. Of the other 605, 601 have direct compact shapes. The other four need input telescopes. The survey finds syntactic representatives and checks occurrences. It does not derive their types or verify the numerical bounds and histories. Section C.10 gives the narrower class of 20 for which the three guard checks are immediate. These results establish no inclusion of whole-file languages.

## What the HOL supplement adds

[check-paper.ml](../scripts/check-paper.ml) is an optional client of the completed generic driver. It adds proofs, without changing the inductive rules, the model, the application axiom or the 690-entry historical obligation register. In particular it does not introduce a new assumption that nested examples are admissible. It builds witnesses for the existing predicates. HOL Light checks every step, including the predecessor, scan, positivity, signatures and typed computation rows. The final theorem for each list contains admission, interpretation and the exclusion of a closed proof of falsity. All three lists start empty, use monomorphic instances and validation ceiling three, and have no raw postulates.

| Example | Final block | Scan hits | Copy keys | Components | Rows |
|---|---|---:|---:|---:|---:|
| List and rose trees | Rose | 2 | 1 | 2 | 3 |
| Functional parameter | T after Wrap and Chain | 4 | 2 | 3 | 6 |
| Example 7.7 | T after Wrap, u, A/E and C/D | 17 | 3 | 6 | 12 |

The two predicate examples distinguish a supplied head from an inherited recursive premise. Lemmas T6–T10 give the observation argument. Lemmas T12–T16 identify a premise for the same earlier witness. Example 7.7 fixes `u` to the one-constructor proposition in the executable instance. It checks sharing in the presence of mutual recursion. The general proof remains parametric. The concrete examples do not establish polymorphic admission or check Lean's implementation of lists.

## Where to check the mathematical consequences

| Claim | In both manuscripts | HOL result and boundary |
|---|---|---|
| Sort codes and decoded classes determine levels | Corollary 2.2 | [LH_SORT_EQ](../proofs/model/decode.ml) and [LH_CLASS_EQ](../proofs/model/sorts.ml) |
| Equality of sorts in a typing derivation | Corollary 4.3 | [LH_SORT_SEPARATION](../proofs/semantics/relative.ml) requires a fitting assignment. The conclusion is numerical equality there. |
| Recoverable data, products and possible overlap | Proposition 3.2 | [LH_MODEL_SEPARATION](../proofs/history/separation.ml). Distinct sorts can have common elements. The product recovery clause requires proper products. |
| Quotient injectivity in the original relation | Proposition 8.1 | [LH_QUOT_RECOVER](../proofs/primitives/recovery.ml) uses a positive level and fixed domain. [LH_CHECKED_QUOTIENT](../proofs/history/separation.ml) requires the registered, checked instance. Neither conclusion reflects equality back to source syntax. |
| Relative consistency | Theorem 9.6 | [LH_HISTORY_CONSISTENCY](../scripts/check-paper.ml) rules out a closed inhabitant of `Π P : Prop, P` under sizes, admission and the postulate tests. The target consistency implication is a metamathematical consequence when these premises can be established in the target. |

Section 10.6 follows two additional installations through to [native HOL results](../scripts/check-native.ml). The first uses motives valued in Sort 1 and a nested peer whose method receives the recursive answer. The three checked source equations yield parity of the iteration of node after pack. The second uses a checked open quotient constructor to exhibit sixteen disjoint nonempty carriers. Each transport is specific to the statement.

The full cumulative command is `bash scripts/replay.sh --with-application --paper`. For just the supplement in an already loaded stock session use
```ocaml
loadt (Filename.concat (Filename.dirname project_root) "scripts/check-paper.ml");;
loadt (Filename.concat (Filename.dirname project_root) "scripts/check-transports.ml");;
#load "unix.cma";;
loadt (Filename.concat (Filename.dirname project_root) "scripts/check-paper-fork.ml");;
```
To inspect one concrete theorem use `List.assoc "Shared mutual" !nh_results`. The other keys are `"Rose"` and `"Wrap Chain"`. The terms are large.

Run `python3 scripts/check-manuscripts.py --pdf` with Poppler available to compare the two inventories, literal HOL quotations, cited names, references and PDF links. This check can expose transcription drift. The identification of a written rule with a predicate remains a mathematical review.
