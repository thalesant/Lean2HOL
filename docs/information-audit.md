# Which information must survive interpretation?

The shortest useful answer is to keep **one installation theorem per actual record**, with parameters for the issued keys and semantic arguments. Give consumers projections from that theorem. Do not maintain a second evaluator, make the history carry proofs, or require a user to supply semantic witnesses. The [implementation order](remaining-proofs.md) uses this design.

An information loss is relative to a question. For example, the public node view determines a method ordinal, but the proof that an earlier constructor equals a later compact output needs the entire node. The table below follows both uses. A result can be correct at its stated scope and still be the wrong input for the next proof.

## 1. From a written claim to the installation

| Boundary | Keep, with its owner | Weaker result and what to do |
|---|---|---|
| Stages 0–3, codes and decoding | Code, class height, validity, exact tag payload, profile and descriptor where present. Retain the restricted product and section laws. | Equality of decoded carriers can forget labels, particularly for two empty carriers. Use the header equation. Read the positive label by two tag inversions without sampling a member. |
| Stage 4, ground syntax | Original levels, scope, written terms, binder order, all auxiliary classifier levels and actual numerical assignments. | At assignment zero, a parameter and literal zero coincide. Universal level equality does not follow. Use [finite agreement](../proofs/syntax/dependencies.ml) after identifying the relevant coordinates. |
| Stage 5, validation | The [complete transaction](../proofs/history/schedule.ml), ordered items, grant vectors and the proof that each vector has a backing check. Retain the occurrence lists, renaming and inverse, original and expanded families, positivity witnesses, generated and stored signatures and row comparisons. | Flattening to `lh_record_run` drops transaction boundaries and checks. Use the original program as an index. The archive permits a new backing witness for a numerical key, not a new written transaction. |
| Stage 6, typing and equality | The raw derivation with its context, type, real lookup and exact substitutions. Carry the directed head derivation separately when it exists. | Relative soundness proves an equality of values. It supplies neither a path nor a particular redex. Keep the chosen finite path at its source occurrence. |
| Stages 7–9, generated rules | The system, chosen shape, filling on its actual ports, output and input map, layout, row number, false-flag fields and true-flag hypotheses. | Membership alone forgets the witness. Use induction for arbitrary members, and the *same* witness for claims about a particular input. Off-port values are immaterial by extensionality on ports. |
| Stage 10, transfer | Full code equality on legal coordinates, earlier fixed arguments evaluated in the original root table, written field and index alignment, profile observations at all relevant prefixes. | Agreement at completed indices alone can be vacuous. Keep the comparison of domains up to the first empty one. Never recover an earlier profile from carrier membership. |
| Stages 11–12, marks and predicates | A placement per occurrence, the raw term paired with the residual, actual parameter notes, selected prefix syntax, actual argument values and an exact earlier input pair. Keep the entire earlier mutual system, also its private components. | A map keyed by term or by proof value merges distinct copies. A truth bit has no witness. Store the generated presentation with the old system. Compare with the later **mixed** presentation until restoration proves equality. |
| Stage 13, primitives | Shape derivations, chronology, instantiated grant, role owners, residual domains, actual operations and their encodings at introduction. | A role in `lh_vocab` need not be a grant. `lh_primitives_ready` guards some facts by the presence of Nat. A lone Bool designation still matters to masking. Retain each designation independently. |
| Stage 14, selection | Position p, record a, E(p), W(p), selected ceiling B, base tuple and assignment b, full pack tuple and assignment r, scoped agreement between them. | b and r may differ above the base arity. Use [LH_PEER_BASE](../proofs/history/selection.ml) once. Reuse b's actual compact rows. Keep the pack's own comparisons at r. Grant duplication is harmless if the same selection function is used. |

Witnesses quantified existentially can be used locally with HOL choice or elimination. If two later clauses must use the same choice, place their conjunction **inside** the existential. The schema `(∃x. A x) ∧ (∃x. B x)` cannot in general provide `∃x. A x ∧ B x`. Likewise an existential under a universal over input samples cannot select a single policy for the entire field.

## 2. What the local theorem should return

Use four named groups of conjuncts. These are proof predicates on already defined objects. A value determined by the indices can be referred to by its defining expression. Store its useful equations, not another copy of its definition.

| Index and owner | Retained conjunction | Last use |
|---|---|---|
| **Block at p, base tuple, fitting parameters** | Retain `LH_ROOT_LIVE`, `LH_COMPARISON_LIVE` with one renaming, the chosen rows, compact traces, legality on all shapes, `LH_COMPILED_POSITIVE` or `LH_COMPILED_PREDICATE`, full public equations on legal coordinates, written presentation and local cases. Keep the selected induction for predicates with the whole expansion. | Later copy of an auxiliary, constructor and group proofs, identity and counting. A generated presentation can be reused at any later split by referring back to p. |
| **Constructor at that block, owner and local ordinal** | For all fitting parameter and field vectors retain the exact equation of [§2](remaining-proofs.md#2-compile-the-ordinary-values-once), membership, residual walks, singleton cases and selection on arbitrary subjects. Keep its equality with the selected compact output for each matching view and global row. | The equality gives method typing and repacking. Project `lh_installed_nodes` for observer dispatch. Register only the public owner, even when comparing a private copy. |
| **Pack at p, full tuple, arbitrary fitting P and L** | Chosen system, aligned generated and stored walks, motive family, methods, compatibility, one answer, equations for all legal indices and majors and both stored vectors. Keep generated template support. | `lh_installed_peers` for legal calls, observer rows and every Nat recursor used in arithmetic. Hide the common data only in the public projection. |
| **Ordinary or primitive record at p** | For a transparent body keep the instantiated equation and its read support. For a postulate keep its actual key and predecessor type. For a designation keep the shape and laws of the designated family. For a builtin keep residual domains, value, any transparency law, and the keys that became usable. | Delta, literal, quotient, arithmetic and old uses at new signatures. Retain Iff and Nonempty cases from their own blocks for the standard postulates. |

There are two ways to use a stored result. At a fixed historical split, specialize the original theorem on the actual W(p). At a later call first transport its support to the caller table u, then evaluate the new arguments in u and use the universal semantic equation. Agreement on the older vocabulary is enough for the stored expression. It is generally false for the new arguments. Repeating a caller walk at the new table is mathematically necessary.

## 3. Avoid reconstructing what a producer already knows

| Use this result directly | Avoid this detour |
|---|---|
| [LH_COMPILED_INDICES](../proofs/history/legal.ml) gives output and target legality for every shape. | Starting at `LH_INSTALL_TARGETS` and trying to reconstruct output legality or choose an inhabitant first. |
| [LH_COMPILED_POSITIVE and LH_COMPILED_PREDICATE](../proofs/history/families.ml) give connectedness and all fibers at the compiled functions. The positive theorem also gives distinction. | Repeating the proofs of connectedness and distinction from individual port equalities, or asking for public code equality on illegal indices. |
| [LH_COMPARISON_LIVE](../proofs/history/comparison_table.ml) quantifies over verification parameters via `lh_live`. | Trying to change the assignment or ceiling of `LH_COMPARISON_INPUTS`, a projection with one particular realization. Keep its extra fitting and completion facts too. |
| [LH_REPACK_ALL](../proofs/history/written_cases.ml) at the chosen descriptor via the [loaded function equation](remaining-proofs.md#3-carry-exact-rows-through-the-recursor). | Proving a new induction across all fields to transfer their codes individually. The fallback preserves the descriptor on every illegal input. |
| [LH_INSTALLED_PRESENTATION](../proofs/history/installed_presentation.ml) before restoration and [LH_PREDICATE_TRANSFER](../proofs/history/predicate_transfer.ml) afterwards. | Using generated truth in the first comparison, or recreating the old expanded system by inverting a public proposition. |
| [LH_COMPACT_FIELDS and LH_COMPACT_CONSTRUCT](../proofs/families/fields.ml) with the written vector and proof of shape membership. | Choosing a new generated witness for the same result and expecting it to contain the same fields. |
| [LH_PROOF_COMPATIBLE](../proofs/rules/answers.ml) for a proof-valued motive. For other motives apply `LH_METHOD_COMPATIBLE` after distinction. | Reversing the row equation in `LH_PROOF_METHOD_ROW` to infer compatibility. A computation at one witness does not prove the universal premise. |
| [LH_HISTORY_NOTE_SUPPORT](../proofs/history/note_support.ml), [LH_HISTORY_NOTE_BANK](../proofs/history/public_bank.ml) and supported restriction of the one solution. | Repeating the fixed point construction separately at each earlier signature, or expecting two arbitrary choices of solution to coincide. |
| [LH_READY_PREFIX](../proofs/history/prefix_ready.ml), [LH_FOLD_APPEND](../proofs/history/fold.ml) and a strengthened invariant run. | Rebuilding all earlier prefixes by a second semantic induction or inverting the final public soundness theorem. |

### Necessary recomputation

* Compute observations when the comparison target and role mask are known. Suppose a two-constructor Boolean family and its peer predate designation. Once designated, the two majors have empty notes, even if their methods return different unmasked observations. An ordinary rule depending on constructor records can no longer select either method. Keep the final numerical policy when restricting to the old scope. Reuse the exact node ordinal and ordinary fields. Caching the old decision to use ordinary dispatch is incorrect.
* Re-evaluate the stored support **proof** only by specialization. Re-evaluate the actual operand **values** at every new caller. For repeated calls at one key, do not reselect the installation, profile or answer system.
* After a substitution, the same raw subterm can have two different residuals. Reopen the row at its new positions. Keep the closed template, level substitution and scope proof. Never infer an occurrence from syntactic equality after substitution.
* At a new supplied parameter vector a new system instance may be needed. At a new semantic motive or method vector a new answer family is needed. At another index or major with that same vector, reuse the answer. At another pack above the same base, reuse the base system and recheck only pack-dependent judgments.

## 4. What survives a complete run

The [preservation premise](../proofs/history/prefix_invariant.ml) returns the next invariant and extension data. Its current run theorem returns only `lh_remaining`. [LH_PROGRAM_INTERFACE](../proofs/history/interface.ml) projects liveness, validity of typed equalities and prefix agreement. These are valuable public results. They do not expose the particular invariant. The [stronger run argument](remaining-proofs.md#7-carry-the-proof-through-stages-15-and-16) uses the same step proof and keeps the invariant at every split. It should be available before the concrete handler is finished.

| Later demand | Keep until discharged | What may be hidden afterwards |
|---|---|---|
| Usual postulate witnesses | Full telescope, actual predecessor, recognized instance, supporting cases and raw agreement at all earlier postulate keys. | The series of partial raw functions once the single final raw assignment and its prefix tests have been proved. |
| Uniform soundness | Written source validations, agreement in each scope, dependencies, ceiling and actual program, raw and concrete fold, size premise. | Temporary environments and systems from the public statement. Keep the internal theorem available to clients. |
| Application of the size axiom | Exact generic theorem with carrier type variable and size premise, the fixed closed size sentence, chosen witness and separate audit. | The witness can be packaged once after all specializations use the same carrier. A generic replay cannot certify an application-only theorem. |
| Compilation | The particular proposition and proof, their judgments, fitting assignment, class-zero evidence, interpreted truth, actual identity, counting and addition laws in that very table. | The proof denotation after deriving truth, then the interpretation after transport. The native proof must consume the interpreted result. |

### Review at each new theorem

1. List the first consumer of every premise, including the table, level scope, mark placement and witness. If a choice must be shared, open it once for the whole conjunction.
2. Attempt the application before splitting the proof into smaller lemmas. Vary the unused stack tail, the pack coordinates beyond the base, the model outside the old vocabulary and both components at a repeated owner.
3. Check each old use against an earlier split and each current use against an ordinary producer. Test an empty telescope, a nonempty telescope with no legal completion and a proof-valued field. They have different requirements.
4. When projecting a weaker theorem, retain the stronger local theorem by name. Record whether the weaker result is for computation, for consumers under agreement, or only for public soundness. Review the [ledger](proof-obligations.md) and both replay logs before declaring the corresponding stage complete.

The finite projection tests in [the diagnostic script](../scripts/check-stage14-examples.py) witness failure of particular information reductions. Their tokens do not purport to form admitted histories. The dependency checker tracks declared connections. Neither substitutes for applying the theorems in HOL.

## 5. Reproducible HOL checks for this review

**Historical checkpoint.** A fresh stock process replayed the 50 existing checkpoints and proved the three statements below. Its log in this checkout is `.local/retained-facts.log`. The independent cumulative audit used `.local/hol-replay.wk2peINd.log` and the application used `.local/size-audit.JJQO18WU.log`. The size audit at that point still had the preservation premise. [Concrete preservation](../proofs/history/concrete_invariant.ml) subsequently discharged it. The three results below are now part of the [final review](final-review.md). All handoff checksums passed. The review inventory counted 143 checked anchors and 67 open entries, including the three pending integrations. These are counts of recorded obligations, not a measure of effort remaining.

Use [the normal project startup](../proofs/stage14.md#replay-and-resume). In a fresh stock session load each of the following files once. If the current cumulative driver has already finished in that session, load only the second file.

```ocaml
loadt (Filename.concat (Filename.dirname project_root) "proofs/replay.ml");;
loadt (Filename.concat (Filename.dirname project_root) "scripts/check-retention.ml");;
```

The [review file](../scripts/check-retention.ml) now supplies the original aliases for the [integrated proofs](../proofs/history/retained_facts.ml). The [cumulative audit](../proofs/checks/stage14_two_roots.ml) checks their exact statements.

| Review theorem | What is checked | What the formalization must still supply |
|---|---|---|
| `review_read_label` | Two tag inversions recover the family label and complete profile, given a data code and its inductive carrier condition. There is no premise that the carrier has an inhabitant. | Apply it at the actual result of the constructor walk, prove terminal membership and curry the operation. |
| `review_loaded` | Agreement and the two legal-domain equations imply equality of the loaded function and its descriptor on **all** inputs. | Instantiate at the selected expansion with `LH_PUBLIC_AT` and restoration, then use `LH_REPACK_ALL`. |
| `review_run` | Preservation of a named invariant implies that same invariant on the concatenated prefix at the actual table, under program, raw, size, liveness, indexing and initial invariant premises. | Construct the concrete invariant, establish its one-step preservation, and specialize this result at each split. |

The [inventory](proof-obligations.md) records `readLabel`, `loadedEq` and `keepPrefix` as local implications. `LH_LOCAL_MAKE` uses the first through `LH_TRACK_MAKE`. Their other applications remain separate obligations.
