# Replaying the interpretation

For a new end-to-end audit run the following from the repository root in Ubuntu WSL. The application runs in a separate process forked only after the fresh generic proof. The checker validates both logs. For a generic-only run omit `--with-application`.

```sh
bash scripts/replay.sh --with-application
```

The default switch is `hol-universe-fork-5.5.2`. Set `LH_SWITCH` to use another compatible switch. See the [setup notes](../README.md) for the pinned build. The command starts a fresh process and reports the unique transcript path in `.local/`. Never infer success from an OCaml prompt alone.

At a live checkpoint use the [Stage 15 incremental size audit](stage15.md#incremental-size-audit). For a clean application replay, run `bash scripts/replay-size.sh` in a separate process. Its [application file](application/size_audit.ml) is the only project proof file that introduces the size axiom. It checks that the stock inventory is intact first, adds the one closed existential on `lean_carrier`, chooses its witness, and checks the universe theorem, uniform specialization and compiled proof at that witness. The four-axiom process exits. The generic session remains reusable.

For a transcript-only audit see the [final review](../docs/final-review.md). The application [concludes](application/zero_add.ml) with the native statement via `EQ_MP` on the already checked interpreted proof.

For interactive work, use a fresh session started with the handoff launcher. At the first healthy prompt load the driver once.

```ocaml
loadt (Filename.concat (Filename.dirname project_root) "proofs/replay.ml");;
```

The launcher has already loaded `Library/card.ml` and the [handoff proof](../Lean-HOL-Light/details/hol-light/coherence.ml). The driver loads project files in order. A failed load can leave definitions behind. Use a clean process for the next acceptance run.

The [stage 0 record](stage0.md) documents the initial controls. [Stage 1](stage1.md) covers the universe construction. [Stage 2](stage2.md) describes closure, sections and tagged codes using `Library/rstc.ml` for nonempty membership chains. [Stage 3](stage3.md) covers the sort table, dependent functions and separation. [Stage 4](stage4.md) introduces the source syntax, with `Library/iter.ml` for repeated lifting. [Stage 5](stage5.md) gives the source rule comparison. Its arithmetic schemes use `Library/binary.ml`. [Stage 6](stage6.md) covers relative soundness, extension and a first realized history. [Stage 7](stage7.md) proves dependent recursion and links to the [review of stages 1–6](../docs/stages-1-6-review.md). [Stage 8](stage8.md) covers tree bounds, compact witnesses, label sequences and readback. [Stage 9](stage9.md) covers direct families, methods and public laws. [Stage 10](stage10.md) covers replacement and restoration of positive data. [Stage 11](stage11.md) covers directed computation, observations and the local origin theorem. [Stage 12](stage12.md) covers restoration of nested predicates, Example 7.7 and retained induction. [Stage 13](stage13.md) covers the primitive laws, normalized arithmetic bodies and three source axiom witnesses. [Stage 14a](stage14.md) extracts presentations and constructs ordinary histories, direct fibers and legal recursive targets. The [first part of stage 14b](stage14.md#5-install-temporary-headers-and-check-the-fields) realizes the temporary headers and checks expanded field lists. The [public comparison](stage14.md#6-compare-with-the-public-specializations) identifies the specialized calls and proves the direct equation for original components. [The full history proof](history/full_history.ml) uses the resulting mixed induction for every split. [Stage 15](stage15.md) proves uniform soundness and its size specialization. [Stage 16](stage16.md) proves the compilation results.

## Stage 0 contract

* Compare all 13 handoff statements with [results.txt](../Lean-HOL-Light/details/hol-light/results.txt), ignoring whitespace. The handoff health check also compares current conclusions with the original theorem values in that process and rejects open hypotheses.
* Require the expected repository path, HOL Light 3.2.0+ and the three stock axioms `ETA_AX`, `SELECT_AX` and `INFINITY_AX`. Keep `oc_sizes k` as an antecedent of the generic results. The [application driver](../scripts/replay-size.sh) checks all four axioms separately.
* Use `lh_` for project constants and ML helpers, `LH_` for theorem bindings. Reserve `OC_` and `oc_` for the unchanged handoff. Check important new statements with `lh_check` against explicitly typed terms. Require a final success marker after all loads and audits.
* Extend [the rule table](../docs/mathematical-review.md#what-was-checked) and [the stage plan](../docs/formalization-plan.md) with links to checked results as they become available. Track open proof obligations separately from assumptions in a theorem.

## Proof obligations

| Layer | Required result | Depends on |
|---|---|---|
| Handoff | `oc_sizes k ⇒ ∃c. bound ∧ injectivity ∧ well-foundedness ∧ packing` | Stock cardinals |
| [Universe construction](stage1.md) | One coding chosen from `k`, exact levels on support, valid extensionality, universe and bounded image laws | Handoff, §2.1 |
| [Operations and codes](stage2.md) | Closure, sections and their size, sequence codes, tag injectivity and membership chains | Stage 1, §§2.1.4–2.2 |
| [Model](stage3.md) | Sort formation, decoding, inverse laws for sections and separation | Stages 1–2, §§2.2–3 |
| [Source syntax](stage4.md) | Scope, universe and term substitutions, telescope laws and finite parameter dependence | Stock HOL Light and the shared numerical `imax` |
| [Source judgments](stage5.md) | Admission, typed equality, head paths, expansion, public recursors and grounding | Stages 1 and 4, source §§1–5 |
| [Relative soundness](stage6.md) | Every derivation validates equality and membership in every realizing signature at every fitting assignment | Syntax and model, §4 |
| [Dependent recursion](stage7.md) | Unique section on generated conclusions for compatible methods, freezing and Bekić decomposition | Stage 1, §§5 and 7, stages 3 and 6 for proof answers |
| [Fiber bounds and labels](stage8.md) | Compact rules, small fibers, observation sequences and readback through a given depth | Stages 2–3 and 5–7, §6 |
| [Direct blocks](stage9.md) | Headers, field correspondence, simultaneous induction and computation at installed operations | Stages 3–8, §§5–6 and 8.1 |
| [Positive restoration](stage10.md) | Typed prefix replacement, agreement of fields and indices, profiles, data fibers, codes and constructors | Stages 4–9, §7 through Theorem 7.4 |
| [Recursive occurrences](stage11.md) | Fixed tables, decorated substitution, directed paths and the origin of a marked child at the same tuple | Stages 4–7 and 9–10, local predecessor laws, Lemmas T5 and T11 |
| [Predicate restoration](stage12.md) | Well-founded goodness of arguments, both inclusions, public predicate codes and retained simultaneous induction | Stages 3–4, 7 and 9–11, §7 through Example 7.7 |
| [Primitive operations](stage13.md) | Identity, quotient, literals, arithmetic, predecessor compatibility and source axiom witnesses | Stages 2–3, 5–6, 9 and 11, §§8.2–8.4 and 9.4 |
| [History construction](stage14.md) | Full mixed installation, invariant and prefix agreement, with independent source checks and postulate tests | Relative soundness, §§5–9 and Appendix A |
| [Uniform soundness](stage15.md) | Fix the model from `k` before quantifying over ceilings, histories, assignments and judgments | Extraction and the history fold, §9.5 |
| [Compilation](stage16.md) | Interpreted truth, joint finite claims and a native theorem by transport | Uniform soundness, §10 and Appendix B |
