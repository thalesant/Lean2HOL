# Formalizing the bounded Lean interpretation in HOL Light

**After Stage 16.** The [scope and verification guide](interpretation-scope.md) records the subsequent checks of three complete nested histories and the new relative consistency theorem. These use the same presentation and the same source file.

**Follow-up.** The [source audit](source-audit.md) checks the Stage 5 projection repair and the Stage 13–14 arithmetic installation criteria. Q1 follows from N3. See the [comparison by source rule](final-review.md), the [joint compilation theorem](../proofs/compile/validated_claims.ml) and [Appendix B](Lean-interpretation.pdf#page=100). The staged plan below records how the implementation was developed.

**Proof order.** Read [the revised proof order](remaining-proofs.md), the [information audit](information-audit.md) and [Appendix A.8–A.10](Lean-interpretation.pdf#page=97) together. Stage numbers organize the results. [The concrete interpretation](../proofs/history/concrete_invariant.ml) is checked for every executable admission. [The interpretation](../proofs/history/interpretation.ml) includes separation and the three usual postulate instances. [Stage 14d](../proofs/history/full_history.ml) is checked for the [explicit validation records](source-coverage.md#what-enters-hol). The [direct interface](../proofs/history/independent_nodes.ml) computes the published items and all grants. [Stage 15](../proofs/stage15.md) is checked in stock HOL and in the separate four-axiom application. [Stage 16](../proofs/stage16.md) completes the worked compilation and native transport. See the [inventory](proof-obligations.md).

**Starting point** — 13 checked theorems through `OC_MODEL`.

**Local results** — [Stage 0 replay](../proofs/stage0.md), [stage 1 universe construction](../proofs/stage1.md), [stage 2 operations and codes](../proofs/stage2.md), [stage 3 sorts and dependent functions](../proofs/stage3.md), [stage 4 source syntax](../proofs/stage4.md), [stage 5 source judgments](../proofs/stage5.md), [stage 6 relative soundness](../proofs/stage6.md), [stage 7 dependent recursion](../proofs/stage7.md), [stage 8 fiber bounds and labels](../proofs/stage8.md), [stage 9 direct families](../proofs/stage9.md), [stage 10 positive restoration](../proofs/stage10.md), [stage 11 recursive occurrences](../proofs/stage11.md), [stage 12 predicate restoration](../proofs/stage12.md) and [stage 13 primitives](../proofs/stage13.md) under their local hypotheses. [Stage 14a](../proofs/stage14.md) covers finite presentations, ordinary histories and the direct block construction through legal recursive targets. [The core history theorem](../proofs/history/core_history.ml) covers arbitrary interleaving of ordinary declarations and inductive blocks, including copied predicates and recursor computation. [The designation theorem](../proofs/history/role_history.ml) includes Nat, Bool, List and identity. [The arithmetic theorem](../proofs/history/arithmetic_history.ml) covers both arithmetic built-in modes. [The text history theorem](../proofs/history/text_history.ml) adds the text built-ins. [LH_COMBINED_HISTORY_SOUND](../proofs/history/combined_history.ml) includes all quotient transactions.

**Destination** — one kernel-checked uniform soundness theorem, its specialization to HOL Light with the size axiom, and a worked compilation of a source proof.

This is an implementation plan for the mathematics in [Lean-interpretation](Lean-interpretation.pdf). The [mathematical review](mathematical-review.md) maps the [source rules](../Lean-HOL-Light/details/lean-source-calculus.md) to their proofs. The [project README](../README.md) explains how to resume the checked session. The [review of stages 1–6](stages-1-6-review.md) explains the correction to structure contraction and the changes to later stages. The [review through stage 9](stages-1-9-review.md) checks the dependencies for restoration, occurrence tracking and the history proof. The [review through stage 13](stages-1-13-review.md) records the two corrections to earlier definitions and checks which local assumptions are discharged. For the files actually loaded, consult the [cumulative driver](../proofs/replay.ml).

## The project in one example

Consider a source proof that `0 + n = n` for every natural number. We want HOL Light to check why this proof works, even though source functions can have result types depending on their inputs, and HOL functions have fixed simple types.

1. Encode the source declarations, proposition, proof and rule witnesses as ordinary HOL data. Prove that this history and these two judgments pass the written rules.
2. Interpret a source type as a **code** in a single HOL type. Its **decoding** is the set of legal values. Construct the interpretation of the declarations in order.
3. Prove once that every admitted judgment has the required meaning in that interpretation. Applying this theorem to the proposition and proof establishes that the interpreted proposition holds.
4. Separately prove what the interpreted naturals and addition mean in ordinary HOL arithmetic. This turns the interpreted result into `|- !n:num. 0 + n = n`.

The work is successful when step 3 applies uniformly to all admitted histories. Step 4 makes the example legible in native HOL and exercises the whole development. Proving the arithmetic identity directly would leave the interpretation untested.

### Terms used below

| Term | Meaning |
|---|---|
| History, prefix | An ordered list of declarations and the initial segment available before the next one. |
| Telescope | An ordered list of binders. Each type may use earlier entries. A fitting assignment supplies legal values and respects local definitions. |
| Signature, realization | The declared types, operations and laws, followed by values and functions satisfying them. |
| Level assignment `ρ`, ceiling `N` | Values of universe variables and a bound covering all levels used by a derivation. |
| Family, parameter, index, fiber | A family gives a type at each choice of arguments. Parameters stay fixed in an induction. Indices may vary. The inhabitants at one such choice form a fiber. |
| Motive, method, peer | The answer type sought by induction, the operation supplying the answer at a constructor, and the recursor for one component of a mutual group. |
| Copy, restoration | Checking a nested family temporarily introduces a specialized component. Restoration proves that this component agrees with the actual earlier family at those arguments. |
| Least closed set | The elements forced by the generation rules. Its leastness is what justifies induction. Merely satisfying the equations can allow extra elements. |

## What must finally be proved

Use the following as a specification of the conclusion. The notation suppresses HOL encodings and parentheses. The state `B` is computed from the inputs and `M` is its public part.

```text
For every size sequence k satisfying oc_sizes,
  fix the coding and sort operations from k once.
  For every N, ρ, history Δ and raw source axiom table a,
    let B = Build(k, N, ρ, Δ, a) and M = public(B).
    If Adm(N, ρ, Δ) and every axiom value fits at its own prefix,
      M realizes the extracted signature and preserves earlier entries,
      and for every Γ, s, t, A and γ,
        if Δ | Γ proves s ≡ t : A at (ρ,N) and γ fits Γ in M,
        then eval(M,γ,s) = eval(M,γ,t)
             and eval(M,γ,s) belongs to El(eval(M,γ,A)).
```

This is the substance of Theorem 9.5 together with the source conclusion of Proposition 9.4. The model is fixed before the judgment. Admission must be stated entirely in terms of the source rules and their witnesses. It must never require that the new constructors have a model, that copies agree, or that a proposed interpretation already validates its laws.

### Which histories does the conclusion cover?

Keep the source declaration's own validation separate from the caller's level assignment. The [program theorem](../proofs/history/interface.ml) is the primary interface for independent validations. In the proof above, first extract the checked list of transactions and grant vectors from the source evidence. Use the same list in both `Build` and the axiom test. The implementation may then specialize to the common-schedule presentation by `LH_ARCHIVE_CHECK`. A theorem only for common schedules leaves a coverage question, as the [foreign-level example](../proofs/history/tests.ml) shows. [The construction](source-coverage.md) derives the program from validation nodes. It can need a larger internal bound. Build, the axiom tests and the ground judgment have no dependence on that choice.

## Route through the work

| Stages | Deliverable a reviewer can inspect | Manuscript |
|---|---|---|
| [0–3](#part-i-one-model-for-sets-and-functions) | One universe construction, a decoder and inverse laws for functions | §§2–3 |
| [4–6](#part-ii-what-the-source-says-and-what-it-means) | An encoded source, an evaluator and the first soundness result for actual source terms | §§1, 4, 9.1 |
| [7–9](#part-iii-constructing-inductive-families) | Generic recursion, small fibers, direct families and their eliminators | §§5–6, 8.1 |
| [10–12](#part-iv-recovering-earlier-families) | Restoration of nested data and predicates, including shared occurrences | §7 |
| [13–14](#part-v-public-declarations-and-the-full-history) | Complete public laws, primitive schemes, extraction and the history construction | §§8–9 |
| [15–16](#part-vi-the-final-theorems) | Uniform theorem, application theory and compiled example | §§9.3–10 |

Keep this dependency order. Use the [stage 13 catalogue](../proofs/stage13.md#transparent-arithmetic) for all remaining source judgments. The history proof must supply the [exact source of each copied premise](../proofs/nested/origins.ml) and [the earlier induction](../proofs/stage12.md#what-the-history-proof-must-supply) at each specialization. Preserve the [stage 9 predecessor requirements](../proofs/stage9.md#what-a-later-declaration-must-supply) when adding the primitive operations.

### Representation choices

* Use a polymorphic carrier `A` throughout the generic theory. Define operations with the size sequence as an explicit argument or as consequences of one fixed choice from it. Use `A->bool` for sets and `A list` for variable-length semantic tuples. Keep histories, indices and sets of rules external to the coded universe.
* Use fixed inductive HOL datatypes for levels and syntax, with natural-number binder distances, and lists for keys and variable arities. A fixed datatype per syntactic category is enough for uniform quantification. Provide a validated encoding and decoding to the tagged numerical lists of §9.5 where those lists enter the theorem. Prove round trips and reject malformed inputs. Avoid generating a new HOL type per source declaration.
* Separate the **written occurrence** from the **ground declaration key**. The former selects a motive. The latter selects a meaning. A declaration key includes its own numerical universes and the identity of the member, constructor or peer as applicable. Store symbolic arguments, scope and occurrence maps for the checks that precede grounding.
* Keep source judgments, the extracted signature, and semantics in different modules. Source admission must remain meaningful without the model. Use fixed finite rule forms with explicit evidence. The semantic evaluator is a total function of syntax, tables and assignment. Use guarded defaults outside legal inputs, and prove independence from irrelevant values.
* Choose one convention for indices. In these notes `W₀ = ∅` and `Wᵢ` for `i > 0` is the paper's valid stage. In the handoff `b n = oc_small (k (SUC n))` represents level `n+1`. Introduce a single conversion lemma at the boundary.

## Part I. One model for sets and functions

### 0. Preserve the baseline and fix the proof obligations

**Inputs** — The [checked code](../Lean-HOL-Light/details/hol-light/coherence.ml), [statements](../Lean-HOL-Light/details/hol-light/results.txt) and source rules.

Create a small replay driver under `proofs/`. All proposed proof paths below are relative to that directory. Load the handoff once, then the new modules in dependency order. Reserve a common prefix for project constants and theorems. Record the intended theorem shapes, the source rules they discharge and the expected axiom list. Start with the rule table in the mathematical review. Keep the source calculus, handoff proofs and stock installation unchanged.

**Done when** a clean replay has the same 13 statements, no open hypotheses, three stock axioms and a verified session root. The initial replay already passed. The driver should enforce these conditions as new modules arrive.

### 1. From coherent codes to usable universes

**Inputs** — Stage 0. **Proposed files** — `sets/coding.ml` and `sets/stages.ml`.

1. Start `rules/least.ml` with the intersection of all closed predicates for a monotone operation. Prove leastness, closure, inversion and induction once for use here, in the sort table and in stage 7. Identify `OC_STAGE` with this construction using `OC_INTRO`. Prove stage monotonicity for nested support predicates.
2. Specialize to the size sequence. Prove monotonicity of support, containment `Wᵢ ⊆ k i`, uniqueness of the member set, extensionality on valid codes and transitivity of each stage. Use `OC_PACK` for the actual membership equivalence.
3. For the paper's exact level identity, strengthen the first-support construction using `OC_FIRST`, `OC_SHELL` and the disjoint ranges in `OC_GLUE`. Prove the converse level bound on supported sets. Reapply `OC_WF` and `OC_PACK` to **that same witness**. Choose it once as a function of `k`. Derive `W ∩ k i = Wᵢ` by membership induction.
4. Define `Hᵢ = c(Wᵢ)` at positive levels. Prove `Hᵢ ∈ Wᵢ₊₁`, its exact members, the two conditions for packing and bounded image closure.

**Done when** the same set packed at two eligible levels has exactly the same code and members. An image theorem requires both containment in the selected stage and the cardinal bound. Invalid codes are excluded from extensionality.

### 2. Build the operations used by every later proof

**Inputs** — Stage 1. **Checked files** — [closure](../proofs/sets/closure.ml), [pairs and sums](../proofs/sets/pairs.ml), [graphs](../proofs/sets/graphs.ml), [sequences](../proofs/sets/sequences.ml), [tags](../proofs/model/tags.ml) and the [stage audit](../proofs/checks/stage2.ml).

Prove closure for empty and finite sets, subsets, unions, powersets, bounded replacement, pairs, products and dependent sums. Construct natural codes by singleton iteration, prove injectivity and pack their range at level one. Derive finite sequences, tuple projections and tagged constructors. Prove that each constituent is reached by a nonempty membership chain.

Build graphs restricted to a legal domain. Prove evaluation, extensionality, reconstruction and the size bound for the set of section graphs via the union of fibers and a powerset. Keep graph membership lemmas available without unfolding the coding function.

**Done when** graph formation ignores values off the domain, the empty domain has one graph, and one empty fiber over an inhabited domain can make the set of sections empty. Verify ordered pairs distinguish coordinates even when they coincide.

### 3. Decode types and interpret dependent functions

**Inputs** — Stage 2. **Checked files** — [decoder](../proofs/model/decode.ml), [carriers](../proofs/model/carriers.ml), [sorts](../proofs/model/sorts.ml), [size](../proofs/model/size.ml), [binders](../proofs/model/binders.ml), [sections](../proofs/model/sections.ml), [products](../proofs/model/products.ml), [separation](../proofs/model/separation.ml), [examples](../proofs/model/examples.ml) and [audit](../proofs/checks/stage3.ml).

Construct the sort table by natural recursion. Begin with the two truth codes and a separate proof point. At positive levels form the least class of allowed shapes using the preceding decoder for sort tags. Prove the provisional decoder agrees with the final one on every admitted form. Derive size, sort injectivity, proof-point uniqueness and the exact separation properties of §3.

Define product formation, abstraction and application using their distinct tests on types and values. Prove the section bijection, β, η and congruence on legal inputs. Establish product formation at `imax`. Include the paper's overlapping-carrier example so no later tactic relies on disjointness of all types.

**Done when** products over an empty domain collapse to the true code even at a positive level, a false inhabited-domain fiber prevents a section, and a function returning a proposition code remains distinguishable from a proof.

## Part II. What the source says and what it means

### 4. Represent levels, terms and substitutions

**Inputs** — Stage 0 and the shared [numerical imax](../proofs/rules/imax.ml). **Checked files** — [levels](../proofs/syntax/levels.ml), [terms](../proofs/syntax/terms.ml), [substitution](../proofs/syntax/substitution.ml), [telescopes](../proofs/syntax/telescopes.ml) and the [stage audit](../proofs/checks/stage4.ml). The [proof guide](../proofs/stage4.md) lists the supporting modules and indexing conventions.

Define the two kinds of substitution separately. For levels, prove evaluation commutes with substitution, universal equality is a congruence, and comparisons respect instantiation. For terms, prove scoping, renaming, weakening, lifting through binders, substitution composition and the corresponding telescope laws. Record the order of arguments, binder depths and local definitions explicitly. A projection contains only its family, field number and subject.

**Done when** a substitution through a dependent let and a second projection avoids capture, and `max u v` versus `max v u` can retain two written occurrences while evaluating to the same level. Show agreement on the finitely many parameters used by a claim.

### 5. Encode admission, equality and directed computation

**Inputs** — Stage 4. **Checked files** — [judgments](../proofs/source/judgments.ml), [blocks](../proofs/source/blocks.ml), [head computation](../proofs/source/head.ml), [presentation](../proofs/source/presentation.ml) and the [stage audit](../proofs/checks/stage5.ml). The [proof guide](../proofs/stage5.md) maps the source rules to these and the supporting files.

Encode the least typed judgments of source §§1–5, including contexts, field traversal, explicit transitivity, local and global conversion, and separately the allowed head steps and their contexts. Require typing witnesses for directed paths. Preserve the distinction between a zero-step path, an ordinary suffix and a marked recursive endpoint.

Represent each declaration transaction and its temporary environments. Retain original and expanded constructor checks, the finite discovery list, scope and sharing tests, K.52 for every sibling, N2, N3 with its consequence Q1, U4, the elimination tests on the original templates and the complete public peer signatures and rows. Store the two argument lists of a computation separately. Define the syntactic map to a ground presentation and prove the expression and telescope substitution identities. Defer its complete rule-preservation proof to stage 14.

**Done when** a rule-by-rule comparison accounts for every source premise, including checks under binders. Test zero ceiling, a top classifier, an empty index telescope versus an uninhabited index domain, a missing sibling, a negative occurrence and a row with the wrong method. For a negative example show exactly which witness or guard fails. A rejected witness alone does not establish nonderivability.

**Coverage check.** Compare actual quantifiers against the written guards, including cases that expose a product and finish ordinary. The corrected [U4 rule](../proofs/source/positivity.ml) keeps all typed paths, checks the whole ordinary field, and checks each intervening input only on the recursive branch. The [three regression statements](../proofs/checks/stage5.ml) distinguish those cases. [The Stage 14 comparison](source-coverage.md) covers supported polymorphic typings, independent complete validation nodes and typed comparisons of stored syntax. Its direction suffices for soundness. It does not give an exact recognizer for the submitted row syntax.

### 6. Prove relative soundness and test a first history

**Inputs** — Stages 3–5. **Checked files** — [evaluation](../proofs/semantics/eval.ml), [signatures](../proofs/semantics/signature.ml), [relative soundness](../proofs/semantics/relative.ml) and the [stage audit](../proofs/checks/stage6.ml). The [proof guide](../proofs/stage6.md) covers the supporting modules and worked history.

Define constant and operation tables, evaluation, fitting, legal substitutions and realization of entries and use-specific schemes. Prove free-variable dependence and the evaluation substitution lemma before the rule induction. Under a binder the induction hypothesis must work at every fitting extension. Prove relative soundness, prefix agreement and the extension theorem. Handle axioms, transparent and opaque definitions, and sealed theorems in a first small history.

**Done when** the theorem quantifies over arbitrary realizations and applies to concrete source judgments. Check `λ P:Prop, λ p:P, p` at ceiling one, a let using its local equation, an empty context and a context with no fitting assignment. Verify that adding an opaque declaration introduces no unfolding rule. At this point the realization of a general inductive block is still owed.

## Part III. Constructing inductive families

### 7. Prove one recursion theorem for all declarations

**Inputs** — [Stage 1 leastness](../proofs/rules/least.ml), then stages 3 and 6 for proof-valued answers. **Checked files** — [coordinates](../proofs/rules/coordinates.ml), [generation](../proofs/rules/generation.ml), [answers](../proofs/rules/answers.ml), [examples](../proofs/rules/examples.ml) and [audit](../proofs/checks/stage7.ml).

Reuse the induction that retains membership. Extend the general leastness lemmas with monotonicity in parameters, freezing coordinates and Bekić decomposition. Represent a conclusion as an index paired with a value. A rule has a predicate selecting its premise positions, which can be infinite.

For answers of an independent HOL type, generate the least relation between conclusions and answers. Prove existence by induction on generation and simultaneous choice. Prove functionality by induction on the first answer, leaving the other derivation arbitrary. Use method compatibility at equal indexed conclusions. Choose the answer and derive every applicable row and uniqueness on legal inputs.

**Done when** Theorem 5.2 applies to zero and successor, a rule with infinitely many inputs, repeated premises and two different rules for the same erased proof. Make the compatibility premise visible. Later stages must prove it for source methods.

**Checked result.** [`LH_DEPENDENT_RECURSION`](../proofs/stage7.md) gives a unique section in HOL Light’s dependent product. `LH_ANSWER_ROW` gives each equation for the chosen representative. The infinite rule checks every natural-number case. The erased example also has a negative test in which conflicting methods admit no solution.

### 8. Bound one fiber and construct labels without cycles

**Inputs** — Stages 2, 3, 5, 6 and 7. **Checked files** — [paths](../proofs/families/paths.ml), [compact witnesses](../proofs/families/compact.ml), [shapes](../proofs/families/shapes.ml), [type views](../proofs/families/shade.ml), [readback](../proofs/families/readback.ml), [sequences](../proofs/families/views.ml), [list tests](../proofs/families/examples.ml), [infinite tree](../proofs/families/infinite.ml) and [audit](../proofs/checks/stage8.ml).

First recover the witnesses hidden by `lh_pos_fields`, `lh_expose` and `lh_compact_args`. Carry the compact expressions, the embedding into the full context and the chosen paths together. Interpret only the predecessor premises at this point. Prove a size bound with `LH_SIZE` for each legal domain at positive height, including proof domains.

Turn compact constructor descriptions into shapes, ordinary field tuples, legal child positions and target indices. At fixed parameters, realize the U4 domain bounds using the preceding signature and stage 6. Describe a tree by its finite paths and labels. Prove existence of a witnessing tree, uniqueness of the value for each witness, and smallness of its image. Keep the index space external. The path proof uses `LH_LIST_BOUND` through `LH_SEQUENCES_SMALL`. It splits the bounded image argument into `LH_IMAGE_SMALL` and `LH_SMALL_PACK` to expose both the bound and the final packing equation. The separate profile graph on the coded naturals must satisfy `lh_profile`.

For positive families build the depth-indexed observations of the first field of each constructor. Use original labels, retained small index entries, the nullary marker and the product clauses including prefixes with no completion. Prove successive views small, pack the sequence, and prove the readback lemma through a given depth. No node may contain its own family code.

**Done when** the bound works with infinite branching and unbounded finite path lengths, and the labels separate the list examples in §6 while allowing unused parameters to share a node. Demonstrate that a direct child has one premise and a function from an empty domain has none.

**Checked result.** [Stage 8](../proofs/stage8.md) proves the bound for compact rules with a node operation that respects the child positions and preserves the stage. `LH_SEQUENCE_PACK` and `LH_FIRST_READBACK` justify the profiles before and after assigning endpoint codes. The nested list test assumes legal codes with the prescribed profiles. The concrete construction and the interpretation of the full constructor context follow in stage 9.

### 9. Interpret a direct block and its public operations

**Inputs** — Stages 6–8. **Checked files** — [dependent inputs](../proofs/families/branches.ml), [direct relations](../proofs/families/direct.ml), [field recovery](../proofs/families/fields.ml), [methods](../proofs/families/methods.ml), [traversal](../proofs/families/public.ml), [record laws](../proofs/families/laws.ml), [peers](../proofs/families/peers.ml), [U4 comparisons](../proofs/families/comparison.ml), [written rows](../proofs/families/alignment.ml), [examples](../proofs/families/direct_examples.ml) and [audit](../proofs/checks/stage9.ml).

Build the simultaneous relations for positive data and for predicates separately. For data, pack the fibers and form header codes. For predicates, keep every required premise while erasing proofs to one point. Only after assigning legal headers use the full-context U4 comparisons. Translate legal fields to rules and back, including functions of dependent arguments, and prove constructor introduction and cases.

Use `LH_BLOCK_LAYOUT` to select compact rows once for the declaration, preserving their order. Supply the actual node constructor to `lh_compact_rules`. Verify its two premises in `LH_COMPACT_BOUND` and form the kind with the original family label and `lh_sequence`. The first coordinate records the component and indices, the second the value. Prove that legal field tuples and complete recursive inputs give exactly the enabled rules and active positions. Show that any extra choice of evidence does not affect the answer. Use `LH_INJECTIVE_COMPATIBLE` only when the indexed conclusion determines the whole rule.

Prove method compatibility in the three cases of data, proof-valued answers, and data answers from a proof under the uniform singleton or empty test. Apply `LH_PROOF_COMPATIBLE` for propositional motives and `LH_ANSWER_ROW` for each legal method. Recover a nonproof field only from a whole index. Curry every peer including partial applications. Supply all fields before the recursive hypotheses. Prove projection traversal, permitted skips, restrictions on proofs, and the narrower reconstruction law. Compare stored rows with the generated rows while peers have types only.

Prove `lh_field_contract` and `lh_block_laws` for the implemented operations under every table agreeing on the relevant vocabulary, as required by `lh_stable`. Test a specialized one-field structure whose expanded row has a recursive child. It can still use ordinary constructor computation, but the structure shortcut is unavailable. Record the precise hypotheses on predecessor operations needed by stage 11.

**Done when** a nonnested mutual indexed example, an empty family, a dependent record and the singleton examples work through the source rules. Test the distinction between `Token n` and `Hidden (n+1)`. Export the constructor, cases, label and simultaneous induction properties needed by a later declaration. Generalize the public-operation proofs so they can be reused after restoration.

**Checked result.** [Stage 9](../proofs/stage9.md) supplies the concrete header and node operations and the field and computation theorems. `LH_WRITTEN_ROW` requires the temporary header realization and alignment on legal complete inputs. `LH_PUBLIC_LAWS` is conditional on `lh_public_operations`. For `LH_STABLE_OPERATIONS` the installation and primitive conditions must hold under every agreeing table. These are local obligations for the history proof. The examples test the source rules and generated operations locally. They do not build full admitted histories.

## Part IV. Recovering earlier families

A tree containing a list of trees is the first example to keep in mind. Expansion introduces a private list component so induction can traverse the list. The public field must still be the original list type at the tree parameter. Even an isomorphism alone would leave a gap in the required literal interpretation of the source equations.

### 10. Prove typed replacement and restore positive data

**Inputs** — Stages 4–9. **Checked files** — [inverse](../proofs/nested/replacement.ml), [prefixes](../proofs/nested/prefixes.ml), [transport](../proofs/nested/transport.ml), [coordinates](../proofs/nested/split.ml), [descent](../proofs/nested/descent.ml), [profiles](../proofs/nested/profiles.ml), [data](../proofs/nested/data.ml), [constructors](../proofs/nested/constructors.ml), [examples](../proofs/nested/examples.ml) and [audit](../proofs/checks/stage10.ml).

Prove inverse replacement by induction on finite discovery, including returns to already registered positions and composition of term and level substitutions. Use K.52 to interpret earlier prefixes at legal parameters even when there is no complete index. Use N2 for the copy's indices. Evaluate N3 to get Q1 for the result level. Prove agreement of each successive field domain and result index at fitting prefixes.

For data, use `LH_FREEZE_RIGHT` to fix the original coordinates after proving that the two groups form a least closed pair. Prove equality of the label sequences by simultaneous depth induction before equating carriers. Prove that actual earlier fibers satisfy the copy equations. Every child reached along a complete input tuple lies strictly below its node by membership through the stored graphs. Use this descent to prove uniqueness of the copy solution on valid values. Restore descriptors and curried constructors at the public arguments.

**Done when** Theorem 7.4 gives equality of codes, values and public constructor behavior. Exercise [one list, two induction hypotheses](../Lean-HOL-Light/details/one-list-two-motives.md). The first and third fields use the same motive, the middle one a different motive. The two computations must give **121 and 343**. Also test a nested family with a missing branch.

**Checked result.** [Stage 10](../proofs/stage10.md) supplies an inverse on the recorded hits, equality at parameter prefixes and transport through successive fields and terminal indices. `LH_RESTORE_DATA` and `LH_RESTORE_CONSTRUCTOR` give the local conclusions of Theorem 7.4. The shared-list computation returns 121 and 343. The two-input example has one legal first input and no complete tuple. The [history obligations](../proofs/stage10.md#what-the-history-proof-must-supply) include instantiating the earlier generation, numbering, alignment and descriptor hypotheses at each legal public specialization.

### 11. Track recursive occurrences through computation

**Inputs** — Stages 4–7, the replacement argument in stage 10, and the interfaces for predecessor laws from stages 9 and 13. State the latter as explicit local hypotheses. **Checked files** — [stage guide and file map](../proofs/stage11.md), [directed steps](../proofs/nested/head.ml), [observation comparison](../proofs/nested/exposure.ml), [origin](../proofs/nested/origin.ml) and [audit](../proofs/checks/stage11.ml).

Split the most difficult argument into independently reviewable lemmas.

1. Define finite call, domain, body, endpoint and constructor records. Pair a semantic value with a predicate of such records. The first coordinate remains ordinary evaluation. An erased proof can still carry evidence.
2. With first coordinates fixed, prove monotonicity and finite dependence of each output record. Derive preservation of directed unions. Construct simultaneous recursor tables as the union of finite iterates and prove the fixed point equation.
3. Prove decorated substitution. Check each directed instruction and each allowed enclosing position, including fieldless proof elimination, structure contraction, projections, quotient rows and the numerical convention. Distinguish a generated row from any other body convertible to it. Check the expanded row for recursive fields before using structure contraction.
4. Prove clean inputs cannot create an endpoint mark. Read successive domain codes and indices along complete legal tuples. Establish stability of observations, Lemma T5.
5. Restore both written paths and compare their marks through specialization. Treat a formal parameter supplying the head of an application explicitly. Derive the three alternatives in the origin lemma, T11.

**Done when** the [weak-head examples](../Lean-HOL-Light/details/evidence/weak-head-20261223/README.md) distinguish an exposed constructor proof from an opaque proof with a convertible type. Check both extra recursor instructions and a dependent two-input branch. A proof of preservation under all definitional equality would be too strong.

**Checked result.** [Stage 11](../proofs/stage11.md) builds simultaneous curried tables and checks the actual directed rules under local installation hypotheses. `LH_OBSERVATION_STABILITY` reads the tuple, codes, mark and indices from an exposure. `LH_ORIGIN` gives the three alternatives from two restored paths, the occurrence map and the earlier premise at each marked leaf. Instantiating those paths and tables in every history remains an explicit obligation.

### 12. Restore nested predicates

**Inputs** — Stages 3–4, 7 and 9–11. **Checked files** — [guide and file map](../proofs/stage12.md), [good arguments](../proofs/nested/good.ml), [earlier induction](../proofs/nested/earlier.ml), [restoration](../proofs/nested/predicates.ml), [public codes](../proofs/nested/public_truth.ml), [example](../proofs/nested/shared_predicates.ml) and [audit](../proofs/checks/stage12.ml).

For the conditional comparison, assume public closure and the catalogue and replay hypotheses at each vector of original predicates `X`. Fix one such vector. Let `P(X)` be the public specializations and `L` the least solution of the compact copy rules at `X`. Prove `L ⊆ P(X)` by public closure. For the reverse inclusion, transfer compact rules (T4) and define goodness of supplied arguments (T17) by well-founded recursion on semantic values of proper prefixes with legal completions.

Use outer induction on earlier declarations and inner simultaneous induction on the earlier block including its auxiliaries. At each earlier position retain a conjunction for **every** matching new position. Apply the origin lemma to each child. Derive equality for every `X` before using `LH_BEKIC_EQ` to return to the simultaneous solution. Instantiate `LH_SPLIT_JOINT` and `LH_SPLIT_GENERATED` on the predicate system and show that the chosen projection agrees with its public coordinates. Preserve the resulting induction principle for future blocks.

**Use in installation.** Theorem 7.6 uses only the comparison at the actual originals in the least pair, with all legal parameter tuples. Stage 14 supplies the history hypotheses at this vector in [LH_HISTORY_COPY_DATA](../proofs/history/history_copy_data.ml) and applies [LH_FROZEN_TRUTH](../proofs/history/frozen.ml). No history theorem here provides the premises at every provisional vector.

**Done when** Theorem 7.6 covers shared specializations of already nested mutual predicates. Formalize Example 7.7, including the extra use through `Wrap`. Show the incorrect routing of `Wrap` changes the finite example. Do not assume monotonicity of an arbitrary earlier parameter.

**Checked result.** [Stage 12](../proofs/stage12.md) proves `LH_RESTORE_PREDICATES` under the local public constructor, catalogue, earlier induction and rule comparison hypotheses. It derives monotonicity on the original coordinates after proving equality for each `X`. `LH_PREDICATE_HEADERS` retains simultaneous induction on all labels. The six-position example gives `T B ↔ B`. Routing `Wrap` to `A` instead of `E` changes its coordinate when `u` is false and `t` is true.

## Part V. Public declarations and the full history

### 13. Realize primitives, arithmetic and source axioms

**Inputs** — Stages 2, 3, 5, 6, 9 and 11. **Files** — [Primitive proofs](../proofs/primitives/), [guide](../proofs/stage13.md) and [checked statements](../proofs/checks/stage13.ml).

* Derive identity from introduction and cases. Form quotient classes on the legal carrier while retaining the original relation. Prove lift using respectfulness, induction, both computations, recoverability at positive level and collapse at zero.
* Construct the Nat and Bool correspondences. Use them to prove numeral laws, all closed numerical schemes and every listed open law. Check well-formed UTF-8 and the specified string expansion through Char and List.
* Treat addition, subtraction, multiplication, power, division, remainder, gcd, three bitwise operations, two shifts and two Boolean comparisons. For designated transparent bodies, encode the pinned expressions and prove their evaluation via previous-answer tables, projections, decisions, fuel and measure recursion. Prove agreement on all inputs, then on partial applications. Record helper dependencies and discharge them in predecessor order.
* Construct the witnesses for propositional extensionality, quotient soundness and classical choice. Prove their membership at their declarations. Other source axioms retain their individual membership tests.

Fix a concrete `catalog` for `lh_transaction`, show that it accepts just the permitted bodies and discharge `lh_primitive_laws` under agreement. Carry this catalog into stages 14–16.

**Done when** reversed relations with the same equivalence closure remain distinguishable in positive quotients, divisor zero and zero to the zeroth power behave as specified, and a wrong addition body fails the compatibility claim. The resulting primitive laws must discharge the predecessor hypotheses of stage 11 when assembling the history.

**Checked result.** [Stage 13](../proofs/stage13.md) proves `LH_PRIMITIVE_EXTENSION` for agreeing tables under the listed support and quotient domain hypotheses. `LH_INSTALL_NUMERIC` installs a fresh transparent arithmetic head using the predecessor signature. `LH_INSTALL_BY_NUMERALS` characterizes when the operation and delta can share a key. `lh_catalog` discharges this by the §8.3 bodies, a typed predecessor conversion to them or typed computation on every numeral pair. Matching an external library dump to these terms remains outside this source calculus. The successor patterns now require the written predecessor to have type Nat. The three usual source axioms have curried witnesses, and every other postulate keeps the membership requirement.

### 14. Extract the presentation and construct the whole history

The [mathematical review and proof supplement](stage14-mathematics.md) explains the scope of the induction and the transitions required for nested restoration.

**Inputs** — Stages 5–13. **Checked portion** — [Proof guide and examples](../proofs/stage14.md), [history modules](../proofs/history/) and [audit](../proofs/checks/stage14.ml).

Prove extraction by induction on admission and each rule witness, including temporary scopes. Check finite ground dependencies, the original sharing decisions, occurrence maps, field skips, permitted motive levels, constructor order, and each generated and stored row. Prove preservation of fitting, prefixes and source judgments. When using serialized trees prove successful validation is equivalent to the corresponding judgment with its evidence.

Check the way `lh_extend` schedules each declaration at `r` and at extra formal assignments against the independent validation in the source rules. Test a caller and callee with different level values. Replace total assignment functions in `lh_presentation` by finite data and prove preservation in both directions. Derive the vocabulary from the prefix and ensure that `lh_templates` is confined to its universal test. Prove that the old requests satisfy `lh_supported` before applying `LH_EXTENSION`. Discharge the use request for the enlarged environment separately.

Define a total fold over histories. At an axiom key use the raw supplied value and test it in the preceding prefix. At a block construct the direct rules, restore copies, then publish the original headers, constructors and complete peer groups. Prove by prefix induction that earlier meanings persist, all laws hold, positive families retain their cases and sequence formulas, and predicate families retain simultaneous induction at *all* legal arguments.

**Done when** Theorem 9.2 and Proposition 9.4 follow for arbitrary admitted histories. Discharge the [direct installation requirements](../proofs/stage9.md#what-a-later-declaration-must-supply), the [positive restoration premises](../proofs/stage10.md#what-the-history-proof-must-supply), the [stage 11 record and path requirements](../proofs/stage11.md#what-remains-to-be-instantiated), the [predicate restoration requirements](../proofs/stage12.md#what-the-history-proof-must-supply) and the [stage 13 primitive installation requirements](../proofs/stage13.md#what-the-history-proof-must-supply). Match the chosen ordered rows to the expanded row numbering. Establish header alignment, method signature membership, the partial peer interpretation and the field and recursive argument identities for each legal call before using the public laws. Inspect the premises for circularity. A fresh postulate of a false proposition must fail the prefix test, while dependent axioms `T : Sort 1` and `t : T` test the second value in the first one's decoding.

#### Stage 14 construction order and results

Use [the prefix invariant](../proofs/history/prefix_invariant.ml) with the [separately tested run lemma](information-audit.md#5-reproducible-hol-checks-for-this-review) that returns the actual invariant. Keep semantic facts about each chosen installation before projecting public soundness. [Selection](../proofs/history/selection.ml) and the [public header handler](../proofs/history/publish_roots.ml) fix the base choice. The [two interfaces](../proofs/history/interface.ml) serve as public projections.

**Implementation order within Stage 14**

1. State the exact antecedent and joint conclusion of publication. Resolve the [three source checks](source-review.md#three-tests-before-claiming-coverage) separately.
2. Prove the constructor, skeleton and group results of 14c conditionally on restored headers. Apply the very same implications to positive data and empty-key predicates. Test the two-index installation through its public recursor.
3. Resume 14b on copied predicates. Retrieve earlier installation results, restrict the frozen observation policy, pair the written fields and derive the exact earlier input of each sampled copy. Supply the missing header antecedent.
4. Use the common publication theorem, handle ordinary, designation and builtin updates, and close 14d. At each step record the conjunction of results in the invariant. In particular the initial evidence for Stage 15 is stronger than the public liveness theorem.

* **14a · Checked.** [Finite extraction](../proofs/history/preservation.ml) retains each written rule and its numerical image. [Prefix keys](../proofs/history/persistence.ml) and [support](../proofs/history/transaction.ml) are proved for mixed histories. [Ordinary histories](../proofs/history/source.ml) have a constructed, prefix-preserving realization conditional on sizes and the raw postulate test. The expanded block has [direct fibers](../proofs/history/families.ml) and [legal targets](../proofs/history/legal.ml) at fitting parameters. The [mixed induction](../proofs/history/mixed.ml) still requires the nonordinary updates.
* **14b · Restore nested families and predicates.** Checked at each realized prefix. [The common observers](../proofs/history/prefix_observers.ml) and [strict prefix induction](../proofs/history/observed_history.ml) supply the earlier laws and recover copied predicates at the required arguments.
  * [Positive restoration](../proofs/history/restore_public.ml) now gives public code equality on all legal components assuming only the earlier family laws on the copies, in addition to the installation and predecessor hypotheses. [Section 7 of the proof guide](../proofs/stage14.md#7-restore-a-positive-family-from-its-written-laws) specifies the laws. [Retention](../proofs/stage14.md#9-keep-the-positive-laws-for-the-next-block) derives these laws on every component of the current comparison table. The base case with an empty private key list needs no earlier family laws. [Family transfer](../proofs/history/between_blocks.ml) now exports original laws at agreeing extensions. [History induction](../proofs/stage14.md#positive-families-over-a-history) supplies the earlier laws from shorter prefixes. The resulting positive equality needs readiness of the preceding history and no family-law premise.
  * [Predicate restoration](../proofs/history/restore_predicate.ml) gives the code equation and joint induction assuming the written introductions and `lh_copy_data` at the installed originals. [Section 8](../proofs/stage14.md#8-restore-a-predicate-at-the-installed-originals) explains why the direct least pair suffices. [Predicate transfer](../proofs/history/predicate_transfer.ml) retains the joint system and exports the original laws. [The no-copy case](../proofs/history/predicate_unnested.ml) starts this induction. [The catalogue and ranks](../proofs/stage14.md#predicate-catalogue-and-declaration-order) cover the legal extensions and the [unused tail](../proofs/history/catalogue_tail.ml). The [selected sample](../proofs/stage14.md#following-one-selected-target) gives the exact later request under the observer laws. [Scope reflection](../proofs/stage14.md#moving-a-selected-prefix-out-of-a-field) handles isolated prefixes aligned with a good hit. [Recorded boundaries](../proofs/stage14.md#recovering-a-boundary-in-a-longer-application) account for the supplied case and preserve the suffix of a selected application. [Local cut evidence](../proofs/stage14.md#evidence-for-the-selected-prefix) supplies value and inherited occurrence given support and earlier hit laws. Construct the observer laws, pair actual source scans across whole fields and prove the initial observation, every earlier step on the selected terms and the recorded sample comparison. [LH_MATCHED_ORIGINS](../proofs/history/matched_origins.ml) consumes the resulting disjunction. The [current proofs](../proofs/stage14.md#14-track-selected-prefixes-through-substitution) handle substitutions, β, clean and recursive endpoints under explicit local hypotheses.
  * [Observations by position](../proofs/stage14.md#keeping-observations-by-position) are necessary when two arguments become syntactically equal after substitution. From the ordinary facts about an already installed prefix, build a pure observation table at the current mask. Prove first the response to independent admissible records at each argument position. Derive the typed observer by specialization. The residual proof uses the stronger response directly. See [the exact proof order](stage14-construction.md#2-build-the-observation-equations-independently-of-the-scan) for the distinction between prior installation facts and the current block's obligations.
* **14c · Publish one block.** Checked at each realized prefix. [The block step](../proofs/history/block_handler.ml) installs the constructors, projections and recursor group, including their laws at agreeing tables.
* **14d · Close the mixed induction.** [The full induction](../proofs/history/combined_history.ml) covers all updates from the empty environment, including later uses of earlier declarations. [LH_CONCRETE_PRESERVATION, LH_HISTORY_FACTS and LH_ADMITTED_SOUND](../proofs/history/concrete_invariant.ml) discharge the invariant, retain every split and interpret the scheduled archive. [The two interpretation results](../proofs/history/interpretation.ml) include sort and separation conclusions and discharge exactly the matching standard postulates. [LH_VALIDATED_HISTORY](../proofs/history/independent_nodes.ml) now takes independent checks on each declaration and computes the record list. [LH_FULL_HISTORY](../proofs/history/full_history.ml) retains the whole induction invariant at all sufficiently large internal bounds. `LH_WR_EQUATION` gives the original ground conclusion.

**What Stage 14d uses.** Read the [mathematical proof and scope notes](source-coverage.md) before applying the result. A polymorphic proof field is typed in the actual revalidated predecessor at each assignment, in the full expanded constructor context starting with the shared parameters. Record the complete block at each ground check. Stored signatures are literal. Typed comparison suffices to use the generated computation body while keeping the original as evidence. [LH_WR_ALIGNED_RECOVERY](../proofs/history/constructor_scope.ml) also proves semantic recovery if the proof status uses a compared parameter spelling. There is no theorem here changing the syntax of a derivation's context by alignment alone.

## Part VI. The final theorems

### 15. Prove uniform soundness and isolate the extra axiom

**Inputs** — Stage 14. **Checked files** — [Uniform proofs](../proofs/uniform/soundness.ml) and [application](../proofs/application/size_audit.ml).

[LH_UNIFORM_SOUND](../proofs/uniform/soundness.ml) proves the conditional statement above for the recorded source evidence. It quantifies over the raw choices, history, caller and ceiling, with an explicit prefix test for source postulates. It includes agreement at all prefixes, the full interpretation with separation and quotient results, and the usual postulate instances. Its only outer hypothesis is `oc_sizes k`.

[The complete claim](../proofs/uniform/claims.ml) uses the original written transactions. First lift checked histories and ground judgments with their witnesses fixed. Transfer along agreement on the universe coordinates at each actual scope. Choose finite representatives for each independent validation without changing the grants or the table. Then choose one threshold per caller. [The implementation notes](../proofs/stage15.md) give the quantifier order. The supplementary [context conversion proof](source-coverage.md#transparent-definitions) treats transparent aliases without changing admission.

In a separate clean application process, introduce the fresh nullary type `lean_carrier` and the single axiom `∃k : num → lean_carrier → bool. oc_sizes k`. Apply HOL choice once, specialize the generic theorem and discharge its size antecedent. Never state the axiom at a free type variable.

**Done when** both theorems replay with exact expected conclusions and empty local hypothesis lists. Compare the entire global axiom sets. The generic theory must have the three stock axioms. The application theory must have exactly those three plus the fixed closed size sentence. Check for unintended free variables and hidden semantic assumptions in definitions as well.

**Checked result.** [LH_FIXED_SOUND](../proofs/application/size_audit.ml) discharges the size hypothesis at the chosen witness. [The incremental audit](../proofs/stage15.md#incremental-size-audit) forks the locked generic session and loads only the application in the child. The parent remains a stock theory. The release checker uses separate generic and application logs.

### 16. Compile an actual proof and transport the result

**Inputs** — Stages 13–15. [The code predicate](../proofs/compile/holds.ml), [source proof](../proofs/examples/zero_add.ml), [transport theorem](../proofs/compile/transport.ml) and [fixed application](../proofs/application/zero_add.ml) are checked.

[The Stage 16 report](../proofs/stage16.md) traces Theorem 10.1 and the §10.1 example. The five transactions install Nat with its two recursor instances, designate its roles, install identity with its dependent eliminator, designate identity and reflexivity, and register transparent addition. The source proves the proposition by induction without an addition postulate. The application uses the very same table for compilation and transport.

**Checked result.** The two conclusions are `LH_ZERO_ADD_HOLDS` and `LH_ZERO_ADD_NATIVE`. The last inference applies the transport equivalence to the interpreted proof. `LH_CODE_EMPTY` covers an empty fiber. A verified importer, broad automation of native transport and correspondence with every executable Lean decision are separate projects.

## HOL Light reuse guide

These references are to the pinned stock installation. In an isolated process I loaded the handoff with full `Library/card.ml`, followed in order by `Library/rstc.ml`, `Library/prime.ml` and `Library/words.ml`. The named sample theorems in the probe had empty hypothesis lists. The 13-theorem health check and stock axiom check passed again, with three global axioms. Keep the heavier arithmetic libraries out of the early proof cycle. Recheck names and parsing when combining them with new modules.

| Where to look | Use | What remains specific to this development |
|---|---|---|
| [Handoff](../Lean-HOL-Light/details/hol-light/coherence.ml) | `OC_BOUND`, `OC_SHELL`, `OC_FIRST`, `OC_DISJOINT`, `OC_INTRO`, `OC_WF`, `OC_PACK` | Preserve the stronger property of the first-support witness in stage 1. |
| `Library/card.ml` | `CARD_LE_SUBSET`, `CARD_LE_IMAGE`, `CARD_LET_TRANS`, `CARD_LTE_TRANS`, `CARD_LE_UNIONS`, `CARD_EQ_LIST_GEN` | Bound predicates within the carrier. The list theorem assumes an infinite alphabet. Enlarge a small alphabet with the natural codes or use finite powers for the finite case. |
| `sets.ml` | `EXTENSIONAL`, `RESTRICTION`, `IN_CARTESIAN_PRODUCT`, `RESTRICTION_IN_CARTESIAN_PRODUCT`, `FINITE_SUBSET_UNIONS_DIRECTED_EQ` | Stage 7 uses `RESTRICTION` and `EXTENSIONAL_EQ` for a unique section. Stage 3 supplies the bridge to interpreted functions. Stage 11 uses the directed finite-subset theorem to pass from finite evidence to unions. |
| `Library/card.ml` and `ind_defs.ml` | `TARSKI_SET` gives existence of a fixed point. `new_inductive_definition` supplies introduction, induction and cases for fixed positive rule forms. | Stages 1 and 7 use the intersection proof for explicit leastness, the answer relation and Bekić decomposition. `SKOLEM_THM_GEN` in `class.ml` supplies simultaneous choice. Do not generate a new ML definition for each input block. |
| `ind_types.ml`, `lists.ml`, `nums.ml`, `recursion.ml` | `define_type`, `list_RECURSION`, `LIST_INDUCT_TAC`, `ALL2`, `MAP`, `MEM_EL`, `num_RECURSION`, `new_recursive_definition` | Specify scopes, dependent substitutions, syntax encodings and layout invariants. Guard list indexing by lengths. |
| `wf.ml` and `Library/rstc.ml` | `WF_IND`, `WF_REC`, `WF_MEASURE_GEN`, `WF_TC`, `TC_TRANS`, `RTC_INDUCT` and `RSTC_INDUCT` | Use strict transitive closure for membership descent, reflexive transitive closure for directed paths with a fixed classifier, and equivalence closure restricted to the legal carrier for quotients. |
| `arith.ml` and `Library/prime.ml` | `DIV_ZERO`, `MOD_ZERO`, `DIVISION`, `DIV_UNIQ`, `MOD_UNIQ`, `DIV_DIV`, `GCD_ZERO`, `GCD_UNIQUE` | Establish the Nat bijection, including arbitrary inhabitants, and connect the actual definitions and open equations to these theorems. |
| `Library/words.ml` | `FINITE_BITS_OF_NUM`, `NSUM_BITS_OF_NUM`, `BITS_OF_NUM_NSUM`, `BITS_OF_NUM_DIV` and `BITS_OF_NUM_EQ` | Work with finite sets of positions for unbounded naturals. Prove intersection, union and symmetric difference implement the three required operations. Fixed-width overflow would change the theorem. |

`Model/modelset.ml` illustrates a different hierarchy with a finite stand-in for individuals. Its representation does not directly supply the sequence of large predicates required here. Keep the checked handoff as the foundation.

## Main risks and how to detect them

| Priority | Potential failure | Early check or response |
|---|---|---|
| Highest | The encoded source silently accepts fewer histories, or uses a semantic conclusion as an admission test. | Review the source-to-HOL rule table independently of the model. Test both accepted and rejected witnesses. Inspect the definitions behind the final premises. |
| Highest | Specialization or head computation loses the origin of a premise. | The [stage 6 prototype](../proofs/semantics/observations.ml) distinguishes marked and blocked proofs in the one-field example. Select one later target. Compare the paired written scans before reduction. Follow only the actual earlier path with the selected residuals. Require a premise of the same witness or the supplied alternative. |
| Highest | Restoration of predicates proves closure only, or uses the induction theorem currently under construction. | The [predicate proof](../proofs/nested/predicates.ml) separates the two inclusions for every original vector. In the history fold, obtain each earlier induction from the preceding history, including auxiliary labels. |
| High | Grounding merges distinct peer selections, or sharing duplicates a method. | Preserve written occurrence maps through extraction. Test 121 and 343 as well as equal ground universe values. |
| High | A smallness proof assumes the full family of indices or all outputs fit one stage. | Track one named level per bound. Require both containment and strict size before each pack. Test an unbounded sequence of universe objects. |
| High | The proof of a transparent operation uses its own new law. | Replay the body calculation against only the predecessor signature. Check helper definitions against the pinned Lean expressions. |
| High | Binder rewrites and nested rule witnesses make replay prohibitively slow. | Keep definitions behind short introduction, inversion and congruence lemmas. Use small local rewrite sets, measure clean replay per file and localize expensive proof search. |
| Critical at release | A stale session, a changed theorem statement or a leaked axiom makes a successful replay misleading. | Load in a fresh process, inspect conclusions and hypotheses, and compare the actual axiom sentences. Check both generic and application drivers independently. |

## Verification and maintenance

Keep the verified `lean-hol-u4` stock session available. When extending it, check the added modules against the locked prefix. A changed dependency requires rechecking the affected consumers. The [verification procedure](../proofs/stage16.md#verifying-the-checkpoints) checks the cumulative transcript and every appended block against today's sources. The application axiom stays in its own process.

For each completed stage, record its files and dependencies, the exact exported statements and hypotheses, source rules covered, successful and adverse examples, axiom inventory, replay command and log, and local Git revision. Check the theorem values directly. The supplied health check covers only the original thirteen results. Use the project [replay comparator](../scripts/check-replay.py) for that baseline.

[The two-index admission](../proofs/history/coverage_examples.ml) now has an interpretation in the public environment. The final example additionally exercises recursive computation, two different universe instances, dependent equality elimination and transparent addition.

All planned stages are complete for the [documented source evidence](source-coverage.md). The [inventory](proof-obligations.md) records the 686 checked obligations. Its closure is a check on the declared proof plan. The comparison with the mathematical source rules still depends on their documented interpretation.
