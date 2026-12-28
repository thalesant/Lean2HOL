# Does every written derivation reach the HOL theorem?

**Scope of this answer.** The theorem is for the designated instance in the [scope guide](interpretation-scope.md). In particular an arbitrary implementation cannot receive both primitive equations and unfolding merely by having the right type. See the [preprint](Lean-interpretation-preprint.pdf), §§S5.3 and 8.3.1, for the counterexample and the exact predecessor evidence. Appendix C compares the separate question of kernel behavior.

**The indexed projection now goes through.** The [regression](../scripts/check-source-audit.ml) constructs its two field judgments and the intervening projection by the ordinary introduction rules. It also checks the history with the previously excluded addition wrapper. For other arithmetic bodies the precise issue is agreement between two computations at the same key.

The [source](../Lean-HOL-Light/details/lean-source-calculus.md) at this audit has the same Git object as at `d7eddc3`, namely `e1370abdc2cb9d95dc586aed75b135f9e1e49ef6`. The [release review](final-review.md) records a successful full replay. The incremental replay after the changes is described at the end of that review.

## A field traversal that distinguishes the two tests

Take one universe parameter `u`, a family with one fixed parameter and one index, and one constructor.

```text
F.{u} : Π X : Sort u, X → Sort u
C.{u} : Π (X : Sort u) (x : X), F.{u} X x
```

Supply the generated peer into Prop. In the context `X : Sort u, x : X`, write `z = C.{u} X x`. Choose `ρ(u) = 0` and ceiling 4. Here and below keep the actual universe expression `u`. The constructor has the required type and both application lists check. The successive field judgments are

```text
field₀(z) ⇒ Π y : X, F.{u} X y
field₁(z) ⇒ F.{u} X (proj[F,0] z)
```

The second line records the remaining telescope after its only field. It does not request a second projection. The result uses `y`, so the advance calls for the legal projection `proj[F,0] z : X`. These field judgments are among the judgments of [§1](../Lean-HOL-Light/details/lean-source-calculus.md#ground-judgment-notation).

* The subject type `F.{u} X x` and the field type `X` both have the **same** classifier `Sort u`. At this assignment both classifiers have value zero. Thus the condition on projecting from a proof is satisfied when the same ground test is applied to both. The field is a proof at this assignment. No hidden data witness is extracted.
* The [repaired test](../proofs/source/judgments.ml#L187) takes a derivation of the field type at a classifier of ground value zero. The variable rule supplies exactly that witness. The former test required literal `Sort 0`. [Sort comparison](../proofs/source/judgments.ml#L141) would require `u ≈ 0`, false at `u = 1`.
* This is a distinction within one named context. Replacing every written `u` by zero changes the context, the constructor application and the signature instance in the terms. The encoding keeps those expressions. A translation that erases them would need its own argument preserving origin tests and universal comparisons.

For the semantic proof, [LH_LEGAL_ZERO](../proofs/families/public.ml#L135) evaluates the field classifier in the given assignment. Decoding its sort gives class zero, exactly the premise needed in the residual telescope proof. [LH_BELOW_LEGAL](../proofs/uniform/assignment_rules.ml#L62) uses the scoping of the field typing to transport the numerical equality between assignments agreeing on the universe parameters in scope. The explicit proof irrelevance premise and the universal large elimination test are unchanged.

`audit_fields` supplies the signature, single-constructor block and key records read by the judgments and proves all three conclusions in the least relation. It checks the final telescope with the projected index. The following verification of the entire block, including its unused peer, is mathematical. The regression makes no claim to construct that whole admission history.

### Why the example passes the block checks

At a declaration assignment with `u = j`, take a ceiling at least `j+4`. The only free universe parameter is the displayed one. Form the header over the empty predecessor. In its temporary scope form the shared parameter and the field. The field has level `u ≼ u`. The result has the same fixed variable and its index is the entire field. The constructor tail has classifier `Sort (imax u u)`, convertible to `Sort u` since the levels agree at every assignment, including zero. The conversion itself fits the ceiling.

There are no earlier families or copies. Expansion is the identity. The ordinary field `X` is free of the new family. Both compact and full contexts retain it, so the ordinary domain, parameter and index have their own expressions for representatives. The comparisons are reflexive and the bound is equality. The result index contains no occurrence of the family.

Suppressing the common universe argument, the generated peer has binders and result

```text
X : Sort u
M : Π i : X, F X i → Prop
m : Π y : X, M y (C X y)
i : X
t : F X i
result    M i t
```

Both uses of the family are saturated. The method's argument to the motive has type `F X y` by constructor application. The sole row has body `m y` of type `M y (C X y)` and no recursive answers. Take the generated signature and row literally. All products are formed using the displayed variables and the earlier signatures, with sort levels bounded by `max(j+1,1)` for these formations. Small elimination always suffices. The same verification works for every `j`. No conversion of `Sort u` to `Prop` enters these declaration checks.

## Q1 is already implied

The [source explanation](../Lean-HOL-Light/details/lean-source-calculus.md#guard-q1) and [HOL theorem](../proofs/source/blocks.ml#L85) agree. Let `s` be the earlier family's result level after substituting the recorded universe arguments. N3 compares `s` with the block height `h` at every assignment. Taking the current assignment gives Q1. N2 forms the specialized index telescope in the predecessor. It has no role in this implication.

* [LH_COPY_GUARDS](../proofs/source/blocks.ml#L91) stores both facts. The audit proves equivalence of the full check with the version omitting only Q1. It also checks a level example with empty indices where N2 and Q1 hold and N3 fails. Thus testing only ground equality would lose information.
* [LH_BELOW_COPY_GUARDS](../proofs/uniform/assignment_blocks.ml#L69) already eliminates Q1 in this way. [LH_EXPANSION_GUARDS](../proofs/nested/prefixes.ml#L182) supplies the numerical equality to the prefix proof. [LH_SUPPLY_LAYOUT](../proofs/history/supply_layout.ml) obtains it for an original family from the header comparison and for a copy from expansion. The [coordinate proof](../proofs/history/owner_coordinates.ml) uses it when returning to the earlier declaration. Neither the motive level nor the level of an unrelated ordinary field is identified by Q1.
* The revised [manuscript](Lean-interpretation.pdf#page=40) introduces N3 at admission, derives Q1 once and uses the numerical fact where needed. Keeping a redundant conclusion in a record excludes no additional history.

## Transparent arithmetic and designation

[Source §§3 and 5](../Lean-HOL-Light/details/lean-source-calculus.md#5-quotients-literals-and-arithmetic) allow both unfolding and numerical computation for a designated transparent operation. The designation is part of the input. It cannot be inferred by checking the name or type. A declaration with the right type can still be incompatible with its assigned equations. At the pair `(1,0)`, a constant-zero definition gives zero and the addition rule gives one. The injective natural coordinates separate them. [LH_BAD_ADD_TYPED and LH_REJECT_ADD](../proofs/primitives/bodies.ml) prove the obstruction and exclude this assignment in every realized predecessor supplying the indicated arithmetic and recursor laws. An arbitrary list containing contradictory equations need not have such a realization.

### The exact mathematical test

Let `E` enumerate the interpreted naturals. Take any two inhabitants of `Nat → Nat → R`, with `R` either Nat or Bool. They are equal exactly when their double applications agree on all `E i, E j`. Necessity follows by applying equal functions. For sufficiency, choose any first argument. Surjectivity supplies its coordinate. For every second argument use surjectivity again and apply the given equality. Function extensionality identifies the partial applications, then identifies the functions. [LH_NUMERAL_EXT](../proofs/primitives/bodies.ml) proves the equivalence using the existing product and coordinate theorems. Both functions must be typed. The evaluation of an untyped term outside a function space need not be determined by its applications.

[LH_INSTALL_BY_NUMERALS](../proofs/primitives/installation.ml) lifts this equivalence to installation of **any typed body** with the given support and freshness. No catalogue premise occurs. If the updated signature holds, the published delta equates the chosen operation to the body. Agreement moves evaluation of the body back to the old table. Conversely, when the pairwise test holds the whole operation equals the evaluated body. Ordinary body installation supplies the extended signature, including its delta.

### How the history obtains the evidence

[The catalogue](../proofs/primitives/catalog.ml#L41) checks the usual roles. For transparent arithmetic there are now three options.

1. Use the reference body at a checked Nat recursor and its actual earlier dependencies, as before.
2. In that same predecessor prove a typed conversion of the submitted body to the reference expression. The syntax of the submitted body is retained.
3. Independently of the reference expression, prove the binary typing and a family of typed conversions on all numeral pairs to the specified results in the predecessor. This option requires neither the selected reference recursor nor the auxiliary operations in its implementation. Ceilings for this evidence can depend on the pair. This is a mathematical family of judgments, with no claim of a decision procedure. The ordinary declaration still has its own bounded typing check.

These are sufficient checks at arity zero. One assignment gives the required judgments at all assignments by [LH_BELOW_DERIVES](../proofs/uniform/assignment_rules.ml). [LH_CATALOG_COMPATIBLE](../proofs/primitives/bodies.ml) applies soundness only to old equations. In the third case it uses the exact mathematical test. In all cases it proves equality as functions, hence also on partial applications and every pair. [Installation](../proofs/history/arithmetic_update.ml) uses [LH_PRESERVE_EQUATION](../proofs/history/preservation.ml) to read the predecessor proofs in the updated table, which agrees on the old vocabulary. The new head plays no part in justifying itself. Open equations on variables follow by interpretation of the specified functions. This reasoning adds no open conversion rule to the source.

The earlier regression exhibited a typed beta step `(λ f : D, f) B → B`, where `B` is the addition body and `D = Nat → Nat → Nat`. The repaired regression `audit_variant` uses that exact proof in option 2. It checks the complete written history from the empty environment, with the application itself stored under `lh_delta 7 0`. It also discharges the postulate tests and applies the full history theorem. Merely replacing the application with `B` would have lost a head step.

**Boundary.** Semantic agreement is necessary and sufficient for compatibility at the interpreted function type. No completeness of syntactic conversion for semantic equality is assumed. The text of §5 neither fixes literal bodies nor specifies how an external designation establishes agreement. If it is read as permitting arbitrary conflicting designations, that stronger reading has no sound interpretation with the stated natural numbers. The HOL result does not assert that every extensionally correct implementation has one of the syntactic certificates. The separate text schemes still present the two text types and their conversions as bodyless primitives.

## Rechecking the examples

In a stock HOL Light session with the current generic driver loaded, evaluate

```ocaml
loadt (Filename.concat (Filename.dirname project_root) "scripts/check-source-audit.ml");;
```

The script adds no definitions or axioms. It checks closed results and the stock theory, then prints `PASS source audit | Q1, indexed projection, designated beta variant`.
