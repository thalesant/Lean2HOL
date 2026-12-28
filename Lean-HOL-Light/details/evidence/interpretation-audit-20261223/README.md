# Checking the interpretation argument

[Manuscript](../../../../docs/Lean-interpretation.pdf) · [Source calculus](../../lean-source-calculus.md) · [Reference comparison](../../lean-source-comparison.md)

These checks accompany the proofs in §§7–10. The general argument is a mathematical proof. The examples test particular source declarations and finite instances. The listings document the transparency choices in the arithmetic calculation.

## What each appeal to earlier work requires

| Use | Justification in the manuscript |
|---|---|
| A private family header interpreted before solving its rules | The replacement lemma curries the actual earlier family after checking its fixed parameters. It then follows the specialized dependent telescope one binder at a time. |
| A shared predicate occurrence reached along different computations | Lemma 7.B gives a second interpretation by finite records, separate from the truth interpretation. Lemma 7.C follows an inherited occurrence through the two substitutions. Theorem 7.6 uses the appropriate conjunct of the prior simultaneous induction. |
| A transparent arithmetic name also given primitive laws | The arithmetic lemma calculates the function from the logical definitions with the new arithmetic equations withheld. The closed and variable laws follow for the same value. |
| Small descriptors | The construction after the extraction lemma uses a finite tuple, including only arguments small at the indicated level. |
| A presentation and a proof of its realization | The extraction lemma constructs the presentation. Theorem 9.2 realizes it. Proposition 9.4 and §10 give the source application and the corresponding proof transformation. |
| A source axiom | The end of §9 supplies witnesses for propositional extensionality, quotient soundness and classical choice. Other axioms require a fitting choice in the prefix in which they occur. |

The input is an admission derivation of the bounded calculus. In particular the specialization argument list is checked in the common parameter context, by the argument-list convention of §2 and the specialization of §3. This scope matters. A list of free variables would not prove that an arbitrary typing derivation could be strengthened. The source specification is unchanged. The proof does not claim to decide admission or verify a library exporter.

## Reproduction

Run in this directory with the reference toolchain and Python 3 with assertions enabled.

```sh
lean +leanprover/lean4:v4.36.0 Equations.lean
lean +leanprover/lean4:v4.36.0 Specialize.lean
python check.py
```

* [Equations.lean](Equations.lean) prints the [declarations and auxiliary bodies](Equations.log) at the pinned Lean commit. It includes the generated case splitters, previous-answer tables, measure recursion and type class instances. Types and proof arguments appear in their actual positions. Proof payloads are suppressed. The program inspects the definitions. It never uses a successful arithmetic kernel shortcut as the argument for the same shortcut's correctness.
* [Specialize.lean](Specialize.lean) checks two recursive propositions. The [transcript](Specialize.log) shows the field of a constructed proof exposing the chain occurrence and a hypothesis indexed by the dependent input and its image. All three small theorems report no axioms.
* [check.py](check.py) exercises finite call records, including a call that should be rejected as unclean, proof fields, direct versus projected arguments, and the distinction between a mark and a truth code. It compares the fourteen defining computations on 1,024 pairs against independent arithmetic operations, including every zero-divisor case in the sample. It also rejects an incompatible addition body. [Finite results](finite.log).

The reference listings cover the logical definitions of the designated operations in Lean 4.36.0. An arbitrary function of the same type cannot acquire the arithmetic laws. This distinction is essential to the statement of Proposition 9.4.
