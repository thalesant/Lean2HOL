# Testing the fixed arguments of a nested family

December 24, 2026 · [Source rule](../../lean-source-calculus.md#guard-k52) ·
[Comparison](../../lean-source-comparison.md#which-assumptions-are-available-when-a-prefix-is-checked) ·
[Transcript](checks.log)

The experiments use Lean 4.36.0 at commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Run each file from the
repository root. Each command must first print a successful control,
then report **two** kernel errors and exit with status 1.

```sh
lean +leanprover/lean4:v4.36.0 docs/evidence/fixed-prefix-20261224/Prefix.lean
lean +leanprover/lean4:v4.36.0 docs/evidence/fixed-prefix-20261224/Occurrences.lean
```

### Scope and typing

[Prefix.lean](Prefix.lean) constructs three declarations directly with
`Lean.addDecl`. In each case `n : Nat` is the block parameter and
`k : Nat` is the preceding constructor field. The varying index stays
`k` throughout. Only the argument `a` of `Slot Nat a (T n) k` changes,
apart from renaming the block.

| Argument | Diagnostic or result |
|---|---|
| `n` | The printed recursor has a second motive indexed by a natural number over `Slot Nat n (Good n)`. |
| `false` | Application type mismatch at `Slot Nat false`. The first argument fixed the second domain to `Nat`. |
| `k` | The nested parameter refers to a local variable. |

The second case passes the [syntactic scope test](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1011-L1043).
After private replacement even the earlier constructor's result no
longer contains `false`. The [prefix check](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1303-L1312)
precedes the [restored constructor checks](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1313-L1338).
The source order identifies the check. An error message alone cannot
establish the environment in which it arose.

### Written occurrences and specialized indices

[Occurrences.lean](Occurrences.lean) submits two unreduced fields.
In the first, the argument of the ignored application is `Uniform A`.
In the second it is `Changed Nat` in a family parameterized by `A`.
Both fields reduce to `Nat`. Lean accepts the first and rejects the
second at its [written uniformity check](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L112-L152).

Finally `AtValue A` has an index of type `A`. Automatic promotion of
indices is disabled so that the index remains an index. Specializing
to `NeedsHeader` would require that name while forming the copy's
header in the predecessor environment. The kernel reports an unknown
constant there, as expected for [N2](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L591-L633).

### Scope of the evidence

The [17 earlier reference cases](../lean-source-calculus-20261218/manifest.json)
were rerun with the same toolchain after checking their input hashes.
All six acceptances and eleven matching rejections were reproduced.
The con-leche references are source inspections at commit
`4d3983423b57b7aa127118e1677517e5b40b959e`. No con-leche run or HOL
proof is inferred from these tests. In particular, the comparison of
the two global environments remains a separate mathematical question.
