# One list, two induction hypotheses

How can the same list give different answers during a single induction?
In this example Lean generates two list recursors that accept the very
same inputs. The caller can give them different rules.

## Three fields of the same type

The abbreviation below returns the Boolean it receives. The first and
third fields of `pair` use `true`. The middle field spells it
`aliasIndex true`.

```lean
abbrev aliasIndex (b : Bool) := b
set_option genSizeOf false in
inductive Shared (α : Type) : Bool → Type where
  | leaf : α → Shared α true
  | pair : List (Shared α true) → List (Shared α (aliasIndex true)) →
      List (Shared α true) → Shared α false

example (α : Type) : List (Shared α true) = List (Shared α (aliasIndex true)) := rfl
```

The proof by `rfl` checks that the two list types are definitionally
equal. In particular, any one list can be passed in all three positions.

A motive specifies the type of the answer that induction should produce
at each input. The generated recursor takes a motive P for the indexed
trees, **two** motives Q and R for lists, and separate nil and cons
methods for each list motive. Its `pair` method receives three induction
hypotheses.

| Field | Index as written | Motive used |
|---|---|---|
| First | `true` | Q |
| Middle | `aliasIndex true` | R |
| Last | `true` | Q |

The repeated spelling reuses Q in this example. The middle spelling gets
R. See the [reference output](evidence/lean-source-calculus-20261218/checks.log)
for `Shared.rec`.

## Make the choice visible

Choose `Nat` for every answer type. Give Q and R different methods.

| Input | Q returns | R returns |
|---|---:|---:|
| Empty list | 1 | 2 |
| Nonempty list | 3 | 4 |

Let the `pair` method put its three answers in the hundreds, tens and
units positions. The following is the rest of the runnable example.

```lean
noncomputable def read {α : Type} : {i : Bool} → Shared α i → Nat :=
  @Shared.rec α (fun _ _ => Nat) (fun _ => Nat) (fun _ => Nat)
    (fun _ => 0) (fun _ _ _ a b c => 100*a + 10*b + c)
    1 (fun _ _ _ _ => 3) 2 (fun _ _ _ _ => 4)

theorem separate {α : Type} : read (Shared.pair (α := α) [] [] []) = 121 := rfl
theorem separate_cons {α : Type} (h : Shared α true) (t : List (Shared α true)) :
    read (Shared.pair (h :: t) (h :: t) (h :: t)) = 343 := rfl
```

Three copies of the empty list give **121**. Three copies of any one
nonempty list give **343**, even when the head and tail are variables.
Both equations compute by `rfl`. The two list functions have the same
input and output types and different definitions. This is consistent
with definitional equality.

## Consequence for the interpretation

A translator that merges the two list motives by conversion and always
uses Q would compute 111 and 333. Giving a new motive to every occurrence
would also change the interface. Retain the original assignment of each
recursive field to its motive, including the sharing between fields one
and three. Then use typed conversion to check the selected application.

[Complete first example](evidence/motives/Shared.lean) · [Design implications](review.md)

## When only the order of universes changes

[Another example](evidence/motives/Compute.lean)
has three fields with precisely the same element type. All that
changes is the spelling of the universe argument on List.

The declaration below is an excerpt from the linked, separately
checked file. The two executable snippets above still form the
original test.

    universe u v
    inductive Switch : Type (max u v) where
     | mk : List.{max u v} Switch → List.{max v u} Switch →
            List.{max u v} Switch → Switch

Whichever numbers we assign to u and v, their maximum is unchanged
when we switch them. The two list types are definitionally equal.
Lean still generates
motives 2, 3, 2 in order. The same decimal observer computes 121 and
343 by reflexivity. The first and third fields share a motive.
A decision based solely on the instantiated type would lose the
middle field's selection at **every** assignment.
