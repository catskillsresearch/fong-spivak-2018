import Mathlib.Order.UpperLower.Principal
import Mathlib.Order.Hom.Basic
/-

In Mathlib, almost everything in this exercise already exists—with one key convention difference:

* **Opposite preorder ($P^{\mathrm{op}}$):** Mathlib's `OrderDual P`, written `Pᵒᵈ`.
* **Principal upper set ($\uparrow p$):** Mathlib's `Set.Ici p` (and bundled as `UpperSet.Ici p`).
* **Upper sets ($\mathrm{upset}(P)$):** Mathlib's `UpperSet P` is ordered by **reverse inclusion** ($\supseteq$) so that it matches `Filter` and `LowerSet`. Because this is the opposite of the paper's inclusion order ($\subseteq$), we define the paper's `upset P` as `(UpperSet P)ᵒᵈ`.
* **Monotone map:** Mathlib's `OrderHom` (`→o`), with `OrderHom.dual` reversing both domain and codomain.

With `upset P := (UpperSet P)ᵒᵈ`, all three parts become one-liners in Mathlib.
Key Mathlib ingredients used
* `Set.Ici p` and `IsUpperSet.Ici` (`Mathlib.Order.Interval.Set.Basic`): the set $\{p' \mid p \leq p'\}$ and the proof that it is an upper set.
* `Set.Ici_subset_Ici` (`Mathlib.Order.Interval.Set.Basic`): the equivalence `Set.Ici a ⊆ Set.Ici b ↔ b ≤ a`.
* `UpperSet` and `UpperSet.coe_subset_coe` (`Mathlib.Order.UpperLower.CompleteLattice`): the reverse-inclusion order `(s : Set P) ⊆ (t : Set P) ↔ t ≤ s`, dualized to get `upset P`.
* `UpperSet.Ici` (`Mathlib.Order.UpperLower.Principal`) and `OrderHom.dual` (`Mathlib.Order.Hom.Basic`): turning the monotone map `P →o UpperSet P` directly into `Pᵒᵈ →o upset P`.

-/

section Exercise

variable {P : Type*} [Preorder P]

/-- The paper's `↑p := { p' ∈ P | p ≤ p' }`, which is Mathlib's `Set.Ici p`. -/
abbrev upclose (p : P) : Set P := Set.Ici p

/-- The paper's `upset(P)`: the preorder of upper sets of `P` ordered by inclusion `⊆`.
Since Mathlib's `UpperSet P` is ordered by reverse inclusion `⊇`, the paper's notion is
its order dual `(UpperSet P)ᵒᵈ`. -/
abbrev upset (P : Type*) [LE P] := (UpperSet P)ᵒᵈ

/-- Sanity check: `≤` in `upset P` is indeed subset inclusion `⊆`. -/
theorem upset.le_iff_subset {U V : upset P} :
    U ≤ V ↔ ((OrderDual.ofDual U : UpperSet P) : Set P) ⊆
      ((OrderDual.ofDual V : UpperSet P) : Set P) :=
  UpperSet.coe_subset_coe.symm

/-- Part 1: `↑p` is an upper set for any `p ∈ P`.
(In Mathlib versions prior to Oct 2026, `IsUpperSet.Ici` was named `isUpperSet_Ici`.) -/
theorem isUpperSet_upclose (p : P) : IsUpperSet (upclose p) :=
  IsUpperSet.Ici p

/-- Part 2: `p ↦ ↑p` defines a monotone map `Pᵒᵈ →o upset P`.
Because `UpperSet.Ici : P → UpperSet P` is monotone into Mathlib's reverse-ordered
`UpperSet P`, applying `OrderHom.dual` immediately gives `Pᵒᵈ →o (UpperSet P)ᵒᵈ`. -/
def upcloseHom : Pᵒᵈ →o upset P :=
  OrderHom.dual (OrderHom.mk UpperSet.Ici fun _ _ h =>
    UpperSet.coe_subset_coe.mp (Set.Ici_subset_Ici.mpr h))

/-- Part 3: `p ≤ p'` in `P` if and only if `↑p' ⊆ ↑p`. -/
theorem le_iff_upclose_subset (p p' : P) :
    p ≤ p' ↔ upclose p' ⊆ upclose p :=
  Set.Ici_subset_Ici.symm

/-- Part 3 (stated inside `upset P`): `p ≤ p'` iff `upcloseHom p' ≤ upcloseHom p`. -/
theorem le_iff_upcloseHom_le (p p' : P) :
    p ≤ p' ↔ upcloseHom (OrderDual.toDual p') ≤ upcloseHom (OrderDual.toDual p) := by
  rw [upset.le_iff_subset]
  exact Set.Ici_subset_Ici.symm

end Exercise
