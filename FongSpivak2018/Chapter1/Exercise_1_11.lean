module

import Mathlib.Order.Setoid.Partition

/-!
# Exercise 1.11

Fong and Spivak, *Seven Sketches in Compositionality* (2018),
Chapter 1, exercise `exc.proof_re_parts`.

A partition of a type `A` is a family of nonempty parts, indexed by a type of
labels, which are pairwise disjoint and cover `A`. That is Mathlib's
`IndexedPartition`.

Suppose `part` and `part'` are partitions of `A`, and every part of `part`
equals some part of `part'`. Then that matching of labels is unique, and every
part of `part'` arises this way.
-/

namespace FongSpivak2018.Chapter1.Exercise_1_11

open Set

variable {A P P' : Type*} {part : P → Set A} {part' : P' → Set A}

/-- If two parts of a partition are equal, their labels agree.
This is the exercise's "at most one": equal parts cannot carry two labels. -/
theorem atMostOne (hpart' : IndexedPartition part') {p : P} {p₁' p₂' : P'}
    (h₁ : part p = part' p₁') (h₂ : part p = part' p₂') : p₁' = p₂' := by
  -- The two parts of `part'` are equal, so their intersection is the part itself.
  have hinter : part' p₁' ∩ part' p₂' = part' p₁' := by
    rw [← h₁, h₂, inter_self]
  -- That part is nonempty.
  have hne : (part' p₁').Nonempty := ⟨hpart'.some p₁', hpart'.some_mem _⟩
  -- Distinct parts of a partition are disjoint.
  by_contra hdiff
  have hempty : part' p₁' ∩ part' p₂' = ∅ := (hpart'.disjoint hdiff).eq_bot
  rw [hinter] at hempty
  exact hne.ne_empty hempty

/-- Every part of the second partition equals some part of the first. -/
theorem exists_part (hpart : IndexedPartition part) (hpart' : IndexedPartition part')
    (hcover : ∀ p : P, ∃ p' : P', part p = part' p') (p' : P') :
    ∃ p : P, part p = part' p' := by
  -- `part' p'` is nonempty; pick a point of it.
  let a : A := hpart'.some p'
  have ha : a ∈ part' p' := hpart'.some_mem _
  -- That point lies in a unique part of the first partition.
  let p : P := hpart.index a
  have hap : a ∈ part p := hpart.mem_index _
  -- By hypothesis that part equals some part of the second partition.
  obtain ⟨p'', hp⟩ := hcover p
  have ha'' : a ∈ part' p'' := hp ▸ hap
  -- A point in two parts forces the labels to agree.
  have hp' : p' = p'' := hpart'.eq_of_mem ha ha''
  exact ⟨p, hp'.symm ▸ hp⟩

end FongSpivak2018.Chapter1.Exercise_1_11
