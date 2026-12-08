module

import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Exercise 1.1

Fong and Spivak, *Seven Sketches in Compositionality* (2018),
Chapter 1, exercise `exc.function_pres`.

A function `f : ℝ → ℝ` is

* order-preserving if `x ≤ y` implies `f x ≤ f y` (`Monotone`);
* metric-preserving if `|x - y| = |f x - f y|` (`Isometry`, since `dist x y = |x - y|` on `ℝ`);
* addition-preserving if `f (x + y) = f x + f y` (`AddHom`).

For each property, the book’s solution gives one function that has it and one
that does not. The footnote’s question — whether `x ↦ x ^ 2` is
order-preserving — is answered separately: it is not.
-/

namespace FongSpivak2018.Chapter1.Exercise_1_1

/-- Order-preserving: if `x ≤ y` implies `f x ≤ f y`,
    then `f` is Mathlib's `Monotone`. -/
def OrderPreserving (f : ℝ → ℝ) : Prop :=
  Monotone f

/-- Metric-preserving: if `|x - y| = |f x - f y|`,
    then `f` is Mathlib's `Isometry`.
    On `ℝ`, `dist x y = |x - y|`. -/
def MetricPreserving (f : ℝ → ℝ) : Prop :=
  Isometry f

/-- Addition-preserving: if `f (x + y) = f x + f y`
    then `f` is the underlying function of an `AddHom`. -/
def AdditionPreserving (f : ℝ → ℝ) : Prop :=
  ∃ φ : ℝ →ₙ+ ℝ, ⇑φ = f

/-! ### Order-preserving -/

/-- `x ↦ x + 5` is order-preserving. -/
theorem orderPreserving_addFive : OrderPreserving (fun x => x + 5) := by
  intro x y hxy
  exact add_le_add_left hxy 5

/-- `x ↦ -x` is not order-preserving: `1 ≤ 2`, but `-1 ≰ -2`. -/
theorem not_orderPreserving_neg : ¬ OrderPreserving (fun x => -x) := by
  intro h
  have h12 : (1 : ℝ) ≤ 2 := one_le_two
  have hle : (-1 : ℝ) ≤ -2 := h h12
  exact not_le_of_gt one_lt_two ((neg_le_neg_iff).mp hle)

/-- The footnote’s example `x ↦ x ^ 2` is not order-preserving: `-2 ≤ -1`, but `4 ≰ 1`. -/
theorem not_orderPreserving_sq : ¬ OrderPreserving (fun x => x ^ 2) := by
  intro h
  have hle : (-2 : ℝ) ≤ -1 := by norm_num
  exact absurd (h hle) (by norm_num)

/-! ### Metric-preserving -/

/-- `x ↦ x + 5` preserves absolute differences. -/
theorem metricPreserving_addFive : MetricPreserving (fun x => x + 5) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have : (x + 5) - (y + 5) = x - y := by ring
  rw [this]

/-- `x ↦ 2x` does not: `|1 - 2| = 1`, while `|2 - 4| = 2`. -/
theorem not_metricPreserving_twoMul : ¬ MetricPreserving (fun x => 2 * x) := by
  intro h
  have hdist := h.dist_eq 1 2
  rw [Real.dist_eq, Real.dist_eq] at hdist
  exact absurd hdist (by norm_num)

/-! ### Addition-preserving -/

/-- `x ↦ 3x` preserves addition. -/
theorem additionPreserving_threeMul : AdditionPreserving (fun x => 3 * x) :=
  ⟨⟨fun x => 3 * x, fun x y => by ring⟩, rfl⟩

/-- `x ↦ x + 1` does not: `f (0 + 0) = 1`, while `f 0 + f 0 = 2`. -/
theorem not_additionPreserving_addOne : ¬ AdditionPreserving (fun x => x + 1) := by
  intro ⟨φ, hφ⟩
  have h0 := map_add φ 0 0
  rw [hφ] at h0
  exact absurd h0 (by norm_num)

end FongSpivak2018.Chapter1.Exercise_1_1
