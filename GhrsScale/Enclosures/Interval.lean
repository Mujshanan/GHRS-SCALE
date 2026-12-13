/-
  Scalar interval enclosure contracts.

  The enclosure is an assumption-bearing certificate: the soundness field
  must be supplied by a trusted interval evaluator or another justified
  enclosure procedure. This structure does not itself implement interval
  arithmetic.
-/
import Mathlib

namespace GhrsScale

/-- A sound enclosure of a scalar function over a set of inputs. -/
structure ScalarEnclosure {X : Type*}
    (region : Set X) (f : X → ℝ) where
  lower : ℝ
  upper : ℝ
  ordered : lower ≤ upper
  sound : ∀ x, x ∈ region → lower ≤ f x ∧ f x ≤ upper

/-- An upper enclosure below the threshold proves universal feasibility. -/
theorem ScalarEnclosure.upper_below_threshold
    {X : Type*} {region : Set X} {f : X → ℝ}
    (e : ScalarEnclosure region f) {threshold : ℝ}
    (h : e.upper ≤ threshold) :
    ∀ x, x ∈ region → f x ≤ threshold := by
  intro x hx
  exact le_trans (e.sound x hx).2 h

/-- A lower enclosure strictly above the threshold proves universal
    violation of this scalar constraint throughout the region. -/
theorem ScalarEnclosure.lower_above_threshold
    {X : Type*} {region : Set X} {f : X → ℝ}
    (e : ScalarEnclosure region f) {threshold : ℝ}
    (h : threshold < e.lower) :
    ∀ x, x ∈ region → threshold < f x := by
  intro x hx
  exact lt_of_lt_of_le h (e.sound x hx).1

end GhrsScale
