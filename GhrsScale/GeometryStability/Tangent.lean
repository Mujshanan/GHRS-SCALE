import Mathlib

/-!
# Geometry-to-tangent stability: first consolidated theorem

This file isolates the mathematically valid implication:

  admissible parameter
  + coercivity at a reference parameter
  + a quadratic-form perturbation bound
  + a perturbation smaller than the reference coercivity margin
  => coercivity at the perturbed parameter.

Geometry admissibility alone does NOT imply structural stability. The
perturbation estimate is an explicit additional hypothesis.

The inverse estimate below is kept separate: a lower-Lipschitz bound for the
forward map is required. Deriving that bound from a nonlinear tangent estimate
requires additional hypotheses and is a later theorem.
-/

namespace GhrsScale.GeometryStability

variable {P V W : Type*}
variable [PseudoMetricSpace P]
variable [NormedAddCommGroup V]
variable [NormedAddCommGroup W]

/-- The quadratic form associated with a parameter-dependent tangent model. -/
abbrev TangentForm (P V : Type*) := P → V → ℝ

/-- Coercivity at one parameter with modulus μ. -/
def CoerciveAt (q : TangentForm P V) (p : P) (μ : ℝ) : Prop :=
  ∀ v, μ * ‖v‖ ^ 2 ≤ q p v

/-- A uniform quadratic-form perturbation estimate between two parameters. -/
def QuadraticPerturbationBound
    (q : TangentForm P V) (p p₀ : P) (L : ℝ) : Prop :=
  ∀ v, |q p v - q p₀ v| ≤ L * dist p p₀ * ‖v‖ ^ 2

/--
If the reference tangent form is coercive and its quadratic-form variation is
bounded, coercivity transfers with the reduced modulus μ - L * dist p p₀.
-/
theorem coercivity_transfers_under_perturbation
    (admissible : P → Prop)
    (q : TangentForm P V)
    (p p₀ : P) (μ L : ℝ)
    (hp : admissible p)
    (hbase : CoerciveAt q p₀ μ)
    (hpert : QuadraticPerturbationBound q p p₀ L) :
    admissible p ∧
      ∀ v, (μ - L * dist p p₀) * ‖v‖ ^ 2 ≤ q p v := by
  refine ⟨hp, ?_⟩
  intro v
  have hbase' := hbase v
  have hpert' := abs_le.mp (hpert v)
  have hlow :
      -(L * dist p p₀ * ‖v‖ ^ 2) ≤ q p v - q p₀ v :=
    hpert'.1
  nlinarith

/--
A strict perturbation-margin condition preserves positive quadratic energy
for every nonzero vector.
-/
theorem positive_tangent_form_of_margin
    (q : TangentForm P V)
    (p p₀ : P) (μ L : ℝ)
    (htransfer :
      ∀ v, (μ - L * dist p p₀) * ‖v‖ ^ 2 ≤ q p v)
    (hmargin : L * dist p p₀ < μ)
    {v : V} (hv : v ≠ 0) :
    0 < q p v := by
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnormsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnorm
  have hcoef : 0 < μ - L * dist p p₀ := by linarith
  have hprod : 0 < (μ - L * dist p p₀) * ‖v‖ ^ 2 :=
    mul_pos hcoef hnormsq
  exact lt_of_lt_of_le hprod (htransfer v)

/-- A forward map is lower-Lipschitz with constant β. -/
def LowerLipschitz (F : V → W) (β : ℝ) : Prop :=
  ∀ x y, β * ‖x - y‖ ≤ ‖F x - F y‖

/--
The inverse reconstruction estimate follows from a positive lower-Lipschitz
constant. This is stated independently of tangent coercivity until the
nonlinear tangent-to-forward-map theorem is supplied.
-/
theorem inverse_reconstruction_error
    (F : V → W) (β : ℝ)
    (hF : LowerLipschitz F β)
    (hβ : 0 < β)
    (x y : V) :
    ‖x - y‖ ≤ ‖F x - F y‖ / β := by
  apply (le_div_iff₀ hβ).2
  simpa [mul_comm] using hF x y

/-- A positive lower-Lipschitz constant also implies injectivity. -/
theorem lower_lipschitz_injective
    (F : V → W) (β : ℝ)
    (hF : LowerLipschitz F β)
    (hβ : 0 < β) :
    Function.Injective F := by
  intro x y hxy
  by_contra hne
  have hnorm : 0 < ‖x - y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpositive : 0 < β * ‖x - y‖ := mul_pos hβ hnorm
  have hbound := hF x y
  rw [hxy, sub_self, norm_zero] at hbound
  exact (not_lt_of_ge hbound) hpositive


/-! ## Concrete regression checks -/

/-- Identity observation has inverse stability constant one. -/
example (x y : ℝ) :
    ‖x - y‖ ≤ ‖(fun z : ℝ => z) x - (fun z : ℝ => z) y‖ / 1 := by
  exact inverse_reconstruction_error
    (F := fun z : ℝ => z) (β := 1)
    (by
      intro a b
      simp [LowerLipschitz])
    (by norm_num) x y

/-- The same lower-Lipschitz certificate forces the identity map to be injective. -/
example : Function.Injective (fun x : ℝ => x) := by
  apply lower_lipschitz_injective
    (F := fun x : ℝ => x) (β := 1)
  · intro x y
    simp [LowerLipschitz]
  · norm_num

end GhrsScale.GeometryStability
