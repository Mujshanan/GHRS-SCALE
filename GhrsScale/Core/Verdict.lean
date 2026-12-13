/-
  GHRS-SCALE: core verdict semantics.
  Evidence soundness and aggregation proofs are developed in separate modules.
-/
import Mathlib

namespace GhrsScale

inductive Verdict where
  | pass
  | fail
  | abstain
  deriving DecidableEq, Repr

inductive Disposition where
  | pending
  | certifiedPass
  | certifiedFail
  | unresolved
  deriving DecidableEq, Repr

/-- Reporting precedence: ABSTAIN dominates FAIL, which dominates PASS. -/
def verdictRank : Verdict → Nat
  | .pass => 0
  | .fail => 1
  | .abstain => 2

def joinVerdict (a b : Verdict) : Verdict :=
  if verdictRank a ≤ verdictRank b then b else a

@[simp] theorem joinVerdict_pass_left (v : Verdict) :
    joinVerdict .pass v = v := by
  cases v <;> rfl

@[simp] theorem joinVerdict_pass_right (v : Verdict) :
    joinVerdict v .pass = v := by
  cases v <;> rfl

@[simp] theorem joinVerdict_abstain_left (v : Verdict) :
    joinVerdict .abstain v = .abstain := by
  cases v <;> rfl

@[simp] theorem joinVerdict_abstain_right (v : Verdict) :
    joinVerdict v .abstain = .abstain := by
  cases v <;> rfl

end GhrsScale
