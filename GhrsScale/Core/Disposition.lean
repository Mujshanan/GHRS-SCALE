/-
  Terminal dispositions for GHRS-SCALE partition leaves.

  Pending and unresolved are deliberately mapped to ABSTAIN. They are never
  interpreted as a successful certification result.
-/
import GhrsScale.Core.Verdict

namespace GhrsScale

/-- Convert a terminal disposition into its fail-closed reporting verdict. -/
def Disposition.toVerdict : Disposition → Verdict
  | .pending => .abstain
  | .certifiedPass => .pass
  | .certifiedFail => .fail
  | .unresolved => .abstain

@[simp] theorem Disposition.pending_toVerdict :
    Disposition.toVerdict .pending = .abstain := rfl

@[simp] theorem Disposition.certifiedPass_toVerdict :
    Disposition.toVerdict .certifiedPass = .pass := rfl

@[simp] theorem Disposition.certifiedFail_toVerdict :
    Disposition.toVerdict .certifiedFail = .fail := rfl

@[simp] theorem Disposition.unresolved_toVerdict :
    Disposition.toVerdict .unresolved = .abstain := rfl

end GhrsScale
