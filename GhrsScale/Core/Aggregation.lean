/-
  Fail-closed aggregation of terminal partition dispositions.

  Any pending or unresolved leaf forces ABSTAIN. Otherwise any certified
  failure forces FAIL. PASS is returned only when every leaf is certifiedPass.
-/
import GhrsScale.Core.Disposition

namespace GhrsScale

/-- Whether a terminal disposition prevents a conclusive global result. -/
def Disposition.requiresAbstention : Disposition → Bool
  | .pending => true
  | .unresolved => true
  | .certifiedPass => false
  | .certifiedFail => false

/-- Whether a terminal disposition carries a certified failure. -/
def Disposition.isCertifiedFailure : Disposition → Bool
  | .certifiedFail => true
  | _ => false

/-- Aggregate all terminal dispositions using ABSTAIN > FAIL > PASS. -/
def aggregateDispositions (ds : List Disposition) : Verdict :=
  if ds.any Disposition.requiresAbstention then
    .abstain
  else if ds.any Disposition.isCertifiedFailure then
    .fail
  else
    .pass

@[simp] theorem aggregateDispositions_empty :
    aggregateDispositions [] = .pass := by
  simp [aggregateDispositions, Disposition.requiresAbstention,
    Disposition.isCertifiedFailure]

@[simp] theorem aggregateDispositions_single_pass :
    aggregateDispositions [.certifiedPass] = .pass := by
  simp [aggregateDispositions, Disposition.requiresAbstention,
    Disposition.isCertifiedFailure]

@[simp] theorem aggregateDispositions_single_fail :
    aggregateDispositions [.certifiedFail] = .fail := by
  simp [aggregateDispositions, Disposition.requiresAbstention,
    Disposition.isCertifiedFailure]

@[simp] theorem aggregateDispositions_single_pending :
    aggregateDispositions [.pending] = .abstain := by
  simp [aggregateDispositions, Disposition.requiresAbstention,
    Disposition.isCertifiedFailure]

@[simp] theorem aggregateDispositions_single_unresolved :
    aggregateDispositions [.unresolved] = .abstain := by
  simp [aggregateDispositions, Disposition.requiresAbstention,
    Disposition.isCertifiedFailure]

@[simp] theorem aggregateDispositions_pending_head (ds : List Disposition) :
    aggregateDispositions (.pending :: ds) = .abstain := by
  simp [aggregateDispositions, Disposition.requiresAbstention,
    Disposition.isCertifiedFailure]

@[simp] theorem aggregateDispositions_unresolved_head
    (ds : List Disposition) :
    aggregateDispositions (.unresolved :: ds) = .abstain := by
  simp [aggregateDispositions, Disposition.requiresAbstention,
    Disposition.isCertifiedFailure]

end GhrsScale
