import GhrsScale.Core.Verdict

/-!
  GHRS-SCALE Agent Execution Contract v1.

  This module formalizes role capabilities, bounded execution, retry policy,
  pre-stamp invariants, artifact disposition, and retraining isolation.
  Cryptographic digest verification and external identity/authentication remain
  CAL/runtime responsibilities; Lean models their required presence and policy.
-/

namespace GhrsScale

inductive RunMode where
  | shadow
  | certifiedPilot
  deriving DecidableEq, Repr

inductive ArtifactStatus where
  | shadowOnly
  | draftUnverified
  | certified
  deriving DecidableEq, Repr

inductive AgentRole where
  | orchestrator
  | proposer
  | runnerGate
  | triagePackager
  deriving DecidableEq, Repr

inductive AgentOperation where
  | loadPinnedConfiguration
  | invokeRunner
  | queueTriage
  | emitCandidate
  | writeManifest
  | stampArtifact
  | changeScope
  | changeLimitTau
  | changeTemplateVersion
  | changeGateOrder
  | changeVerdict
  | changeEnclosure
  | packageReview
  deriving DecidableEq, Repr

/-- Explicit role/operation allow-list. Everything not listed is denied. -/
def roleAllows : AgentRole → AgentOperation → Bool
  | .orchestrator, .loadPinnedConfiguration => true
  | .orchestrator, .invokeRunner => true
  | .orchestrator, .queueTriage => true
  | .proposer, .emitCandidate => true
  | .runnerGate, .writeManifest => true
  | .runnerGate, .stampArtifact => true
  | .triagePackager, .packageReview => true
  | _, _ => false

@[simp] theorem proposer_cannot_write_manifest :
    roleAllows .proposer .writeManifest = false := rfl

@[simp] theorem orchestrator_cannot_change_scope :
    roleAllows .orchestrator .changeScope = false := rfl

@[simp] theorem triage_cannot_change_verdict :
    roleAllows .triagePackager .changeVerdict = false := rfl

/-- Hard upper bound: the contract permits no more than one agent retry. -/
def effectiveRetryLimit (configuredLimit : Nat) : Nat :=
  min configuredLimit 1

inductive RetryCause where
  | transientIO
  | runnerTimeout
  | malformedProposerOutput
  | deterministicEngineeringError
  | terminalAbstain
  | terminalFail
  deriving DecidableEq, Repr

/-- Retry only eligible transient/proposer failures, once at most, while
    execution budget remains. Deterministic errors and terminal verdicts stop. -/
def retryAllowed (configuredLimit retriesUsed : Nat)
    (budgetAvailable : Bool) (cause : RetryCause) : Bool :=
  budgetAvailable &&
    retriesUsed < effectiveRetryLimit configuredLimit &&
    (cause == .transientIO ||
      cause == .runnerTimeout ||
      cause == .malformedProposerOutput)

@[simp] theorem deterministic_error_never_retries
    (limit retries : Nat) (budget : Bool) :
    retryAllowed limit retries budget .deterministicEngineeringError = false := by
  simp [retryAllowed]

@[simp] theorem abstain_never_retries
    (limit retries : Nat) (budget : Bool) :
    retryAllowed limit retries budget .terminalAbstain = false := by
  simp [retryAllowed]

@[simp] theorem fail_never_retries
    (limit retries : Nat) (budget : Bool) :
    retryAllowed limit retries budget .terminalFail = false := by
  simp [retryAllowed]

theorem retry_limit_never_exceeds_one
    (limit retries : Nat) (budget : Bool) (cause : RetryCause)
    (h : retryAllowed limit retries budget cause = true) :
    retries < 1 := by
  unfold retryAllowed at h
  have hOuter := Bool.and_eq_true.mp h
  have hInner := Bool.and_eq_true.mp hOuter.2
  have hltBool : decide (retries < effectiveRetryLimit limit) = true :=
    hInner.1
  have hlt : retries < effectiveRetryLimit limit :=
    of_decide_eq_true hltBool
  unfold effectiveRetryLimit at hlt
  exact lt_of_lt_of_le hlt (Nat.min_le_right limit 1)

/-- Runtime counters are monotone totals for one pinned execution. -/
structure ExecutionBudget where
  splitsUsed : Nat
  maxSplits : Nat
  probesUsed : Nat
  maxProbes : Nat
  localUsed : Nat
  maxLocal : Nat
  deriving Repr

def ExecutionBudget.exhausted (b : ExecutionBudget) : Bool :=
  b.splitsUsed >= b.maxSplits ||
  b.probesUsed >= b.maxProbes ||
  b.localUsed >= b.maxLocal

def ExecutionBudget.available (b : ExecutionBudget) : Bool :=
  !b.exhausted

/-- Any exhausted resource immediately produces ABSTAIN. -/
def budgetVerdict (b : ExecutionBudget) : Option Verdict :=
  if b.exhausted then some .abstain else none

@[simp] theorem exhausted_budget_abstains (b : ExecutionBudget)
    (h : b.exhausted = true) :
    budgetVerdict b = some .abstain := by
  simp [budgetVerdict, h]

/-- A pre-stamp record. SHA-256 syntax and content binding are checked by CAL;
    this specification requires a manifest reference to be present. -/
structure PreStampRecord where
  runId : Option String
  templateId : Option String
  templateVersion : Option String
  presetId : Option String
  runMode : RunMode
  verdict : Verdict
  artifactStatus : ArtifactStatus
  eligibleForRetrain : Bool
  reasonCodes : Option (List String)
  manifestSha256 : Option String
  deriving Repr

/-- Structural invariants required before a normal record can be stamped.

    Mode-specific artifact policy resolves the source contract's overlap:
    SHADOW rows are always SHADOW_ONLY; in certified_pilot, ABSTAIN/FAIL rows
    are DRAFT_UNVERIFIED. Their verdicts still route to triage in either mode.
    reasonCodes is required as a field; an empty list is valid when there are no
    diagnostic codes. -/
def preStampValid (r : PreStampRecord) : Bool :=
  r.runId.isSome && r.runId != some "" &&
  r.templateId.isSome && r.templateId != some "" &&
  r.templateVersion.isSome && r.templateVersion != some "" &&
  r.presetId.isSome && r.presetId != some "" &&
  r.manifestSha256.isSome && r.manifestSha256 != some "" &&
  r.reasonCodes.isSome &&
  (if r.runMode == .shadow then
    r.artifactStatus == .shadowOnly
   else if r.verdict == .abstain || r.verdict == .fail then
    r.artifactStatus == .draftUnverified
   else true) &&
  (if r.artifactStatus == .certified then
    r.runMode == .certifiedPilot && r.verdict == .pass
   else true) &&
  (if r.verdict == .abstain then
    !r.eligibleForRetrain
   else true)

/-- Invalid records are quarantined as ABSTAIN, never treated as PASS/FAIL. -/
def effectiveVerdict (r : PreStampRecord) : Verdict :=
  if preStampValid r then r.verdict else .abstain

/-- Quarantined records are draft-only and cannot enter controlled deliverables.
    This is a validation-failure disposition, not a normal shadow artifact. -/
def effectiveArtifactStatus (r : PreStampRecord) : ArtifactStatus :=
  if preStampValid r then r.artifactStatus else .draftUnverified

@[simp] theorem invalid_record_abstains (r : PreStampRecord)
    (h : preStampValid r = false) :
    effectiveVerdict r = .abstain := by
  simp [effectiveVerdict, h]

@[simp] theorem invalid_record_is_draft (r : PreStampRecord)
    (h : preStampValid r = false) :
    effectiveArtifactStatus r = .draftUnverified := by
  simp [effectiveArtifactStatus, h]

/-- ABSTAIN is never retraining eligible, irrespective of audit flags. -/
def retrainingEligible (verdict : Verdict) (humanAuditApproved : Bool) : Bool :=
  verdict == .pass && humanAuditApproved

@[simp] theorem abstain_never_retraining_eligible (audit : Bool) :
    retrainingEligible .abstain audit = false := rfl

@[simp] theorem fail_never_retraining_eligible (audit : Bool) :
    retrainingEligible .fail audit = false := rfl

/-- Only a valid certified-pilot PASS with an approved pinned template can
    receive CERTIFIED. EoR approval remains a separate professional state. -/
def stampArtifactStatus (mode : RunMode) (verdict : Verdict)
    (templateApproved : Bool) : ArtifactStatus :=
  match mode, verdict, templateApproved with
  | .shadow, _, _ => .shadowOnly
  | .certifiedPilot, .pass, true => .certified
  | .certifiedPilot, _, _ => .draftUnverified

@[simp] theorem shadow_is_never_certified (v : Verdict) (approved : Bool) :
    stampArtifactStatus .shadow v approved = .shadowOnly := rfl

@[simp] theorem shadow_fail_remains_shadow_only (approved : Bool) :
    stampArtifactStatus .shadow .fail approved = .shadowOnly := rfl

@[simp] theorem pilot_nonpass_is_draft (approved : Bool) :
    stampArtifactStatus .certifiedPilot .fail approved = .draftUnverified := rfl

@[simp] theorem nonpass_is_never_certified (mode : RunMode)
    (approved : Bool) :
    stampArtifactStatus mode .abstain approved =
      (if mode == .shadow then .shadowOnly else .draftUnverified) := by
  cases mode <;> rfl

end GhrsScale
