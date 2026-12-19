import GhrsScale.Core.Verdict
import GhrsScale.Core.AgentExecution
import GhrsScale.Enclosures.Interval
import GhrsScale.Partition.Tree

/-!
Provisional W18x50-labelled beam gate benchmark.

This module is a controller-level synthetic fixture. Utilization values are
dimensionless test inputs, not values computed from the W18x50 section, OpenSees,
or an AISC design check. The fixture tests PASS, FAIL, ABSTAIN, interval overlap,
mixed partitions, resource exhaustion, retry policy, and a deterministic sweep.
-/

namespace GhrsScale.Benchmarks.ProvisionalWBeam

abbrev BeamCase := Unit

/-- Synthetic point utilization values used only to exercise the gate. -/
noncomputable def safeUtilization (_ : BeamCase) : ℝ := (4 : ℝ) / 5
noncomputable def failingUtilization (_ : BeamCase) : ℝ := (21 : ℝ) / 20

/-- The normalized gate: utilization must not exceed one. -/
def UtilizationConstraint (_ : Unit) (x : BeamCase) : Prop :=
  safeUtilization x ≤ 1

def SafeRegion : Set BeamCase := Set.univ

noncomputable def safeEnclosure : ScalarEnclosure SafeRegion safeUtilization where
  lower := (4 : ℝ) / 5
  upper := (4 : ℝ) / 5
  ordered := le_rfl
  sound := by
    intro x hx
    simp [safeUtilization]

noncomputable def failingEnclosure : ScalarEnclosure SafeRegion failingUtilization where
  lower := (21 : ℝ) / 20
  upper := (21 : ℝ) / 20
  ordered := le_rfl
  sound := by
    intro x hx
    simp [failingUtilization]

/-- Sound whole-region PASS leaf for the 0.80 synthetic utilization. -/
noncomputable def safeTree : PartitionTree UtilizationConstraint SafeRegion :=
  .passLeaf (by
    intro x hx i
    norm_num [UtilizationConstraint, safeUtilization])

/-- Sound whole-region FAIL leaf for the 1.05 synthetic utilization. -/
noncomputable def failingTree : PartitionTree
    (fun (_ : Unit) (x : BeamCase) => failingUtilization x ≤ 1)
    SafeRegion :=
  .failLeaf () (by
    intro x hx
    norm_num [failingUtilization])

/-- A continuous synthetic utilization interval spanning the limit. -/
def uncertainRegion : Set ℝ := Set.Icc 0 1
noncomputable def uncertainUtilization (x : ℝ) : ℝ := (95 : ℝ) / 100 + (10 : ℝ) / 100 * x

noncomputable def uncertainEnclosure :
    ScalarEnclosure uncertainRegion uncertainUtilization where
  lower := (95 : ℝ) / 100
  upper := (105 : ℝ) / 100
  ordered := by norm_num
  sound := by
    intro x hx
    constructor <;> dsimp [uncertainUtilization] <;>
      nlinarith [hx.1, hx.2]

noncomputable def uncertainTree : PartitionTree
    (fun (_ : Unit) (x : ℝ) => uncertainUtilization x ≤ 1)
    uncertainRegion :=
  .unresolvedLeaf

/-- Unknown interval evidence is represented as unresolved, never PASS. -/
noncomputable def unresolvedTree :
    PartitionTree UtilizationConstraint SafeRegion :=
  .unresolvedLeaf

/-- Mixed PASS/unresolved partition; unresolved coverage is retained. -/
noncomputable def mixedTree : PartitionTree UtilizationConstraint SafeRegion :=
  .split
    (by intro x hx; exact hx)
    (by intro x hx; exact False.elim (by simpa using hx))
    (by ext x; simp [SafeRegion])
    safeTree
    (show PartitionTree UtilizationConstraint (∅ : Set BeamCase) from
      .unresolvedLeaf)

example : safeEnclosure.upper ≤ 1 := by
  norm_num [safeEnclosure]

example : ∀ x, x ∈ SafeRegion → safeUtilization x ≤ 1 :=
  safeEnclosure.upper_below_threshold (by norm_num [safeEnclosure])

example : ∀ x, x ∈ SafeRegion → 1 < failingUtilization x :=
  failingEnclosure.lower_above_threshold (by norm_num [failingEnclosure])

example : uncertainEnclosure.lower ≤ 1 ∧ 1 ≤ uncertainEnclosure.upper := by
  norm_num [uncertainEnclosure]

example : safeTree.rootVerdict = .pass := by
  simp [PartitionTree.rootVerdict, safeTree, PartitionTree.allPass]

example : failingTree.rootVerdict = .fail := by
  simp [PartitionTree.rootVerdict, failingTree,
    PartitionTree.allPass, PartitionTree.uniformFailure,
    combineFailure]

example : uncertainTree.rootVerdict = .abstain := by
  simp [PartitionTree.rootVerdict, uncertainTree,
    PartitionTree.allPass, PartitionTree.uniformFailure]

example : unresolvedTree.rootVerdict = .abstain := by
  simp [PartitionTree.rootVerdict, unresolvedTree,
    PartitionTree.allPass, PartitionTree.uniformFailure]

example : mixedTree.rootVerdict = .abstain := by
  simp [PartitionTree.rootVerdict, mixedTree, safeTree,
    PartitionTree.allPass, PartitionTree.uniformFailure,
    combineFailure]

/-- Point-valued synthetic sweep classifier; not an interval solver. -/
noncomputable def pointVerdict (utilization : ℝ) : Verdict :=
  if utilization ≤ 1 then .pass else .fail

example : pointVerdict ((80 : ℝ) / 100) = .pass := by norm_num [pointVerdict]
example : pointVerdict ((95 : ℝ) / 100) = .pass := by norm_num [pointVerdict]
example : pointVerdict 1 = .pass := by norm_num [pointVerdict]
example : pointVerdict ((101 : ℝ) / 100) = .fail := by norm_num [pointVerdict]
example : pointVerdict ((105 : ℝ) / 100) = .fail := by norm_num [pointVerdict]
example : pointVerdict ((120 : ℝ) / 100) = .fail := by norm_num [pointVerdict]

/-- Twelve deterministic normalized-utilization cases for regression. -/
noncomputable def syntheticSweep : List Verdict :=
  [ pointVerdict (80 / 100 : ℝ)
  , pointVerdict (85 / 100 : ℝ)
  , pointVerdict (90 / 100 : ℝ)
  , pointVerdict (95 / 100 : ℝ)
  , pointVerdict (99 / 100 : ℝ)
  , pointVerdict (1 : ℝ)
  , pointVerdict (101 / 100 : ℝ)
  , pointVerdict (102 / 100 : ℝ)
  , pointVerdict (105 / 100 : ℝ)
  , pointVerdict (110 / 100 : ℝ)
  , pointVerdict (115 / 100 : ℝ)
  , pointVerdict (120 / 100 : ℝ)
  ]

example : syntheticSweep =
    [.pass, .pass, .pass, .pass, .pass, .pass,
     .fail, .fail, .fail, .fail, .fail, .fail] := by
  norm_num [syntheticSweep, pointVerdict]

/-- Deterministic controller stress checks for retry and resource limits. -/
example : retryAllowed 5 0 true .transientIO = true := by
  norm_num [retryAllowed, effectiveRetryLimit]
example : retryAllowed 5 1 true .transientIO = false := by
  norm_num [retryAllowed, effectiveRetryLimit]
example : retryAllowed 5 0 true .deterministicEngineeringError = false := by
  rfl

def exhaustedSplitBudget : ExecutionBudget :=
  { splitsUsed := 4, maxSplits := 4
    probesUsed := 0, maxProbes := 8
    localUsed := 0, maxLocal := 8 }

example : budgetVerdict exhaustedSplitBudget = some .abstain := by
  simp [budgetVerdict, ExecutionBudget.exhausted, exhaustedSplitBudget]

example : roleAllows .proposer .writeManifest = false := by rfl
example : retrainingEligible .abstain true = false := by rfl
example : stampArtifactStatus .certifiedPilot .fail true = .draftUnverified := by rfl

end GhrsScale.Benchmarks.ProvisionalWBeam
