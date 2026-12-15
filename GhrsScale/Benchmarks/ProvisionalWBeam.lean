/-!
Provisional W18x50-labelled beam gate benchmark.

This module is a controller-level synthetic fixture. Utilization values are
dimensionless test inputs, not values computed from the W18x50 section, OpenSees,
or an AISC design check. The fixture deliberately tests the three verdict
paths and the fail-closed treatment of an unresolved interval.
-/ 
import GhrsScale.Core.Verdict
import GhrsScale.Enclosures.Interval
import GhrsScale.Partition.Tree

namespace GhrsScale.Benchmarks.ProvisionalWBeam

/-- A single synthetic beam configuration. -/
abbrev BeamCase := Unit

/-- Synthetic utilization values used only to exercise the gate. -/
def safeUtilization (_ : BeamCase) : ℝ := (4 : ℝ) / 5
def failingUtilization (_ : BeamCase) : ℝ := (21 : ℝ) / 20

/-- The normalized gate: utilization must not exceed one. -/
def UtilizationConstraint (_ : Unit) (x : BeamCase) : Prop :=
  safeUtilization x ≤ 1

def SafeRegion : Set BeamCase := Set.univ

def safeEnclosure : ScalarEnclosure SafeRegion safeUtilization where
  lower := (4 : ℝ) / 5
  upper := (4 : ℝ) / 5
  ordered := le_rfl
  sound := by
    intro x hx
    simp [safeUtilization]

def failingEnclosure : ScalarEnclosure SafeRegion failingUtilization where
  lower := (21 : ℝ) / 20
  upper := (21 : ℝ) / 20
  ordered := le_rfl
  sound := by
    intro x hx
    simp [failingUtilization]

/-- A sound whole-region PASS leaf for the 0.80 synthetic utilization. -/
def safeTree : PartitionTree UtilizationConstraint SafeRegion :=
  .passLeaf (by
    intro x hx i
    simp [UtilizationConstraint, safeUtilization])

/-- A sound whole-region FAIL leaf for the 1.05 synthetic utilization. -/
def failingTree : PartitionTree
    (fun (_ : Unit) (x : BeamCase) => failingUtilization x ≤ 1)
    SafeRegion :=
  .failLeaf () (by
    intro x hx
    norm_num [failingUtilization])

/-- Unknown interval evidence is represented as unresolved, never PASS. -/
def unresolvedTree :
    PartitionTree UtilizationConstraint SafeRegion :=
  .unresolvedLeaf

/-- A mixed partition with one PASS region and one unresolved empty region.
    The unresolved leaf is retained; it cannot be silently discarded. -/
def mixedTree : PartitionTree UtilizationConstraint SafeRegion :=
  .split
    (by intro x hx; exact hx)
    (by intro x hx; exact False.elim hx)
    (by ext x; simp [SafeRegion])
    safeTree
    .unresolvedLeaf

example : safeEnclosure.upper ≤ 1 := by
  norm_num [safeEnclosure]

example : ∀ x, x ∈ SafeRegion → safeUtilization x ≤ 1 :=
  safeEnclosure.upper_below_threshold (by norm_num [safeEnclosure])

example : ∀ x, x ∈ SafeRegion → 1 < failingUtilization x :=
  failingEnclosure.lower_above_threshold (by norm_num [failingEnclosure])

example : safeTree.rootVerdict = .pass := by
  simp [PartitionTree.rootVerdict, safeTree, PartitionTree.allPass]

example : failingTree.rootVerdict = .fail := by
  simp [PartitionTree.rootVerdict, failingTree,
    PartitionTree.allPass, PartitionTree.uniformFailure,
    combineFailure]

example : unresolvedTree.rootVerdict = .abstain := by
  simp [PartitionTree.rootVerdict, unresolvedTree,
    PartitionTree.allPass, PartitionTree.uniformFailure]

example : mixedTree.rootVerdict = .abstain := by
  simp [PartitionTree.rootVerdict, mixedTree, safeTree,
    PartitionTree.allPass, PartitionTree.uniformFailure,
    combineFailure]

/-- Point-valued synthetic sweep classifier. This is not an interval solver. -/
def pointVerdict (utilization : ℝ) : Verdict :=
  if utilization ≤ 1 then .pass else .fail

example : pointVerdict ((80 : ℝ) / 100) = .pass := by
  norm_num [pointVerdict]
example : pointVerdict ((95 : ℝ) / 100) = .pass := by
  norm_num [pointVerdict]
example : pointVerdict 1 = .pass := by
  norm_num [pointVerdict]
example : pointVerdict ((101 : ℝ) / 100) = .fail := by
  norm_num [pointVerdict]
example : pointVerdict ((105 : ℝ) / 100) = .fail := by
  norm_num [pointVerdict]
example : pointVerdict ((120 : ℝ) / 100) = .fail := by
  norm_num [pointVerdict]

/-- Twelve deterministic normalized-utilization cases for regression. -/
def syntheticSweep : List Verdict :=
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

end GhrsScale.Benchmarks.ProvisionalWBeam
