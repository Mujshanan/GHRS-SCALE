import GhrsScale.Core.Disposition
import GhrsScale.Core.Verdict

/- 
  Proof-carrying partition trees.

  Each split records child containment and exact parent coverage. Terminal
  leaves retain their disposition, including unresolved states.
-/

universe u

namespace GhrsScale

/-- A finite partition tree indexed by the region it represents. -/
inductive PartitionTree {X : Type u} : Set X → Type (u + 1)
  | leaf {B : Set X} (disposition : Disposition) :
      PartitionTree B
  | split {B L R : Set X}
      (leftSubset : L ⊆ B)
      (rightSubset : R ⊆ B)
      (coverage : B = L ∪ R)
      (left : PartitionTree L)
      (right : PartitionTree R) :
      PartitionTree B

/-- Points represented by at least one terminal leaf of the tree. -/
def CoveredByLeaves {X : Type*} {B : Set X} :
    PartitionTree B → X → Prop
  | .leaf _ => fun x => x ∈ B
  | .split _ _ _ left right =>
      fun x => CoveredByLeaves left x ∨ CoveredByLeaves right x

/-- Every point represented by a leaf belongs to the tree's root region. -/
theorem coveredByLeaves_subset_root
    {X : Type*} {B : Set X}
    (tree : PartitionTree B) :
    ∀ x, CoveredByLeaves tree x → x ∈ B := by
  induction tree with
  | leaf disposition =>
      intro x hx
      exact hx
  | @split B L R leftSubset rightSubset coverage left right ihLeft ihRight =>
      intro x hx
      rcases hx with hxLeft | hxRight
      · exact leftSubset (ihLeft x hxLeft)
      · exact rightSubset (ihRight x hxRight)

/-- Every point in the root region is represented by a terminal leaf.
    This is the domain-coverage invariant preserved by refinement. -/
theorem root_subset_coveredByLeaves
    {X : Type*} {B : Set X}
    (tree : PartitionTree B) :
    ∀ x, x ∈ B → CoveredByLeaves tree x := by
  induction tree with
  | leaf disposition =>
      intro x hx
      exact hx
  | @split B L R leftSubset rightSubset coverage left right ihLeft ihRight =>
      intro x hx
      have hxUnion : x ∈ L ∪ R := by
        rw [← coverage]
        exact hx
      rcases Set.mem_union.mp hxUnion with hxLeft | hxRight
      · exact Or.inl (ihLeft x hxLeft)
      · exact Or.inr (ihRight x hxRight)

/-- Exact coverage: the union of terminal leaf regions equals the root. -/
theorem partitionTree_exact_coverage
    {X : Type*} {B : Set X}
    (tree : PartitionTree B) :
    ∀ x, x ∈ B ↔ CoveredByLeaves tree x := by
  intro x
  constructor
  · exact root_subset_coveredByLeaves tree x
  · exact coveredByLeaves_subset_root tree x

/-- Aggregate terminal dispositions with fail-closed precedence. -/
def PartitionTree.verdict {X : Type*} {B : Set X} :
    PartitionTree B → Verdict
  | .leaf disposition => disposition.toVerdict
  | .split _ _ _ left right =>
      joinVerdict left.verdict right.verdict

@[simp] theorem PartitionTree.verdict_leaf
    {X : Type*} {B : Set X} (d : Disposition) :
    (PartitionTree.leaf d : PartitionTree B).verdict =
      d.toVerdict := rfl

@[simp] theorem PartitionTree.verdict_split
    {X : Type*} {B L R : Set X}
    (leftSubset : L ⊆ B) (rightSubset : R ⊆ B)
    (coverage : B = L ∪ R)
    (left : PartitionTree L) (right : PartitionTree R) :
    (PartitionTree.split leftSubset rightSubset coverage left right).verdict =
      joinVerdict left.verdict right.verdict := rfl

end GhrsScale
