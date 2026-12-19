import GhrsScale.Core.Verdict

/-!
Proof-carrying partition trees.

A PASS leaf proves every required constraint throughout its region. A FAIL
leaf names one fixed constraint and proves that it is violated throughout
that entire region. An unresolved leaf carries no verdict evidence.
-/

namespace GhrsScale

inductive PartitionTree {X : Type u} {ι : Type v}
    (Constraint : ι → X → Prop) : Set X → Type (max (u + 1) v)
  | passLeaf {B : Set X}
      (proof : ∀ x, x ∈ B → ∀ i, Constraint i x) :
      PartitionTree Constraint B
  | failLeaf {B : Set X} (i : ι)
      (proof : ∀ x, x ∈ B → ¬ Constraint i x) :
      PartitionTree Constraint B
  | unresolvedLeaf {B : Set X} :
      PartitionTree Constraint B
  | split {B L R : Set X}
      (leftSubset : L ⊆ B)
      (rightSubset : R ⊆ B)
      (coverage : B = L ∪ R)
      (left : PartitionTree Constraint L)
      (right : PartitionTree Constraint R) :
      PartitionTree Constraint B

/-- Every point in the root region occurs in at least one terminal leaf. -/
def CoveredByLeaves {X : Type u} {ι : Type v}
    {Constraint : ι → X → Prop} {B : Set X} :
    PartitionTree Constraint B → X → Prop
  | .passLeaf _ => fun x => x ∈ B
  | .failLeaf _ _ => fun x => x ∈ B
  | .unresolvedLeaf => fun x => x ∈ B
  | .split _ _ _ left right =>
      fun x => CoveredByLeaves left x ∨ CoveredByLeaves right x

theorem coveredByLeaves_subset_root
    {X : Type u} {ι : Type v} {Constraint : ι → X → Prop}
    {B : Set X} (tree : PartitionTree Constraint B) :
    ∀ x, CoveredByLeaves tree x → x ∈ B := by
  induction tree with
  | passLeaf proof =>
      intro x hx
      exact hx
  | failLeaf i proof =>
      intro x hx
      exact hx
  | unresolvedLeaf =>
      intro x hx
      exact hx
  | @split B L R leftSubset rightSubset coverage left right ihLeft ihRight =>
      intro x hx
      rcases hx with hxLeft | hxRight
      · exact leftSubset (ihLeft x hxLeft)
      · exact rightSubset (ihRight x hxRight)

theorem root_subset_coveredByLeaves
    {X : Type u} {ι : Type v} {Constraint : ι → X → Prop}
    {B : Set X} (tree : PartitionTree Constraint B) :
    ∀ x, x ∈ B → CoveredByLeaves tree x := by
  induction tree with
  | passLeaf proof =>
      intro x hx
      exact hx
  | failLeaf i proof =>
      intro x hx
      exact hx
  | unresolvedLeaf =>
      intro x hx
      exact hx
  | @split B L R leftSubset rightSubset coverage left right ihLeft ihRight =>
      intro x hx
      have hxUnion : x ∈ L ∪ R := by
        rw [← coverage]
        exact hx
      rcases (show x ∈ L ∨ x ∈ R by simpa only [Set.mem_union] using hxUnion) with hxLeft | hxRight
      · exact Or.inl (ihLeft x hxLeft)
      · exact Or.inr (ihRight x hxRight)

/-- Exact coverage: terminal leaf regions cover precisely the root region. -/
theorem partitionTree_exact_coverage
    {X : Type u} {ι : Type v} {Constraint : ι → X → Prop}
    {B : Set X} (tree : PartitionTree Constraint B) :
    ∀ x, x ∈ B ↔ CoveredByLeaves tree x := by
  intro x
  constructor
  · exact root_subset_coveredByLeaves tree x
  · exact coveredByLeaves_subset_root tree x

/-- True exactly when every terminal leaf is a proof-carrying PASS leaf. -/
def PartitionTree.allPass {X : Type u} {ι : Type v}
    {Constraint : ι → X → Prop} {B : Set X} :
    PartitionTree Constraint B → Bool
  | .passLeaf _ => true
  | .failLeaf _ _ => false
  | .unresolvedLeaf => false
  | .split _ _ _ left right => left.allPass && right.allPass

theorem PartitionTree.allPass_sound
    {X : Type u} {ι : Type v} {Constraint : ι → X → Prop}
    {B : Set X} (tree : PartitionTree Constraint B)
    (h : tree.allPass = true) :
    ∀ x, x ∈ B → ∀ i, Constraint i x := by
  induction tree with
  | passLeaf proof =>
      exact proof
  | failLeaf i proof =>
      simp [allPass] at h
  | unresolvedLeaf =>
      simp [allPass] at h
  | @split B L R leftSubset rightSubset coverage left right ihLeft ihRight =>
      simp [allPass] at h
      intro x hx i
      have hxUnion : x ∈ L ∪ R := by
        rw [← coverage]
        exact hx
      rcases (show x ∈ L ∨ x ∈ R by simpa only [Set.mem_union] using hxUnion) with hxLeft | hxRight
      · exact ihLeft h.1 x hxLeft i
      · exact ihRight h.2 x hxRight i

/-- Merge two leaf failure summaries only when they name the same constraint. -/
def combineFailure {ι : Type v} [DecidableEq ι] :
    Option ι → Option ι → Option ι
  | some i, some j => if i = j then some i else none
  | _, _ => none

theorem combineFailure_eq_some
    {ι : Type v} [DecidableEq ι] {l r : Option ι} {i : ι}
    (h : combineFailure l r = some i) :
    l = some i ∧ r = some i := by
  cases l with
  | none => simp [combineFailure] at h
  | some a =>
    cases r with
    | none => simp [combineFailure] at h
    | some b =>
      simp only [combineFailure] at h
      split at h
      · rename_i hab
        simp_all
      · simp_all

/-- A summary exists only when every leaf fails the same fixed constraint. -/
def PartitionTree.uniformFailure {X : Type u} {ι : Type v}
    [DecidableEq ι] {Constraint : ι → X → Prop} {B : Set X} :
    PartitionTree Constraint B → Option ι
  | .passLeaf _ => none
  | .failLeaf i _ => some i
  | .unresolvedLeaf => none
  | .split _ _ _ left right =>
      combineFailure left.uniformFailure right.uniformFailure

theorem PartitionTree.uniformFailure_sound
    {X : Type u} {ι : Type v} [DecidableEq ι]
    {Constraint : ι → X → Prop} {B : Set X}
    (tree : PartitionTree Constraint B) :
    ∀ i, tree.uniformFailure = some i →
      ∀ x, x ∈ B → ¬ Constraint i x := by
  induction tree with
  | passLeaf proof =>
      intro i h
      simp [uniformFailure] at h
  | failLeaf j proof =>
      intro i h
      simp [uniformFailure] at h
      subst i
      exact proof
  | unresolvedLeaf =>
      intro i h
      simp [uniformFailure] at h
  | @split B L R leftSubset rightSubset coverage left right ihLeft ihRight =>
      intro i h
      have hChildren := combineFailure_eq_some h
      rcases hChildren with ⟨hLeft, hRight⟩
      intro x hx
      have hxUnion : x ∈ L ∪ R := by
        rw [← coverage]
        exact hx
      rcases (show x ∈ L ∨ x ∈ R by simpa only [Set.mem_union] using hxUnion) with hxL | hxR
      · exact ihLeft i hLeft x hxL
      · exact ihRight i hRight x hxR

/-- Root verdict is PASS, FAIL, or ABSTAIN. A mixed partition abstains. -/
def PartitionTree.rootVerdict {X : Type u} {ι : Type v}
    [DecidableEq ι] {Constraint : ι → X → Prop} {B : Set X}
    (tree : PartitionTree Constraint B) : Verdict :=
  if tree.allPass then .pass
  else if tree.uniformFailure.isSome then .fail
  else .abstain

theorem PartitionTree.rootVerdict_pass_sound
    {X : Type u} {ι : Type v} [DecidableEq ι]
    {Constraint : ι → X → Prop} {B : Set X}
    (tree : PartitionTree Constraint B)
    (h : tree.rootVerdict = .pass) :
    ∀ x, x ∈ B → ∀ i, Constraint i x := by
  cases hall : tree.allPass with
  | false =>
      by_cases hsome : tree.uniformFailure.isSome = true <;>
        simp [rootVerdict, hall, hsome] at h
  | true =>
      exact tree.allPass_sound hall

theorem PartitionTree.rootVerdict_fail_sound
    {X : Type u} {ι : Type v} [DecidableEq ι]
    {Constraint : ι → X → Prop} {B : Set X}
    (tree : PartitionTree Constraint B)
    (h : tree.rootVerdict = .fail) :
    ∃ i, ∀ x, x ∈ B → ¬ Constraint i x := by
  cases hall : tree.allPass with
  | true =>
      simp [rootVerdict, hall] at h
  | false =>
      cases hsome : tree.uniformFailure.isSome with
      | false =>
          simp [rootVerdict, hall, hsome] at h
      | true =>
          cases hu : tree.uniformFailure with
          | none =>
              simp [hu] at hsome
          | some i =>
              exact ⟨i, tree.uniformFailure_sound i hu⟩

/-- PASS is returned exactly when every terminal leaf carries PASS evidence. -/
theorem PartitionTree.rootVerdict_pass_iff
    {X : Type u} {ι : Type v} [DecidableEq ι]
    {Constraint : ι → X → Prop} {B : Set X}
    (tree : PartitionTree Constraint B) :
    tree.rootVerdict = .pass ↔ tree.allPass = true := by
  cases hall : tree.allPass with
  | false =>
      cases hsome : tree.uniformFailure.isSome <;>
        simp [rootVerdict, hall, hsome]
  | true =>
      simp [rootVerdict, hall]

/-- FAIL is returned exactly when no global PASS exists and a uniform
    constraint-failure certificate is available. -/
theorem PartitionTree.rootVerdict_fail_iff
    {X : Type u} {ι : Type v} [DecidableEq ι]
    {Constraint : ι → X → Prop} {B : Set X}
    (tree : PartitionTree Constraint B) :
    tree.rootVerdict = .fail ↔
      tree.allPass = false ∧ tree.uniformFailure.isSome = true := by
  cases hall : tree.allPass <;>
    cases hsome : tree.uniformFailure.isSome <;>
    simp [rootVerdict, hall, hsome]

/-- ABSTAIN is returned exactly when neither a global PASS nor a uniform
    global FAIL certificate is available. -/
theorem PartitionTree.rootVerdict_abstain_iff
    {X : Type u} {ι : Type v} [DecidableEq ι]
    {Constraint : ι → X → Prop} {B : Set X}
    (tree : PartitionTree Constraint B) :
    tree.rootVerdict = .abstain ↔
      tree.allPass = false ∧ tree.uniformFailure.isSome = false := by
  cases hall : tree.allPass with
  | true =>
      simp [rootVerdict, hall]
  | false =>
      cases hu : tree.uniformFailure with
      | none =>
          simp [rootVerdict, hall, hu]
      | some i =>
          simp [rootVerdict, hall, hu]

end GhrsScale
