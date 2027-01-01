module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/


public import Papers.arxiv_2611_05981.PoissonTree
public import Papers.arxiv_2611_05981.WeakSignal
public import Papers.arxiv_2611_05981.WeakFinite

/-!
# Boundary-weighted Gibbs measures on a finite signed tree

Definition 6.1. The tree is the depth-`r` truncation of the signed factor tree of
Definition 2.3 (`PoissonTree.ordinary`), so an assignment gives a value to each vertex in
`PoissonTree.ball ω r` and its clauses are `PoissonTree.clauses ω r`. The Gibbs measure is the
normalised sum over all assignments of the satisfaction indicator times the boundary weights.
No recursion over the tree is used in the definitions.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Finset PoissonTree TreeUpdate Weak

/-- A sampled factor tree with a sign at each literal. -/
abbrev Marked (d : ℕ) := Sample d (Fin (d + 1) → Bool)

/-- Assignments to all variables of the depth-`r` tree. -/
abbrev Spins {d : ℕ} (ω : Marked d) (r : ℕ) := ↥(ball ω r) → Bool

variable {d : ℕ} (ω : Marked d) (p : Node d → BitProb) (r : ℕ)

theorem root_mem : [] ∈ ball ω r := by simp [mem_ball, generation]

/-- The root of the depth-`r` tree. -/
@[expose] def root : ↥(ball ω r) := ⟨[], root_mem ω r⟩

/-- Every clause of the tree has a literal whose variable takes the satisfying sign. -/
@[expose] def Satisfies (σ : Spins ω r) : Prop :=
  ∀ (c : Node d × ℕ) (h : c ∈ clauses ω r),
    ∃ i, σ ⟨scope c.1 c.2 i, scope_subset h i⟩ = (ω c.1).2 c.2 i

/-- Two assignments coincide on the boundary, that is, on the vertices of depth `r`. -/
@[expose] def Agree (σ τ : Spins ω r) : Prop :=
  ∀ u : ↥(ball ω r), u.val ∈ generation ω r → σ u = τ u

open scoped Classical in
/-- Satisfaction indicator times the boundary weights `p_u^σ_u (1 - p_u)^(1 - σ_u)`. -/
@[expose] def gibbsWeight (σ : Spins ω r) : ℝ :=
  (if Satisfies ω r σ then 1 else 0) *
    ∏ u : ↥(ball ω r) with u.val ∈ generation ω r, signed (p u.val) (σ u)

/-- The normalising constant, a sum over all assignments of the tree. -/
@[expose] def partition : ℝ := ∑ σ : Spins ω r, gibbsWeight ω p r σ

theorem signed_nonneg (q : BitProb) (b : Bool) : 0 ≤ signed q b := by
  cases b
  · simpa [signed] using q.property.2
  · simpa [signed] using q.property.1

theorem gibbsWeight_nonneg (σ : Spins ω r) : 0 ≤ gibbsWeight ω p r σ :=
  mul_nonneg (by split <;> norm_num) (prod_nonneg fun _ _ ↦ signed_nonneg _ _)

open scoped Classical in
/-- The Gibbs measure of Definition 6.1. If the partition function vanishes, which does not
happen for weights in `(0,1)` (see `partition_pos`), it is a point mass by convention. -/
@[expose] def gibbs : CoreLaw.Dist (Spins ω r) :=
  if h : partition ω p r = 0 then
    { wt := fun σ ↦ if σ = fun _ ↦ false then 1 else 0
      pos := fun _ ↦ by split <;> norm_num
      total := by simp }
  else
    { wt := fun σ ↦ gibbsWeight ω p r σ / partition ω p r
      pos := fun σ ↦ div_nonneg (gibbsWeight_nonneg ω p r σ)
        (sum_nonneg fun τ _ ↦ gibbsWeight_nonneg ω p r τ)
      total := by rw [← sum_div]; exact div_self h }

/-- The root marginal `p_{r,P}` for given tree and boundary weights. -/
@[expose] def marginal : ℝ := (gibbs ω p r).pr fun σ ↦ σ (root ω r) = true

/-- The root probability `Q_{r,P}` conditional on the boundary values of `σ`. -/
@[expose] def conditional (σ : Spins ω r) : ℝ :=
  (gibbs ω p r).pr (fun τ ↦ τ (root ω r) = true ∧ Agree ω r τ σ) /
    (gibbs ω p r).pr (fun τ ↦ Agree ω r τ σ)

theorem marginal_mem : marginal ω p r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨CoreLaw.Dist.nonneg _ _, CoreLaw.Dist.le_one _ _⟩

theorem conditional_mem (σ : Spins ω r) : conditional ω p r σ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (CoreLaw.Dist.nonneg _ _) (CoreLaw.Dist.nonneg _ _),
    div_le_one_of_le₀ (CoreLaw.Dist.mono _ fun _ h ↦ h.2) (CoreLaw.Dist.nonneg _ _)⟩

/-- The pair `(p_{r,P}, Q_{r,P})` when the boundary is read from `σ`. -/
@[expose] def observe (σ : Spins ω r) : Observation :=
  (⟨marginal ω p r, marginal_mem ω p r⟩, ⟨conditional ω p r σ, conditional_mem ω p r σ⟩)

/-- Law of the pair for a fixed tree and fixed weights, with `σ` drawn from the Gibbs measure. -/
@[expose] def pairGiven : MeasureTheory.ProbabilityMeasure Observation :=
  pack (gibbs ω p r) (observe ω p r)

end

end

end Papers.arxiv_2611_05981.TreeGibbs
