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


public import Papers.arxiv_2611_05981.TreeGibbsGlue

/-!
# The Gibbs measure of a deeper tree

The root marginals of a tree of depth `r + 1` are the posteriors of Definition 6.3 evaluated
at the root marginals of the subtrees, and the boundary law is the product of the boundary laws
of the subtrees reweighted by the ratio of acceptance weights.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Finset PoissonTree TreeUpdate Weak LocalLaw Ordinary GraphLaw Pinning

variable {d : ℕ} {ω : Marked d} {p : Node d → BitProb} {r : ℕ}

/-- Signs of the clauses at the root. -/
abbrev signsAt (ω : Marked d) : Fin (ω []).1 → Signs d := rootSigns (ω []).1 (ω []).2

section Step

variable {C : Finset (Finset (Node d))} {B : Fin ((ω []).1 * d) → Finset (Finset (Node d))}

/-- Root probabilities of the subtrees restricted to the sets `B`. -/
@[expose] def childQuot (ω : Marked d) (p : Node d → BitProb) (r : ℕ)
    (B : Fin ((ω []).1 * d) → Finset (Finset (Node d))) : Fin (ω []).1 → Fin d → ℝ :=
  rows (ω []).1 d ℝ fun i ↦ quot (below ω i) (below p i) r (B i)

theorem side_sum (hB : ∀ i, 0 < total (below ω i) (below p i) r (B i)) (b : Bool) :
    ∑ T ∈ Fintype.piFinset B, dens ω p (r + 1) (glue b T) =
      (∏ i, total (below ω i) (below p i) r (B i)) *
        weight b (childQuot ω p r B) (signsAt ω) := by
  classical
  have h := bit_weight B (fun i ↦ dens (below ω i) (below p i) r) (fun T ↦ decide ([] ∈ T))
    (fun i ↦ dens_nonneg _ _ _) hB (signsAt ω) b
  simp only [decide_eq_true_iff] at h
  exact (sum_congr rfl fun T _ ↦ dens_glue b T).trans h

theorem total_step (h : Factors ω r C B)
    (hB : ∀ i, 0 < total (below ω i) (below p i) r (B i)) :
    total ω p (r + 1) C = (∏ i, total (below ω i) (below p i) r (B i)) *
      normalizer (childQuot ω p r B) (signsAt ω) := by
  rw [total, h.sum, Fintype.sum_bool, side_sum hB, side_sum hB, normalizer]
  ring

theorem quot_step (h : Factors ω r C B)
    (hB : ∀ i, 0 < total (below ω i) (below p i) r (B i)) :
    quot ω p (r + 1) C = weight true (childQuot ω p r B) (signsAt ω) /
      normalizer (childQuot ω p r B) (signsAt ω) := by
  have hn : ∑ U ∈ C with [] ∈ U, dens ω p (r + 1) U =
      (∏ i, total (below ω i) (below p i) r (B i)) *
        weight true (childQuot ω p r B) (signsAt ω) := by
    rw [sum_filter, h.sum, Fintype.sum_bool]
    simp only [glue_nil, ↓reduceIte, Bool.false_eq_true, sum_const_zero, add_zero]
    exact side_sum hB true
  rw [quot, hn, total_step h hB, mul_div_mul_left _ _ (prod_pos fun i _ ↦ hB i).ne']

end Step

theorem whole_zero (ω : Marked d) : whole ω 0 = {∅, {[]}} := by
  have hb : ball ω 0 = {[]} := by simp [ball, generation]
  rw [whole, hb]
  rfl

theorem dens_zero (ω : Marked d) (p : Node d → BitProb) (T : Finset (Node d)) :
    dens ω p 0 T = signed (p []) (decide ([] ∈ T)) := by
  classical
  have hg : Good ω 0 T := fun v j h ↦ absurd (mem_clauses.mp h).2.1 (Nat.not_lt_zero _)
  rw [dens, ite_eq_left hg, one_mul, generation, prod_singleton]

theorem total_zero (ω : Marked d) (p : Node d → BitProb) : total ω p 0 (whole ω 0) = 1 := by
  rw [total, whole_zero, sum_pair (singleton_ne_empty _).symm, dens_zero, dens_zero]
  simp [signed]

theorem quot_zero (ω : Marked d) (p : Node d → BitProb) :
    quot ω p 0 (whole ω 0) = p [] := by
  rw [quot, total_zero, div_one, whole_zero, sum_filter, sum_pair (singleton_ne_empty _).symm]
  simp [dens_zero, signed]

theorem interior (hd : 0 < d) (ω : Marked d) (p : Node d → BitProb)
    (hp : ∀ v, (p v : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (r : ℕ) :
    0 < total ω p r (whole ω r) ∧ quot ω p r (whole ω r) ∈ Set.Ioo (0 : ℝ) 1 := by
  induction r generalizing ω p with
  | zero =>
    rw [total_zero, quot_zero]
    exact ⟨one_pos, hp _⟩
  | succ r ih =>
    have hi (i : Fin ((ω []).1 * d)) := ih (below ω i) (below p i) fun v ↦ hp _
    have hq (j : Fin (ω []).1) (i : Fin d) := (hi (finProdFinEquiv (j, i))).2
    have h0 := weight_pos hd false (childQuot ω p r fun i ↦ whole (below ω i) r) (signsAt ω) hq
    have h1 := weight_pos hd true (childQuot ω p r fun i ↦ whole (below ω i) r) (signsAt ω) hq
    have hn := add_pos h0 h1
    rw [total_step factors_whole fun i ↦ (hi i).1, quot_step factors_whole fun i ↦ (hi i).1]
    exact ⟨mul_pos (prod_pos fun i _ ↦ (hi i).1) hn, div_pos h1 hn,
      (div_lt_one hn).mpr (lt_add_of_pos_left _ h0)⟩

/-- The partition function is positive, so the Gibbs measure is well defined for boundary
weights in `(0,1)`. -/
theorem partition_pos (hd : 0 < d) (ω : Marked d) (p : Node d → BitProb)
    (hp : ∀ v, (p v : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (r : ℕ) : 0 < partition ω p r := by
  rw [partition_total]
  exact (interior hd ω p hp r).1

/-- The observation in terms of the set of true vertices. -/
@[expose] def look (ω : Marked d) (p : Node d → BitProb) (r : ℕ) (T : Finset (Node d)) :
    Observation :=
  (⟨quot ω p r (whole ω r), quot_mem ω p r _⟩,
    ⟨quot ω p r (fiber ω r (edge ω r T)), quot_mem ω p r _⟩)

theorem observe_look (h : partition ω p r ≠ 0) (T : Finset (Node d)) :
    observe ω p r (spins ω r T) = look ω p r T :=
  Prod.ext (Subtype.ext (marginal_quot h)) (Subtype.ext (conditional_quot h T))

/-- Observations of all children, with the signs at the root. -/
@[expose] def star (ω : Marked d) (p : Node d → BitProb) (r : ℕ)
    (T : Fin ((ω []).1 * d) → Finset (Node d)) : Star Observation d (ω []).1 :=
  (fun i ↦ look (below ω i) (below p i) r (T i), signsAt ω)

theorem total_fiber (T : Finset (Node d)) (hT : T ∈ whole ω r) (h : 0 < dens ω p r T) :
    0 < total ω p r (fiber ω r (edge ω r T)) :=
  h.trans_le (single_le_sum (f := dens ω p r) (fun _ _ ↦ dens_nonneg _ _ _ _)
    (mem_filter.mpr ⟨hT, rfl⟩))

theorem look_glue
    (hZ : ∀ i : Fin ((ω []).1 * d),
      0 < total (below ω i) (below p i) r (whole (below ω i) r))
    (b : Bool) (T : Fin ((ω []).1 * d) → Finset (Node d))
    (hT : ∀ i, T i ∈ whole (below ω i) r) (h : 0 < dens ω p (r + 1) (glue b T)) :
    look ω p (r + 1) (glue b T) = output (star ω p r T) := by
  have hi (i) : 0 < dens (below ω i) (below p i) r (T i) := by
    refine lt_of_le_of_ne (dens_nonneg _ _ _ _) fun he ↦ h.ne' ?_
    rw [dens_glue, prod_eq_zero (mem_univ i) he.symm, mul_zero]
  have hf (i) := total_fiber (T i) (hT i) (hi i)
  have h0 : 0 < total ω p (r + 1) (whole ω (r + 1)) :=
    h.trans_le (single_le_sum (f := dens ω p (r + 1)) (fun _ _ ↦ dens_nonneg _ _ _ _)
      (glue_mem b hT))
  have h1 := total_fiber (glue b T) (glue_mem b hT) h
  rw [total_step factors_whole hZ] at h0
  rw [total_step (factors_fiber b) hf] at h1
  have n0 := (pos_of_mul_pos_right h0 (prod_nonneg fun i _ ↦ (hZ i).le)).ne'
  have n1 := (pos_of_mul_pos_right h1 (prod_nonneg fun i _ ↦ (hf i).le)).ne'
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · have he : posterior (table pre (star ω p r T)) (star ω p r T).2 =
        quot ω p (r + 1) (whole ω (r + 1)) := by
      rw [quot_step factors_whole hZ]
      exact ite_eq_right n0
    exact ((congrArg (fun x ↦ (clamp x : ℝ)) he).trans (clamp_mem (quot_mem _ _ _ _))).symm
  · have he : posterior (table post (star ω p r T)) (star ω p r T).2 =
        quot ω p (r + 1) (fiber ω (r + 1) (edge ω (r + 1) (glue b T))) := by
      rw [quot_step (factors_fiber b) hf]
      exact ite_eq_right n1
    exact ((congrArg (fun x ↦ (clamp x : ℝ)) he).trans (clamp_mem (quot_mem _ _ _ _))).symm

end

end

end Papers.arxiv_2611_05981.TreeGibbs
