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


public import Papers.arxiv_2611_05981.TreeGibbs
public import Papers.arxiv_2611_05981.TreeGibbsShift
public import Papers.arxiv_2611_05981.LocalProduct

/-!
# Assignments as sets of true vertices

For the comparison of trees of different depths it is convenient to describe an assignment by
the set of vertices with value one. This removes the dependence of the assignment type on the
tree. The second half contains the finite product identity for the clauses at the root.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Finset PoissonTree TreeUpdate Weak LocalLaw Ordinary GraphLaw Pinning

variable {d : ℕ}

/-- The assignment with a given set of true vertices. -/
@[expose] def spins (ω : Marked d) (r : ℕ) (T : Finset (Node d)) : Spins ω r :=
  fun v ↦ decide (v.val ∈ T)

/-- All sets of vertices of the depth-`r` tree. -/
@[expose] def whole (ω : Marked d) (r : ℕ) := (ball ω r).powerset

theorem sum_spins {A : Type} [AddCommMonoid A] (ω : Marked d) (r : ℕ) (F : Spins ω r → A) :
    ∑ σ, F σ = ∑ T ∈ whole ω r, F (spins ω r T) := by
  symm
  refine sum_nbij' (spins ω r) (fun σ ↦ (univ.filter fun v ↦ σ v = true).map
    (Function.Embedding.subtype _)) (fun _ _ ↦ mem_univ _) (fun σ _ ↦ ?_) (fun T hT ↦ ?_)
    (fun σ _ ↦ ?_) (fun _ _ ↦ rfl)
  · refine mem_powerset.mpr fun v hv ↦ ?_
    obtain ⟨u, _, rfl⟩ := mem_map.mp hv
    exact u.property
  · ext v
    simp only [spins, decide_eq_true_eq, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.subtype_apply]
    exact ⟨fun ⟨u, hu, he⟩ ↦ he ▸ hu, fun hv ↦ ⟨⟨v, mem_powerset.mp hT hv⟩, hv, rfl⟩⟩
  · funext v
    simp [spins]

/-- Satisfaction in terms of the set of true vertices. -/
@[expose] def Good (ω : Marked d) (r : ℕ) (T : Finset (Node d)) : Prop :=
  ∀ v j, (v, j) ∈ clauses ω r → ∃ i, decide (scope v j i ∈ T) = (ω v).2 j i

open scoped Classical in
/-- Unnormalised weight in terms of the set of true vertices. -/
@[expose] def dens (ω : Marked d) (p : Node d → BitProb) (r : ℕ) (T : Finset (Node d)) : ℝ :=
  (if Good ω r T then 1 else 0) * ∏ u ∈ generation ω r, signed (p u) (decide (u ∈ T))

theorem dens_nonneg (ω : Marked d) (p : Node d → BitProb) (r : ℕ) (T : Finset (Node d)) :
    0 ≤ dens ω p r T :=
  mul_nonneg (by split <;> norm_num) (prod_nonneg fun _ _ ↦ signed_nonneg _ _)

theorem generation_subset (ω : Marked d) (r : ℕ) : generation ω r ⊆ ball ω r :=
  fun _ hv ↦ mem_ball.mpr ⟨(generation_depth hv).symm ▸ hv, (generation_depth hv).le⟩

theorem gibbsWeight_spins (ω : Marked d) (p : Node d → BitProb) (r : ℕ) (T : Finset (Node d)) :
    gibbsWeight ω p r (spins ω r T) = dens ω p r T := by
  classical
  have hs : Satisfies ω r (spins ω r T) ↔ Good ω r T :=
    ⟨fun h v j hv ↦ h (v, j) hv, fun h c hc ↦ h c.1 c.2 hc⟩
  unfold gibbsWeight dens
  congr 1
  · simp only [hs]
  · refine prod_bij (fun u _ ↦ u.val) (fun u hu ↦ (mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
    exact ⟨⟨u, generation_subset ω r hu⟩, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩

/-- Boundary configuration of a set of true vertices. -/
@[expose] def edge (ω : Marked d) (r : ℕ) (T : Finset (Node d)) := (generation ω r).filter (· ∈ T)

theorem edge_eq {ω : Marked d} {r : ℕ} {T U : Finset (Node d)} :
    edge ω r T = edge ω r U ↔ ∀ u ∈ generation ω r, u ∈ T ↔ u ∈ U := by
  simp only [edge, Finset.ext_iff, mem_filter, and_congr_right_iff]

theorem agree_spins {ω : Marked d} {r : ℕ} {T U : Finset (Node d)} :
    Agree ω r (spins ω r T) (spins ω r U) ↔ edge ω r T = edge ω r U := by
  rw [edge_eq]
  simp only [Agree, spins, decide_eq_decide]
  exact ⟨fun h u hu ↦ h ⟨u, generation_subset ω r hu⟩ hu, fun h u hu ↦ h u hu⟩

/-- Assignments with a prescribed boundary configuration. -/
@[expose] def fiber (ω : Marked d) (r : ℕ) (Y : Finset (Node d)) :=
  (whole ω r).filter fun T ↦ edge ω r T = Y

/-- Total weight of a set of assignments. -/
@[expose] def total (ω : Marked d) (p : Node d → BitProb) (r : ℕ)
    (B : Finset (Finset (Node d))) := ∑ T ∈ B, dens ω p r T

/-- Weighted fraction of the assignments in `B` with root value one. -/
@[expose] def quot (ω : Marked d) (p : Node d → BitProb) (r : ℕ)
    (B : Finset (Finset (Node d))) :=
  (∑ T ∈ B with [] ∈ T, dens ω p r T) / total ω p r B

theorem total_nonneg (ω : Marked d) (p : Node d → BitProb) (r : ℕ)
    (B : Finset (Finset (Node d))) : 0 ≤ total ω p r B :=
  sum_nonneg fun T _ ↦ dens_nonneg ω p r T

theorem quot_mem (ω : Marked d) (p : Node d → BitProb) (r : ℕ)
    (B : Finset (Finset (Node d))) : quot ω p r B ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sum_nonneg fun T _ ↦ dens_nonneg ω p r T) (total_nonneg ω p r B),
    div_le_one_of_le₀ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun T _ _ ↦ dens_nonneg ω p r T) (total_nonneg ω p r B)⟩

theorem partition_total (ω : Marked d) (p : Node d → BitProb) (r : ℕ) :
    partition ω p r = total ω p r (whole ω r) := by
  rw [partition, sum_spins, total]
  exact sum_congr rfl fun T _ ↦ gibbsWeight_spins ω p r T

section Gibbs

variable {ω : Marked d} {p : Node d → BitProb} {r : ℕ}

theorem gibbs_wt (h : partition ω p r ≠ 0) (σ : Spins ω r) :
    (gibbs ω p r).wt σ = gibbsWeight ω p r σ / partition ω p r := by
  rw [gibbs, dite_eq_right h]

theorem gibbs_pr (h : partition ω p r ≠ 0) (P : Spins ω r → Prop) (Q : Finset (Node d) → Prop)
    [DecidablePred Q] (he : ∀ T, P (spins ω r T) ↔ Q T) :
    (gibbs ω p r).pr P = (∑ T ∈ whole ω r with Q T, dens ω p r T) / partition ω p r := by
  classical
  rw [CoreLaw.Dist.pr, sum_filter, sum_spins, sum_filter, sum_div]
  refine sum_congr rfl fun T _ ↦ ?_
  simp only [he, gibbs_wt h, gibbsWeight_spins]
  split <;> simp

theorem marginal_quot (h : partition ω p r ≠ 0) :
    marginal ω p r = quot ω p r (whole ω r) := by
  rw [marginal, gibbs_pr h _ (fun T ↦ [] ∈ T) (fun T ↦ decide_eq_true_iff), quot,
    partition_total]

theorem conditional_quot (h : partition ω p r ≠ 0) (T : Finset (Node d)) :
    conditional ω p r (spins ω r T) = quot ω p r (fiber ω r (edge ω r T)) := by
  classical
  rw [conditional, gibbs_pr h _ (fun U ↦ [] ∈ U ∧ edge ω r U = edge ω r T)
      (fun U ↦ and_congr decide_eq_true_iff agree_spins),
    gibbs_pr h _ (fun U ↦ edge ω r U = edge ω r T) (fun U ↦ agree_spins),
    div_div_div_cancel_right₀ h, quot, total, fiber, filter_filter]
  simp only [and_comm]

end Gibbs

section Product

variable {N n : ℕ} {A : Type}

theorem bit_sum (B : Fin n → Finset A) (W : Fin n → A → ℝ) (ρ : A → Bool)
    (g : (Fin n → Bool) → ℝ) :
    ∑ T ∈ Fintype.piFinset B, g (fun i ↦ ρ (T i)) * ∏ i, W i (T i) =
      ∑ c : Fin n → Bool, g c * ∏ i, ∑ a ∈ B i with ρ a = c i, W i a := by
  classical
  rw [← sum_fiberwise (Fintype.piFinset B) (fun T i ↦ ρ (T i))]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [prod_univ_sum, mul_sum]
  refine sum_congr ?_ fun T hT ↦ ?_
  · ext T
    simp [funext_iff, forall_and]
  · have he : (fun i ↦ ρ (T i)) = c :=
      funext fun i ↦ (mem_filter.mp (Fintype.mem_piFinset.mp hT i)).2
    rw [he]

open scoped Classical in
theorem bit_weight (B : Fin (N * d) → Finset A) (W : Fin (N * d) → A → ℝ) (ρ : A → Bool)
    (hw : ∀ i a, 0 ≤ W i a) (hB : ∀ i, 0 < ∑ a ∈ B i, W i a) (s : Fin N → Signs d) (b : Bool) :
    ∑ T ∈ Fintype.piFinset B, (if accepts s b (fun i ↦ ρ (T i)) then 1 else 0) *
        ∏ i, W i (T i) =
      (∏ i, ∑ a ∈ B i, W i a) * weight b (rows N d ℝ fun i ↦
        (∑ a ∈ B i with ρ a = true, W i a) / ∑ a ∈ B i, W i a) s := by
  set q : Fin (N * d) → ℝ := fun i ↦
    (∑ a ∈ B i with ρ a = true, W i a) / ∑ a ∈ B i, W i a with hq
  have hm (i : Fin (N * d)) : q i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sum_nonneg fun _ _ ↦ hw _ _) (hB i).le, div_le_one_of_le₀
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ hw _ _) (hB i).le⟩
  have hc (i : Fin (N * d)) (c : Bool) :
      ∑ a ∈ B i with ρ a = c, W i a = (∑ a ∈ B i, W i a) * (coin (q i)).wt c := by
    rw [coin_wt (hm i)]
    have ht : ∑ a ∈ B i with ρ a = true, W i a = (∑ a ∈ B i, W i a) * q i := by
      rw [hq, mul_div_cancel₀ _ (hB i).ne']
    cases c with
    | true => simpa [signed] using ht
    | false =>
      have hs := sum_filter_add_sum_filter_not (B i) (fun a ↦ ρ a = true) (W i)
      simp only [Bool.not_eq_true] at hs
      simp only [signed, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, ← ht]
      linarith
  rw [bit_sum B W ρ fun c ↦ if accepts s b c then 1 else 0, ← accept_bits hm,
    CoreLaw.Dist.pr, sum_filter, mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [hc, prod_mul_distrib, independentBits, CoreLaw.draw]
  split <;> simp

end Product

end

end

end Papers.arxiv_2611_05981.TreeGibbs
