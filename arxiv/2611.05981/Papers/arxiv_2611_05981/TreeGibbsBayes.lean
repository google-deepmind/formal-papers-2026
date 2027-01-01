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


public import Papers.arxiv_2611_05981.TreeGibbsStep

/-!
# Reweighting the boundary laws of the subtrees

For fixed tree and boundary weights, the law of the observation at depth `r + 1` is the image of
the product of the laws of the children, reweighted by the density of Definition 6.3.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Finset PoissonTree TreeUpdate Weak LocalLaw Ordinary GraphLaw Pinning

theorem sum_class {A B : Type} [DecidableEq B] {S : Finset A} (π : A → B) {F F' g : A → ℝ}
    (hg : ∀ T ∈ S, ∀ U ∈ S, π U = π T → g U = g T)
    (h : ∀ T ∈ S, ∑ U ∈ S with π U = π T, F U = ∑ U ∈ S with π U = π T, F' U) :
    ∑ T ∈ S, F T * g T = ∑ T ∈ S, F' T * g T := by
  have hm : ∀ T ∈ S, π T ∈ S.image π := fun _ ↦ mem_image_of_mem π
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hy
  have he (H : A → ℝ) : ∑ U ∈ S with π U = π T, H U * g U =
      (∑ U ∈ S with π U = π T, H U) * g T := by
    rw [sum_mul]
    exact sum_congr rfl fun U hU ↦ by
      rw [hg T hT U (mem_filter.mp hU).1 (mem_filter.mp hU).2]
  rw [he, he, h T hT]

variable {d : ℕ} {ω : Marked d} {p : Node d → BitProb} {r : ℕ}

theorem star_class {T U : Fin ((ω []).1 * d) → Finset (Node d)}
    (h : ∀ i, edge (below ω i) r (U i) = edge (below ω i) r (T i)) :
    star ω p r U = star ω p r T := by
  simp only [star, look, h]

theorem fiber_balance (T : Fin ((ω []).1 * d) → Finset (Node d)) :
    ∑ U ∈ Fintype.piFinset (fun i ↦ fiber (below ω i) r (edge (below ω i) r (T i))),
        ∑ b, dens ω p (r + 1) (glue b U) =
      ∑ U ∈ Fintype.piFinset (fun i ↦ fiber (below ω i) r (edge (below ω i) r (T i))),
        (∏ i, dens (below ω i) (below p i) r (U i)) * mass post (star ω p r U) := by
  have hr : ∀ U ∈ Fintype.piFinset
      (fun i ↦ fiber (below ω i) r (edge (below ω i) r (T i))),
      star ω p r U = star ω p r T := fun U hU ↦
    star_class fun i ↦ (mem_filter.mp (Fintype.mem_piFinset.mp hU i)).2
  by_cases h : ∀ i, 0 < total (below ω i) (below p i) r
      (fiber (below ω i) r (edge (below ω i) r (T i)))
  · rw [sum_comm, Fintype.sum_bool, side_sum h, side_sum h, ← mul_add, add_comm (weight true _ _)]
    refine Eq.trans ?_ (sum_congr rfl fun U hU ↦ by rw [hr U hU]).symm
    rw [← sum_mul, ← prod_univ_sum]
    rfl
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have h0 := le_antisymm (not_lt.mp hi) (total_nonneg _ _ _ _)
    have hz : ∀ U ∈ Fintype.piFinset
        (fun i ↦ fiber (below ω i) r (edge (below ω i) r (T i))),
        ∏ i, dens (below ω i) (below p i) r (U i) = 0 := fun U hU ↦
      prod_eq_zero (mem_univ i) ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ dens_nonneg _ _ _ _).mp h0
        _ (Fintype.mem_piFinset.mp hU i))
    rw [sum_eq_zero fun U hU ↦ sum_eq_zero fun b _ ↦ by rw [dens_glue, hz U hU, mul_zero],
      sum_eq_zero fun U hU ↦ by rw [hz U hU, zero_mul]]

/-- Definition 6.3 for a fixed tree and fixed boundary weights. -/
theorem reweight (hd : 0 < d) (hp : ∀ v, (p v : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (G : Observation → ℝ) :
    ∑ U ∈ whole ω (r + 1), dens ω p (r + 1) U / total ω p (r + 1) (whole ω (r + 1)) *
        G (look ω p (r + 1) U) =
      ∑ T ∈ Fintype.piFinset fun i ↦ whole (below ω i) r,
        (∏ i, dens (below ω i) (below p i) r (T i) /
          total (below ω i) (below p i) r (whole (below ω i) r)) *
        (mass post (star ω p r T) / mass pre (star ω p r T) * G (output (star ω p r T))) := by
  classical
  have hZ (i : Fin ((ω []).1 * d)) : 0 < total (below ω i) (below p i) r
      (whole (below ω i) r) := (interior hd (below ω i) (below p i) (fun v ↦ hp _) r).1
  set Z := total ω p (r + 1) (whole ω (r + 1)) with hZdef
  have hl : ∑ U ∈ whole ω (r + 1), dens ω p (r + 1) U / Z * G (look ω p (r + 1) U) =
      ∑ T ∈ Fintype.piFinset fun i ↦ whole (below ω i) r,
        (∑ b, dens ω p (r + 1) (glue b T)) * (G (output (star ω p r T)) / Z) := by
    rw [factors_whole.sum, sum_comm]
    refine sum_congr rfl fun T hT ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ ↦ ?_
    rcases (dens_nonneg ω p (r + 1) (glue b T)).eq_or_lt with h | h
    · rw [← h, zero_div, zero_mul, zero_mul]
    · rw [look_glue hZ b T (Fintype.mem_piFinset.mp hT) h]
      ring
  have hr : ∑ T ∈ Fintype.piFinset fun i ↦ whole (below ω i) r,
        (∏ i, dens (below ω i) (below p i) r (T i) /
          total (below ω i) (below p i) r (whole (below ω i) r)) *
        (mass post (star ω p r T) / mass pre (star ω p r T) * G (output (star ω p r T))) =
      ∑ T ∈ Fintype.piFinset fun i ↦ whole (below ω i) r,
        ((∏ i, dens (below ω i) (below p i) r (T i)) * mass post (star ω p r T)) *
          (G (output (star ω p r T)) / Z) := by
    refine sum_congr rfl fun T _ ↦ ?_
    have hz : Z = (∏ i, total (below ω i) (below p i) r (whole (below ω i) r)) *
      mass pre (star ω p r T) := total_step factors_whole hZ
    rw [hz, prod_div_distrib]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hl, hr]
  refine sum_class (fun T i ↦ edge (below ω i) r (T i)) (fun T _ U _ h ↦ ?_) fun T _ ↦ ?_
  · rw [star_class fun i ↦ congrFun h i]
  · have he : (Fintype.piFinset fun i ↦ whole (below ω i) r).filter
        (fun U ↦ (fun i ↦ edge (below ω i) r (U i)) = fun i ↦ edge (below ω i) r (T i)) =
        Fintype.piFinset fun i ↦ fiber (below ω i) r (edge (below ω i) r (T i)) := by
      ext U
      simp only [mem_filter, Fintype.mem_piFinset, fiber, funext_iff, forall_and]
    rw [he]
    exact fiber_balance T

end

end

end Papers.arxiv_2611_05981.TreeGibbs
