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

public import Papers.arxiv_2611_05981.BallLimitCompare

/-!
# Total variation convergence of any fixed marked forest
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {d r k : ℕ} {P : Policy d} {α C : ℝ} {rs : List ℕ}

/-- Aggregate error, including the total variation of the incident degree. -/
@[expose] def aggregate (h : ∀ N, Estimate P α C (pending d r rs N) k) (i : Index) :=
  combine d i (starError h i) + degreeGap d α i * C

theorem aggregate_nonneg (h : ∀ N, Estimate P α C (pending d r rs N) k)
    (hC : 0 ≤ C) (i : Index) : 0 ≤ aggregate h i :=
  add_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg (degree_pos _ _ _) (starError_nonneg h hC _ _))
    (mul_nonneg (gap_nonneg _ _ _) hC)

theorem aggregate_limit (h : ∀ N, Estimate P α C (pending d r rs N) k)
    (hα : 0 ≤ α) (hC : 0 ≤ C) : Tendsto (aggregate h) (density α) (𝓝 0) := by
  have ht : Tendsto (fun i ↦ combine d i (starError h i)) (density α) (𝓝 0) := by
    refine combine_limit d (b := 2 * C) (g := fun _ ↦ 0) (fun i N ↦ ?_)
      (starError_limit h hC) ?_
    · rw [abs_of_nonneg (starError_nonneg h hC i N)]
      exact min_le_left _ _
    simp only [mul_zero, sum_const_zero]
    exact tendsto_const_nhds
  have he := ht.add ((gap_limit d hα).mul_const C)
  rw [zero_mul, add_zero] at he
  exact he

/-- Insert the next positive-depth root before the remaining queue. -/
@[expose] def advanceRoot (h : ∀ N, Estimate P α C (pending d r rs N) k)
    (hα : 0 ≤ α) (hC : 0 ≤ C) : Estimate P α C ((r + 1) :: rs) k where
  err i := if i.1 = 0 then 2 * C else aggregate h (fewer 1 0 i)
  pos i := ite_nonneg (by positivity) (aggregate_nonneg _ hC _)
  small := by
    refine ((aggregate_limit h hα hC).comp (density_fewer α 1 0)).congr' ?_
    filter_upwards [(density_sites α).eventually (eventually_gt_atTop 0)] with i hi
    exact (ite_eq_right (Nat.ne_of_gt hi)).symm
  compare i I B f g hk hr hf hg he := by
    rcases i with ⟨_|n, m⟩
    · rw [ite_eq_left rfl]
      refine (abs_sub _ _).trans ((add_le_add (finite_bound P _ hf)
        (forest_contracts P (rate_nonneg d hα) _ hg)).trans_eq (two_mul _).symm)
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    exact comparison h hα hC (n, m) I B hk hr hf hg he

theorem prepend_all (P : Policy d) (hα : 0 ≤ α) (hC : 0 ≤ C) (r : ℕ) :
    ∀ (rs : List ℕ), (∀ k, Nonempty (Estimate P α C rs k)) →
      ∀ k, Nonempty (Estimate P α C (r :: rs) k) := by
  induction r with
  | zero =>
    intro rs h k
    exact ⟨terminal (h (k + 1)).some⟩
  | succ r ih =>
    intro rs h k
    have hh (l : ℕ) : ∀ k, Nonempty (Estimate P α C (List.replicate l r ++ rs) k) := by
      induction l with
      | zero => simpa using h
      | succ l hl =>
        rw [List.replicate_succ, List.cons_append]
        exact ih _ hl
    exact ⟨advanceRoot (fun N ↦ (hh (N * d) k).some) hα hC⟩

theorem available (P : Policy d) (hα : 0 ≤ α) (hC : 0 ≤ C) (rs : List ℕ) :
    ∀ k, Nonempty (Estimate P α C rs k) := by
  induction rs with
  | nil => exact fun k ↦ ⟨empty P α C k⟩
  | cons r rs ih => exact prepend_all P hα hC r rs ih

/-- Uniform total variation convergence, in the equivalent bounded-test formulation.
The test may depend on the size and the clause count. -/
theorem forest_limit (P : Policy d) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (rs : List ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in density α, ∀ (I : List (Vertex d i))
      (f : Graph d i → Assignment (size d i.1) → ℝ) (g : List (Tree d) → ℝ),
      I.length = rs.length → I.Nodup → Uniform C f → Bdd C g → Compatible rs I [] f g →
      |finite P i f - forest P (rate d α) rs g| < ε := by
  let e := (available P hα hC rs 0).some
  filter_upwards [e.small.eventually (gt_mem_nhds hε)] with i hi
  intro I f g hl hn hf hg he
  exact (e.compare i I [] f g rfl ⟨hl, by simpa⟩ hf hg he).trans_lt hi

end

end

end Papers.arxiv_2611_05981.BallLimit
