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

public import Papers.arxiv_2611_05981.FlowScoreLaw

/-!
# Transferring the tree payoff to the planted Poisson formula
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset Augmentation LocalRepair Neighborhood TreeFlow SoftField CoreLaw
open ProbabilityTheory
open scoped Topology NNReal

variable {n k r : ℕ} {θ : ℝ} {α : ℝ≥0}

/-- The score looks only at active clauses, which already satisfy z. -/
theorem total_eq (r : ℕ) (θ : ℝ) (z : Assignment n) (A : Multiset (RandomClause n k)) :
    Escape.total (Reveal.score r θ) z A = ∑ o, Reveal.score r θ A z o := by
  refine sum_congr rfl fun o _ ↦ ?_
  have he : (Escape.alive A z).filter (Escape.active z) = A.filter (Escape.active z) := by
    rw [Escape.alive, Multiset.filter_filter]
    exact Multiset.filter_congr fun _ _ ↦ and_iff_left_of_imp fun ha ↦ card_pos.mp ha.1
  have hh : Reveal.readBall (r + 1) (Escape.alive A z) z o =
      Reveal.readBall (r + 1) A z o := by
    unfold Reveal.readBall
    rw [he]
  simp only [Reveal.score, hh]

theorem sum_mean (hk : 0 < k) (h : k ≤ n) (ht : θ ∈ Set.Icc (0 : ℝ) 1)
    (r : ℕ) (α : ℝ≥0) (z : Assignment n) :
    planted h α z (Escape.total (Reveal.score r θ) z) =
      ∑ o : Fin n, planted h α z
        (fun A ↦ Reveal.score r θ (A.filter (Escape.active z)) z o) := by
  let f (o : Fin n) (A : Multiset (RandomClause n k)) :=
    Reveal.score r θ (A.filter (Escape.active z)) z o
  have hf (o : Fin n) : Pay (f o) := fun _ ↦ (Reveal.score_marked ht).unit _ _ _
  have hw := plantWeight_nonneg hk h z
  have hw' := sum_plantWeight hk h z
  have hg := (Reveal.score_marked (L := r) (k := k) ht).bounds z
  have hu : Probe (Escape.total (Reveal.score (k := k) r θ) z) :=
    ⟨fun S ↦ (hg S).1, n, fun S ↦ (hg S).2⟩
  let p (c : RandomClause n k) := ((α * n : ℝ≥0) : ℝ) * plantWeight h z c
  have hp : Prob (weight p) :=
    cloud_prob (fun c ↦ mul_nonneg (NNReal.coe_nonneg _) (hw c)) (hasSum_fintype p).summable
  have hs (o : Fin n) (_ : o ∈ univ) :=
    hp.summable ((hf o).comp fun x ↦ bag x.2)
  change _ = ∑ o, planted h α z (f o)
  simp only [planted, poisson_cloud_real hw hw' hu,
    fun o ↦ poisson_cloud_real hw hw' (hf o).probe (α * n), avg]
  rw [← Summable.tsum_finsetSum hs]
  simp only [f, Escape.total, score_filter, mul_sum, p]

/-- Bound for one root from the exposure coupling. -/
theorem root_bound (h : Scale n k (limit k) (rate k α)) (z : Assignment n)
    (o : Fin n) (ht : θ ∈ Set.Icc (0 : ℝ) 1) (hr : r + 1 ≤ 2 * k + 4) :
    mean (active (k - 1)) k (rate k α) θ r ≤
      planted h.hkn α z (fun A ↦ Reveal.score r θ (A.filter (Escape.active z)) z o) +
        limit k * loss k + error k (r + 1) := by
  let f (A : Multiset (RandomClause n k)) := Reveal.score r θ A z o
  have hf : Pay f := fun _ ↦ (Reveal.score_marked ht).unit _ _ _
  have hg : Pay (fun x : Sample k (r + 1) ↦ average k θ (S := active (k - 1)) (r := r) x) :=
    fun _ ↦ average_unit ht k _
  rw [← (average_sum (active (k - 1)) h.pos ht k r).tsum_eq,
    thin_planted h.hk h.hkn α z o hf]
  refine h.root z o hf (limit_le hr) hg (mul_nonneg (Nat.cast_nonneg _) (loss_pos k).le) ?_
  intro L x hw hl he hx
  exact h.finish z hf he (hg x).2 fun _ ht' hd ↦ hx.score ⟨hw, hl⟩ ht ht' hd

/-- The expected total is at least three quarters of the nominal target. -/
theorem mean_bound (hk : 8 ≤ k) (h : Scale n k (limit k) (rate k α))
    (z : Assignment n) (ht : θ ∈ Set.Icc (0 : ℝ) 1) (hr : r + 1 ≤ 2 * k + 4)
    (hl : 4 * (1 / (k : ℝ)) ≤ log k ^ 10 / k)
    (ha : log k ^ 10 / k ≤ mean (active (k - 1)) k (rate k α) θ r) :
    3 / 4 * (log k ^ 10 / k) * n ≤ planted h.hkn α z (Escape.total (Reveal.score r θ) z) := by
  rw [sum_mean (by omega) h.hkn ht, show ∀ a : ℝ, a * n = ∑ _ : Fin n, a from
    fun a ↦ by simp [mul_comm]]
  refine sum_le_sum fun o _ ↦ ?_
  linarith only [ha, hl, total_error hk hr, root_bound h z o ht hr]

end

end

end Papers.arxiv_2611_05981.FlowScore
