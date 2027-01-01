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

public import Papers.arxiv_2611_05981.NeighborhoodTag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-step comparison of the tree and finite clause laws
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ}
variable {ε : ℝ}

private theorem good_sum {A : Type} [Fintype A] {U : Finset A} {f : A → ℝ}
    {p a δ D : ℝ} (hp : 0 ≤ p) (ha : a ≤ 1) (hd : 0 ≤ δ)
    (hU : 1 - δ ≤ U.card / D) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i ∈ U, p / D * a ≤ f i) : p * (a - δ) ≤ ∑ i, f i := by
  by_cases h0 : 0 ≤ a
  · calc
      _ ≤ p * ((1 - δ) * a) := by
        exact mul_le_mul_of_nonneg_left (by nlinarith) hp
      _ ≤ p * (U.card / D * a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU h0) hp
      _ = ∑ _ ∈ U, p / D * a := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ U, f i := sum_le_sum h
      _ ≤ ∑ i, f i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ hf i
  · exact (mul_nonpos_of_nonneg_of_nonpos hp (by linarith)).trans
      (sum_nonneg fun i _ ↦ hf i)

/-- If each eligible row realizes the tree payoff up to ε, the expected
payoff loses at most one label budget and one length budget besides ε. -/
theorem Scale.compare (h : Scale n k b μ) (hv : v ∉ B) (hB : B ⊆ V) (hV : V.card ≤ b)
    {g : Signs k → ℝ} (hg : Pay g) {f : Cloud (Item k z v) → ℝ} (hf : Pay f)
    (he : 0 ≤ ε) (hstep : ∀ (s : Signs k), s.1 < k ^ 4 →
      ∀ d : Fin s.1 → RowClause k z v, RowClean z v V d → g s ≤ f (tag s d) + ε) :
    avg (weight (fun _ ↦ μ)) g ≤ avg (weight (entry μ B)) f + ε + 2 * loss k := by
  let p := weight (fun _ : ↥(active (k - 1)) ↦ μ)
  have hp : Prob p := cloud_prob (fun _ ↦ h.pos) (hasSum_fintype _).summable
  obtain ⟨t, ht, hx⟩ := h.length_sum
  have hb := tag_sum h.pos B hf
  have hc := (hb.add (hp.total.mul_right (ε + loss k))).add hx
  rw [one_mul] at hc
  refine le_trans (hasSum_le ?_ (hp.summable hg).hasSum hc) (by linarith only [ht])
  intro s
  let F (d : Fin s.1 → RowClause k z v) := weight (entry μ B) (tag s d) * f (tag s d)
  have hF (d) : 0 ≤ F d :=
    mul_nonneg (weight_nonneg (entry_nn h.pos B) _) (hf _).1
  change p s * g s ≤ (∑ d, F d) + p s * (ε + loss k) + p s * exp (s.1 - (k : ℝ) ^ 4)
  by_cases hj : s.1 < k ^ 4
  · have hu := h.clean z v V s.1 hV hj
    have hm : p s * (g s - ε - loss k) ≤ ∑ d, F d := by
      refine good_sum (hp.pos s) (sub_le_self _ he |>.trans (hg s).2)
        (loss_pos k).le hu hF ?_
      intro d hd
      have hd' := (mem_filter.mp hd).2
      refine le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (hstep s hj d hd'))
        (div_nonneg (hp.pos s) (by positivity))) ?_
      exact mul_le_mul_of_nonneg_right (h.tag_weight hv hB s hd') (hf _).1
    linarith only [hm, mul_nonneg (hp.pos s) (exp_pos (s.1 - (k : ℝ) ^ 4)).le]
  · have hu : (k : ℝ) ^ 4 ≤ s.1 := by exact_mod_cast le_of_not_gt hj
    refine le_add_of_nonneg_of_le ?_ (mul_le_mul_of_nonneg_left
      ((hg s).2.trans (one_le_exp_iff.mpr (sub_nonneg.mpr hu))) (hp.pos s))
    exact add_nonneg (sum_nonneg fun d _ ↦ hF d)
      (mul_nonneg (hp.pos s) (add_nonneg he (loss_pos _).le))

end

end

end Papers.arxiv_2611_05981.Neighborhood
