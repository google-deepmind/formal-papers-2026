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

public import Papers.arxiv_2611_05981.SquareDecay
public import Papers.arxiv_2611_05981.SquareMargin

/-!
# A common seed depth and uniform loss of boundary information
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary Filter

variable {k K : ℕ} {L a : ℝ}

/-- The lower bound on the expected conditional variance from Lemma 6.6. -/
@[expose] def seed (k : ℕ) := log k ^ 10 / k / 8

/-- The common depth does not depend on the density, tree cutoff or free depth. -/
@[expose] def level (k : ℕ) :=
  ⌊(2 * (depthConstant + 1) + 3) * log (log k) ^ (1 / 16 : ℝ)⌋₊

theorem level_le (hw : Width k a) :
    (level k : ℝ) ≤ (2 * (depthConstant + 1) + 3) * log (log k) ^ (1 / 16 : ℝ) := by
  have := depthConstant_pos
  unfold level
  rw [hw.root]
  have := hw.big.pos
  exact Nat.floor_le (by positivity)

theorem seed_le (hw : Width k a) (hk : log k ^ 2 ≤ (k : ℝ) / 1000)
    (hL : 0 < L) (hd : 0 < k - 1) (h : Precision (k - 1) L K)
    (hu : L ≤ log k + log (log k) + gammaStar - 1 / a) (t : ℕ) {i : ℕ} (hi : level k ≤ i) :
    seed k ≤ (Ordinary.boundary hd h.window.rate K t i).variance := by
  let P : Params := ⟨k - 1, L, a ^ 12, hd, hL⟩
  obtain ⟨r, θ, hθ, hr, hp, hs⟩ := select_depth (P := P) hw hk rfl rfl hu
  have hm : r + 1 ≤ level k := by
    apply Nat.le_floor
    simpa only [hw.root, Nat.cast_add, Nat.cast_one] using hr
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (hm.trans hi)
  rw [Nat.add_comm]
  exact (div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 8)).trans
    (h.seed t s r hθ hs)

theorem seed_large (hw : Width k a) : 16 * log k ≤ k * seed k := by
  have hl : 128 ≤ log k := by linarith only [hw.lge, hw.big.one]
  have hh := pow_le_pow_right₀ (by linarith only [hl] : 1 ≤ log k) (show 2 ≤ 10 by decide)
  rw [seed, ← mul_div_assoc, mul_div_cancel₀ _ hw.kpos.ne']
  linarith only [hh, mul_le_mul_of_nonneg_right hl hw.lpos.le]

/-- Lemma 6.6 and its contraction consequence for the finite approximating trees. -/
theorem tree_seed :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℝ, 0 < L →
      L ≤ log k + log (log k) + gammaStar - 1 / log (log k) ^ (1 / 16 : ℝ) →
      ∀ᶠ K : ℕ in atTop, ∀ t s : ℕ, ∀ (hd : 0 < k - 1) (hD : 0 ≤ rate (k - 1) L),
        let X := Ordinary.boundary hd hD K t (level k + s)
        seed k ≤ X.variance ∧ (X.test (fun a b ↦ |b - a|)) ^ 2 ≤ 2 * (1 / 2) ^ s := by
  have hsub : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_atTop.2 fun i ↦ (eventually_ge_atTop (i + 1)).mono fun _ hk ↦ by omega
  have ht (n : ℕ) := (isLittleO_pow_log_id_atTop (n := n)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 128, eventual_width, hsub.eventually eventual_precision,
    (ht 2).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 1000),
    (ht 10).eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with k hk hw hp h2 h10 L hL hu
  obtain ⟨a, hw⟩ := hw
  rw [hw.root] at hu
  change log k ^ 2 / k ≤ (1 : ℝ) / 1000 at h2
  change log k ^ 10 / k ≤ (1 : ℝ) at h10
  have hs : log k ^ 2 ≤ (k : ℝ) / 1000 := by linarith only [(div_le_iff₀ hw.kpos).mp h2]
  have hv : seed k ∈ Set.Icc (0 : ℝ) (1 / 6) := by
    have := hw.lpos
    exact ⟨by unfold seed; positivity, by unfold seed; linarith only [h10]⟩
  have hl : L ≤ k := by
    have hx : 1 ≤ log k := by linarith only [hw.lge, hw.big.one]
    linarith only [hu, hw.scale, hw.bound, gammaStar_lt_one, hx,
      one_div_pos.mpr hw.big.pos, hs, pow_le_pow_right₀ hx (show 1 ≤ 2 by decide)]
  have hh : L ∈ Set.Icc (0 : ℝ) (↑(k - 1 : ℕ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    exact ⟨hL.le, hl⟩
  filter_upwards [hp L hh] with K h t s hd hD X
  have hseed := fun i (hi : level k ≤ i) ↦ seed_le hw hs hL hd h hu t hi
  exact ⟨hseed _ (Nat.le_add_right _ _),
    (signal_gap X).trans (tree_decay h rfl hk hv (seed_large hw) hseed s)⟩

end

end

end Papers.arxiv_2611_05981.Square
