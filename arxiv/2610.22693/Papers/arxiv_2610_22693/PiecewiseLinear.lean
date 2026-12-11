/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.TwoLayer

/-!
# Piecewise-linear interpolation (arXiv:2610.22693v1, Proposition 4.1)

ReLU networks of width `O(N)` and depth `O(L)` with polynomially bounded parameters realize
continuous piecewise-linear interpolants through `N²L` knots. The proof splits the knots into
blocks of `N²`, realizes each block by Lemma B.1 (`TwoLayer.lean`), and chains the blocks.

## Differences from the paper's proof

* Proposition 4.1: short blocks are padded by appending knots at spacing `1/(2N²)` to the right
  of the block (input rescaled into `[0, 1/2]`) instead of subdividing a knot interval, so
  `δ = 1/(2N² (NL)^{2p})` and `A = 128 N⁵ (NL)^{5p}`. Blocks are chained by Lemma A.1 (ii) (an
  identity layer) instead of merging layers: `3K - 1` layers per block; the depth bound holds.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22693

/-! ### Auxiliary facts for Proposition 4.1 -/

private lemma interp_abs_le {M : ℕ} {x y : ℕ → ℝ} {f : ℝ → ℝ} {Q : ℝ} (hM : 1 ≤ M)
    (hx : SIncr M x) (hf : IsCPwLInterp M x y f) (hy : ∀ i, 1 ≤ i → i ≤ M → |y i| ≤ Q)
    (t : ℝ) : |f t| ≤ Q := by
  rcases cover x hM t with h | h | ⟨i, hi, him, hit⟩
  · rw [hf.left t h]; exact hy 1 le_rfl hM
  · rw [hf.right t h]; exact hy M hM le_rfl
  · rw [hf.piece i hi him t hit]
    have hd : 0 < x (i + 1) - x i := sub_pos.2 (hx i hi him)
    set l := (t - x i) / (x (i + 1) - x i) with hl
    have hl0 : 0 ≤ l := div_nonneg (by linarith [hit.1]) hd.le
    have hl1 : l ≤ 1 := (div_le_one hd).2 (by linarith [hit.2])
    rw [div_mul_eq_mul_div, mul_div_assoc, ← hl]
    have h1 := abs_le.1 (hy i hi him.le)
    have h2 := abs_le.1 (hy (i + 1) (by omega) him)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hl0 (sub_nonneg.2 (h2.1)),
      mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 h1.1), mul_nonneg hl0 (sub_nonneg.2 h2.2),
      mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 h1.2)]

private lemma interp_scale {M : ℕ} {x y : ℕ → ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IsCPwLInterp M x y f) :
    IsCPwLInterp M (fun i ↦ c * x i) y (fun u ↦ f (u / c)) := by
  refine ⟨fun t ht ↦ hf.left _ ?_, fun t ht ↦ hf.right _ ?_, fun i hi him t ht ↦ ?_⟩
  · rw [div_le_iff₀ hc]; linarith
  · rw [le_div_iff₀ hc]; linarith
  · have ht' : t / c ∈ Set.Icc (x i) (x (i + 1)) :=
      ⟨by rw [le_div_iff₀ hc]; linarith [ht.1], by rw [div_le_iff₀ hc]; linarith [ht.2]⟩
    rw [hf.piece i hi him _ ht']
    rcases eq_or_ne (x (i + 1) - x i) 0 with h | h
    · rw [h, show c * x (i + 1) - c * x i = c * (x (i + 1) - x i) by ring, h]; simp
    · rw [show c * x (i + 1) - c * x i = c * (x (i + 1) - x i) by ring]
      field_simp

private lemma clip_telescope (f : ℝ → ℝ) (t : ℕ → ℝ) (ht : Monotone t) (u : ℝ) (K : ℕ) :
    ∑ ℓ ∈ Finset.range K, (f (clip (t ℓ) (t (ℓ + 1)) u) - f (t ℓ)) =
      f (clip (t 0) (t K) u) - f (t 0) := by
  induction K with
  | zero => simp [clip]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h0K : t 0 ≤ t K := ht (Nat.zero_le K)
    have hKK : t K ≤ t (K + 1) := ht (Nat.le_succ K)
    rcases le_total u (t K) with hu | hu
    · have e1 : clip (t K) (t (K + 1)) u = t K := by
        simp only [clip]; rw [max_eq_right hu, min_eq_left hKK]
      have e2 : clip (t 0) (t K) u = clip (t 0) (t (K + 1)) u := by
        simp only [clip]
        rw [min_eq_left (max_le hu h0K), min_eq_left (max_le (hu.trans hKK) (h0K.trans hKK))]
      rw [e1, e2]; ring
    · have e1 : clip (t 0) (t K) u = t K := by
        simp only [clip]; rw [max_eq_left (h0K.trans hu), min_eq_right hu]
      have e2 : clip (t K) (t (K + 1)) u = clip (t 0) (t (K + 1)) u := by
        simp only [clip]; rw [max_eq_left hu, max_eq_left (h0K.trans hu)]
      rw [e1, e2]; ring

private lemma interp_clip {M : ℕ} {x y : ℕ → ℝ} {f : ℝ → ℝ} (hM : 1 ≤ M) (hx : SIncr M x)
    (hf : IsCPwLInterp M x y f) (u : ℝ) : f (clip (x 1) (x M) u) = f u := by
  have h1M := hx.le le_rfl hM le_rfl
  simp only [clip]
  rcases le_total u (x 1) with hu | hu
  · rw [max_eq_right hu, min_eq_left h1M, hf.left _ hu, hf.left _ le_rfl]
  · rw [max_eq_left hu]
    rcases le_total u (x M) with hu' | hu'
    · rw [min_eq_left hu']
    · rw [min_eq_right hu', hf.right _ hu', hf.right _ le_rfl]

private lemma clip_of_mem {lo hi t : ℝ} (h1 : lo ≤ t) (h2 : t ≤ hi) : clip lo hi t = t := by
  simp only [clip]; rw [max_eq_left h1, min_eq_left h2]

private lemma clip_of_le {lo hi t : ℝ} (hlh : lo ≤ hi) (h : t ≤ lo) : clip lo hi t = lo := by
  simp only [clip]; rw [max_eq_right h, min_eq_left hlh]

private lemma clip_of_ge {lo hi t : ℝ} (hlh : lo ≤ hi) (h : hi ≤ t) : clip lo hi t = hi := by
  simp only [clip]; rw [max_eq_left (hlh.trans h), min_eq_right h]

/-- Knots of a padded block: `x_a, …, x_b` followed by `x_b + ε, x_b + 2ε, …`. -/
private def padKnots (x : ℕ → ℝ) (a b : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  if k ≤ b - a + 1 then x (a + k - 1) else x b + ((k - (b - a + 1) : ℕ) : ℝ) * ε

private lemma padKnots_of_le {x : ℕ → ℝ} {a b : ℕ} {ε : ℝ} {k : ℕ} (hkm : k ≤ b - a + 1) :
    padKnots x a b ε k = x (a + k - 1) := by
  rw [padKnots, ite_eq_left hkm]

private lemma padKnots_of_ge {x : ℕ → ℝ} {a b : ℕ} {ε : ℝ} (hab : a ≤ b) {k : ℕ}
    (hk : b - a + 1 ≤ k) : padKnots x a b ε k = x b + ((k - (b - a + 1) : ℕ) : ℝ) * ε := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · rw [padKnots_of_le le_rfl, show a + (b - a + 1) - 1 = b by omega]; simp
  · rw [padKnots, ite_eq_right (by omega)]

/-- The block increment `(f(clip_{[x_a, x_b]} u) - f(x_a)) / A`. -/
private def blk (f : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) (A u : ℝ) : ℝ :=
  (f (clip (x a) (x b) u) - f (x a)) / A

private lemma padKnots_gap {x : ℕ → ℝ} {a b : ℕ} {ε : ℝ} (hab : a ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1 ≤ b - a + 1 → padKnots x a b ε (k + 1) - padKnots x a b ε k =
      x (a + k - 1 + 1) - x (a + k - 1)) ∧
    (b - a + 1 ≤ k → padKnots x a b ε (k + 1) - padKnots x a b ε k = ε) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [padKnots_of_le h, padKnots_of_le (by omega), show a + (k + 1) - 1 = a + k - 1 + 1 by omega]
  · rw [padKnots_of_ge hab (by omega), padKnots_of_ge hab h,
      show k + 1 - (b - a + 1) = (k - (b - a + 1)) + 1 by omega]
    push_cast; ring

private lemma blk_isInterp {M n : ℕ} {x y : ℕ → ℝ} {f : ℝ → ℝ} (hx : SIncr M x)
    (hf : IsCPwLInterp M x y f) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbM : b ≤ M)
    (hn : b - a + 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    SIncr n (padKnots x a b ε) ∧ IsCPwLInterp n (padKnots x a b ε)
      (fun k ↦ blk f x a b A (padKnots x a b ε k)) (blk f x a b A) := by
  have hxab : x a ≤ x b := hx.le ha hab hbM
  have hsincr : SIncr n (padKnots x a b ε) := by
    intro k hk hkn
    obtain ⟨g1, g2⟩ := padKnots_gap (x := x) (ε := ε) hab hk
    rcases le_or_gt (k + 1) (b - a + 1) with h | h
    · have := g1 h
      have := hx (a + k - 1) (by omega) (by omega)
      linarith
    · have := g2 (by omega); linarith
  have hge : ∀ k, b - a + 1 ≤ k → x b ≤ padKnots x a b ε k := fun k hk ↦ by
    rw [padKnots_of_ge hab hk]
    have : (0 : ℝ) ≤ ((k - (b - a + 1) : ℕ) : ℝ) * ε := by positivity
    linarith
  have h1 : padKnots x a b ε 1 = x a := by rw [padKnots_of_le (by omega)]; congr 1
  refine ⟨hsincr, isInterp_of_affOn hsincr (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun k hk hkn ↦ ?_)⟩
  · rw [h1] at ht ⊢
    simp only [blk]
    rw [clip_of_le hxab ht, clip_of_le hxab le_rfl]
  · have hb := (hge n hn).trans ht
    simp only [blk]
    rw [clip_of_ge hxab hb, clip_of_ge hxab (hge n hn)]
  · rcases le_or_gt (k + 1) (b - a + 1) with h | h
    · have hl : padKnots x a b ε k = x (a + k - 1) := padKnots_of_le (by omega)
      have hr : padKnots x a b ε (k + 1) = x (a + k - 1 + 1) := by
        rw [padKnots_of_le h]; congr 1; omega
      rw [hl, hr]
      have hA := interp_affOn hx hf (i := a + k - 1) (by omega) (by omega)
      have hlo : x a ≤ x (a + k - 1) := hx.le ha (by omega) (by omega)
      have hhi : x (a + k - 1 + 1) ≤ x b := hx.le (by omega) (by omega) hbM
      refine ⟨_, ((hA.sub (affOn_const (f (x a)) _ _)).const_mul A⁻¹).congr
        (hx.le (by omega) (by omega) (by omega)) fun t ht ↦ ?_⟩
      simp only [blk]
      rw [clip_of_mem (hlo.trans ht.1) (ht.2.trans hhi), div_eq_inv_mul]
    · refine ⟨0, (affOn_const (blk f x a b A (padKnots x a b ε k)) _ _).congr
        (hsincr k hk hkn).le fun t ht ↦ ?_⟩
      have hb := (hge k (by omega)).trans ht.1
      simp only [blk]
      rw [clip_of_ge hxab hb, clip_of_ge hxab (hge k (by omega))]

private lemma blk_twoLayerRep {N M : ℕ} (hN : 2 ≤ N) {x y : ℕ → ℝ} {f : ℝ → ℝ} {Q : ℝ}
    (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hx0 : 0 ≤ x 1) (hxM : x M ≤ 1 / 2)
    (hgap : ∀ i, 1 ≤ i → i < M → 1 / (2 * Q ^ 2) ≤ x (i + 1) - x i)
    (hy : ∀ i, 1 ≤ i → i ≤ M → |y i| ≤ Q) (hf : IsCPwLInterp M x y f)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbM : b ≤ M) (hn : b - a + 1 ≤ N ^ 2) :
    TwoLayerRep (3 * N - 1) (2 * N - 2) 1 (blk f x a b (128 * N ^ 5 * Q ^ 5)) := by
  set A : ℝ := 128 * N ^ 5 * Q ^ 5 with hA
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ0 : 0 < Q := by linarith
  have hA0 : 0 < A := by positivity
  set ε : ℝ := 1 / (2 * N ^ 2) with hε
  set δ : ℝ := 1 / (2 * N ^ 2 * Q ^ 2) with hδ
  have hε0 : 0 < ε := by positivity
  have hδ0 : 0 < δ := by positivity
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have hN2 : (4 : ℝ) ≤ N ^ 2 := by nlinarith
  have hδε : δ ≤ ε := by rw [hδ, hε]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hδγ : δ ≤ 1 / (2 * Q ^ 2) := by
    rw [hδ]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hx : SIncr M x := fun i hi him ↦ by
    have := hgap i hi him
    have : 0 < 1 / (2 * Q ^ 2) := by positivity
    linarith
  obtain ⟨hs, hI⟩ := blk_isInterp hx hf ha hab hbM hn hε0 A
  have H : C1Hyp N (2 * Q / A) δ (padKnots x a b ε)
      (fun k ↦ blk f x a b A (padKnots x a b ε k)) (blk f x a b A) := by
    refine ⟨hN, by positivity, hδ0, ?_, ?_, fun k hk hkn ↦ ?_, fun k _ _ ↦ ?_, hI⟩
    · rw [padKnots_of_le (by omega), show a + 1 - 1 = a by omega]
      exact hx0.trans (hx.le le_rfl ha (hab.trans hbM))
    · rw [padKnots_of_ge hab hn]
      have hb : x b ≤ 1 / 2 := (hx.le (ha.trans hab) hbM le_rfl).trans hxM
      have hc : ((N ^ 2 - (b - a + 1) : ℕ) : ℝ) ≤ N ^ 2 := by exact_mod_cast Nat.sub_le _ _
      have : ((N ^ 2 - (b - a + 1) : ℕ) : ℝ) * ε ≤ N ^ 2 * ε := mul_le_mul_of_nonneg_right hc hε0.le
      have : (N : ℝ) ^ 2 * ε = 1 / 2 := by rw [hε]; field_simp
      linarith
    · obtain ⟨g1, g2⟩ := padKnots_gap (x := x) (ε := ε) hab hk
      rcases le_or_gt (k + 1) (b - a + 1) with h | h
      · rw [g1 h]; exact hδγ.trans (hgap _ (by omega) (by omega))
      · rw [g2 (by omega)]; exact hδε
    · simp only [blk]
      rw [abs_div, abs_of_pos hA0]
      apply div_le_div_of_nonneg_right _ hA0.le
      have h1 := interp_abs_le hM hx hf hy (clip (x a) (x b) (padKnots x a b ε k))
      have h2 := interp_abs_le hM hx hf hy (x a)
      have := abs_sub (f (clip (x a) (x b) (padKnots x a b ε k))) (f (x a))
      linarith
  have key := H.twoLayerRep
  have h16 : 16 * (N : ℝ) * (2 * Q / A) / δ ^ 2 = 1 := by rw [hA, hδ]; field_simp; ring
  rwa [h16, max_self] at key

/-! ### Stacking blocks (proof of Proposition 4.1) -/

private lemma fin_one_fun (v : Fin 1 → ℝ) : v = fun _ ↦ v 0 := by
  funext i; rw [Fin.fin_one_eq_zero i]

/-- First stage of `chain_net`: `t ↦ (σ(c t), κ + f(c t))`. -/
private lemma chain_first {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ}
    (hf : TwoLayerRep (3 * N - 1) (2 * N - 2) 1 f) {c κ : ℝ} (hc : |c| ≤ 1) (hκ : |κ| ≤ 1) :
    ∃ φ ∈ fnnClass 1 2 (4 * N) 2 1, ∀ t,
      φ (fun _ ↦ t) 0 = Real.relu (c * t) ∧ φ (fun _ ↦ t) 1 = κ + f (c * t) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  obtain ⟨D, h1, h2, hB, hv, hD⟩ := hf.net h01 (0 : Fin 1) (1 : Fin 2) hc
  let E : Net2 1 2 := D.add ((carryX 0 0 c).add (constNet 1 κ))
  have hE : ∀ z i, E.eval z i = (if i = 1 then f (c * z 0) else 0) +
      ((if i = 0 then Real.relu (c * z 0) else 0) + (if i = 1 then κ else 0)) := by
    intro z i
    simp only [E, Net2.eval_add, Pi.add_apply, hD, carryX_eval, constNet_eval]
  refine ⟨E.eval, E.mem_fnnClass (by simp only [E, Net2.add, carryX, constNet]; omega)
    (by simp only [E, Net2.add, carryX, constNet]; omega)
    (Net2.bdd_add h01 hB (Net2.bdd_add h01 (carryX_bdd 0 0 le_rfl hc)
      (constNet_bdd 1 h01 hκ) fun i ↦ ?_) fun i ↦ ?_), fun t ↦ ?_⟩
  · simp only [carryX, constNet, zero_add]; split_ifs <;> simp [hκ]
  · simp only [hv, Net2.add, carryX, constNet, Pi.add_apply, Pi.zero_apply, zero_add]
    split_ifs <;> simp [hκ]
  · constructor <;> simp [hE, add_comm]

/-- Middle stage of `chain_net`: `(z₀, z₁) ↦ (σ(z₀), f(z₀) + z₁)`. -/
private lemma chain_step {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ}
    (hf : TwoLayerRep (3 * N - 1) (2 * N - 2) 1 f) :
    ∃ g ∈ fnnClass 2 2 (4 * N) 2 1, ∀ z, g z 0 = Real.relu (z 0) ∧ g z 1 = f (z 0) + z 1 := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  obtain ⟨D, h1, h2, hB, hv, hD⟩ := hf.net h01 (0 : Fin 2) (1 : Fin 2) (c := 1) (by simp)
  let E : Net2 2 2 := D.add ((carryX 0 0 1).add (carryS 1 1))
  have hE : ∀ z i, E.eval z i = (if i = 1 then f (1 * z 0) else 0) +
      ((if i = 0 then Real.relu (1 * z 0) else 0) + (if i = 1 then z 1 else 0)) := by
    intro z i
    simp only [E, Net2.eval_add, Pi.add_apply, hD, carryX_eval, carryS_eval]
  refine ⟨E.eval, E.mem_fnnClass (by simp only [E, Net2.add, carryX, carryS]; omega)
    (by simp only [E, Net2.add, carryX, carryS]; omega)
    (Net2.bdd_add h01 hB (Net2.bdd_add h01 (carryX_bdd 0 0 le_rfl (by simp))
      (carryS_bdd 1 1 le_rfl) fun i ↦ by simp [carryX, carryS])
      fun i ↦ by simp [hv, Net2.add, carryX, carryS]), fun z ↦ ?_⟩
  constructor <;> simp [hE]

/-- Last stage of `chain_net`: `(z₀, z₁) ↦ f(z₀) + z₁`. -/
private lemma chain_last {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ}
    (hf : TwoLayerRep (3 * N - 1) (2 * N - 2) 1 f) :
    ∃ g ∈ fnnClass 2 1 (4 * N) 2 1, ∀ z, g z 0 = f (z 0) + z 1 := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  obtain ⟨D, h1, h2, hB, hv, hD⟩ := hf.net h01 (0 : Fin 2) (0 : Fin 1) (c := 1) (by simp)
  let E : Net2 2 1 := D.add (carryS 1 0)
  refine ⟨E.eval, E.mem_fnnClass (by simp only [E, Net2.add, carryS]; omega)
    (by simp only [E, Net2.add, carryS]; omega)
    (Net2.bdd_add h01 hB (carryS_bdd 1 0 le_rfl) fun i ↦ by simp [hv, carryS]), fun z ↦ ?_⟩
  simp [E, Net2.eval_add, hD, carryS_eval]

private lemma chain_net {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (F : ℕ → ℝ → ℝ)
    (hF : ∀ ℓ < K, TwoLayerRep (3 * N - 1) (2 * N - 2) 1 (F ℓ))
    (hFσ : ∀ ℓ < K, ∀ u, F ℓ (Real.relu u) = F ℓ u) {c κ : ℝ} (hc : |c| ≤ 1) (hκ : |κ| ≤ 1) :
    ∃ φ ∈ fnnClass 1 1 (4 * N) (3 * K - 1) 1,
      ∀ t, φ (fun _ ↦ t) 0 = κ + ∑ ℓ ∈ Finset.range K, F ℓ (c * t) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  -- prefixes `t ↦ (σ(c t), κ + ∑_{ℓ < j} F ℓ (c t))`
  have hpre : ∀ j, 1 ≤ j → j < K → ∃ φ ∈ fnnClass 1 2 (4 * N) (3 * j - 1) 1, ∀ t,
      φ (fun _ ↦ t) 0 = Real.relu (c * t) ∧
        φ (fun _ ↦ t) 1 = κ + ∑ ℓ ∈ Finset.range j, F ℓ (c * t) := by
    intro j hj hjK
    induction j, hj using Nat.le_induction with
    | base =>
      obtain ⟨φ, hφ, ht⟩ := chain_first hN (hF 0 (by omega)) hc hκ
      exact ⟨φ, hφ, fun t ↦ by simpa only [Finset.range_one, Finset.sum_singleton] using ht t⟩
    | succ j hj ih =>
      obtain ⟨φ, hφ, hφt⟩ := ih (by omega)
      obtain ⟨g, hg, hgt⟩ := chain_step hN (hF j (by omega))
      have hc : g ∘ φ ∈ fnnClass 1 2 (4 * N) (3 * (j + 1) - 1) 1 := by
        have := fnnClass_comp le_rfl le_rfl hφ hg
        rw [show 3 * j - 1 + 2 + 1 = 3 * (j + 1) - 1 by omega, max_self] at this
        exact fnnClass_mono_WB (by omega) (max_self (1 : ℝ)).le this
      refine ⟨_, hc, fun t ↦ ?_⟩
      obtain ⟨ht0, ht1⟩ := hφt t
      obtain ⟨hg0, hg1⟩ := hgt (φ (fun _ ↦ t))
      rw [Function.comp_apply, hg0, hg1, ht0, ht1,
        Real.relu_of_nonneg (Real.relu_nonneg _), hFσ j (by omega), Finset.sum_range_succ]
      exact ⟨rfl, by ring⟩
  rcases eq_or_lt_of_le hK with rfl | hK2
  · obtain ⟨D, h1, h2, hB, hv, hD⟩ := (hF 0 (by omega)).net h01 (0 : Fin 1) (0 : Fin 1) hc
    let E : Net2 1 1 := D.add (constNet 0 κ)
    refine ⟨E.eval, E.mem_fnnClass (by simp only [E, Net2.add, constNet]; omega)
      (by simp only [E, Net2.add, constNet]; omega)
      (Net2.bdd_add h01 hB (constNet_bdd 0 h01 hκ) fun i ↦ ?_), fun t ↦ ?_⟩
    · simp only [hv, constNet, Pi.zero_apply, zero_add]
      split_ifs <;> simp [hκ]
    · simp only [E, Net2.eval_add, Pi.add_apply, hD, constNet_eval]
      simp only [↓reduceIte, Finset.range_one, Finset.sum_singleton]; ring
  · obtain ⟨φ, hφ, hφt⟩ := hpre (K - 1) (by omega) (by omega)
    obtain ⟨g, hg, hgt⟩ := chain_last hN (hF (K - 1) (by omega))
    have hc : g ∘ φ ∈ fnnClass 1 1 (4 * N) (3 * K - 1) 1 := by
      have := fnnClass_comp le_rfl le_rfl hφ hg
      rw [show 3 * (K - 1) - 1 + 2 + 1 = 3 * K - 1 by omega, max_self] at this
      exact fnnClass_mono_WB (by omega) (max_self (1 : ℝ)).le this
    refine ⟨_, hc, fun t ↦ ?_⟩
    obtain ⟨ht0, ht1⟩ := hφt t
    rw [Function.comp_apply, hgt, ht0, ht1, show K = K - 1 + 1 by omega, Finset.sum_range_succ,
      Nat.add_sub_cancel, hFσ (K - 1) (by omega)]
    ring

private lemma logb_amp_le {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) {p : ℝ} (hp : 0 < p) :
    ⌈Real.logb N (128 * N ^ 5 * (((N * L : ℕ) : ℝ) ^ p) ^ 5)⌉₊ ≤ 12 + ⌈5 * p⌉₊ * L := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set P : ℝ := ((N * L : ℕ) : ℝ) with hP
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hPle : P ≤ (N : ℝ) ^ L := by rw [hP]; exact_mod_cast Nat.mul_le_pow (by omega) L
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by linarith) (by positivity)]
  push_cast
  rw [Real.rpow_add hN0, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : 128 * (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 12 := by
    rw [show (N : ℝ) ^ 12 = N ^ 7 * N ^ 5 by ring]
    gcongr; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hNr 7]
  have h2 : (P ^ p) ^ 5 ≤ (N : ℝ) ^ ((⌈5 * p⌉₊ : ℝ) * L) := by
    rw [← Real.rpow_mul_natCast hP0 p 5]
    calc P ^ (p * (5 : ℕ)) ≤ ((N : ℝ) ^ L) ^ (p * (5 : ℕ)) :=
          Real.rpow_le_rpow hP0 hPle (by positivity)
      _ = (N : ℝ) ^ ((L : ℝ) * (p * (5 : ℕ))) := (Real.rpow_natCast_mul hN0.le L _).symm
      _ ≤ (N : ℝ) ^ ((⌈5 * p⌉₊ : ℝ) * L) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        have := Nat.le_ceil (5 * p)
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
        push_cast
        nlinarith
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- Rescaling the knots of Proposition 4.1 to `[0, 1/2]`. -/
private lemma cpwl_rescale {M : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) {x y : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : IsCPwLInterp M x y g) (hx0 : 0 ≤ x 1) (hxM : x M ≤ Q)
    (hgap' : ∀ i, 1 ≤ i → i < M → Q⁻¹ ≤ x (i + 1) - x i) :
    ∃ (c : ℝ) (x' : ℕ → ℝ) (f' : ℝ → ℝ), 0 < c ∧ |c| ≤ 1 ∧ IsCPwLInterp M x' y f' ∧
      (∀ t, g t = f' (c * t)) ∧ 0 ≤ x' 1 ∧ x' M ≤ 1 / 2 ∧
      ∀ i, 1 ≤ i → i < M → 1 / (2 * Q ^ 2) ≤ x' (i + 1) - x' i := by
  set S : ℝ := max 1 (x M) with hS
  have hS1 : 1 ≤ S := le_max_left _ _
  have hSQ : S ≤ Q := max_le hQ hxM
  set c : ℝ := 1 / (2 * S) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : |c| ≤ 1 := by rw [abs_of_pos hc0, hc, div_le_one (by positivity)]; linarith
  set x' : ℕ → ℝ := fun i ↦ c * x i with hx'
  set f' : ℝ → ℝ := fun u ↦ g (u / c) with hf'
  have hf'I : IsCPwLInterp M x' y f' := interp_scale hc0 hg
  have hgf : ∀ t, g t = f' (c * t) := fun t ↦ by simp only [hf']; congr 1; field_simp
  have hx'0 : 0 ≤ x' 1 := mul_nonneg hc0.le hx0
  have hx'M : x' M ≤ 1 / 2 := by
    simp only [hx', hc]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have := le_max_right 1 (x M); linarith
  have hx'gap : ∀ i, 1 ≤ i → i < M → 1 / (2 * Q ^ 2) ≤ x' (i + 1) - x' i := by
    intro i hi him
    simp only [hx']
    rw [← mul_sub]
    have h1 := hgap' i hi him
    calc 1 / (2 * Q ^ 2) ≤ c * Q⁻¹ := by rw [hc]; field_simp; nlinarith
      _ ≤ c * (x (i + 1) - x i) := mul_le_mul_of_nonneg_left h1 hc0.le
  exact ⟨c, x', f', hc0, hc1, hf'I, hgf, hx'0, hx'M, hx'gap⟩

/-- Partition of the knots `1, …, M` into `2L - 1` blocks of at most `N²` knots. -/
private lemma exists_cpwl_blocks {N L M : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hM₁ : 1 ≤ M)
    (hM : M ≤ N ^ 2 * L) :
    ∃ bnd : ℕ → ℕ, (∀ ℓ, 1 ≤ bnd ℓ) ∧ (∀ ℓ, bnd ℓ ≤ M) ∧ Monotone bnd ∧
      (∀ ℓ, bnd (ℓ + 1) - bnd ℓ + 1 ≤ N ^ 2) ∧ bnd 0 = 1 ∧ bnd (2 * L - 1) = M := by
  set n2 := N ^ 2 - 1 with hn2
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  have hN2 : N ^ 2 = n2 + 1 := by omega
  have hn23 : 3 ≤ n2 := by omega
  set bnd : ℕ → ℕ := fun ℓ ↦ min (1 + ℓ * n2) M with hbnd
  have hb1 : ∀ ℓ, 1 ≤ bnd ℓ := fun ℓ ↦ by simp only [hbnd]; omega
  have hbM : ∀ ℓ, bnd ℓ ≤ M := fun ℓ ↦ by simp only [hbnd]; omega
  have hbmono : Monotone bnd := fun ℓ₁ ℓ₂ h ↦ by
    have := Nat.mul_le_mul_right n2 h
    simp only [hbnd]; omega
  have hbstep : ∀ ℓ, bnd (ℓ + 1) - bnd ℓ + 1 ≤ N ^ 2 := fun ℓ ↦ by
    have : (ℓ + 1) * n2 = ℓ * n2 + n2 := Nat.succ_mul ℓ n2
    simp only [hbnd]; omega
  have hb0 : bnd 0 = 1 := by simp only [hbnd]; omega
  have hbK : bnd (2 * L - 1) = M := by
    have : M ≤ 1 + (2 * L - 1) * n2 := by
      obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
      rw [show 2 * (l + 1) - 1 = 2 * l + 1 by omega]
      rw [hN2] at hM
      nlinarith
    simp only [hbnd]; omega
  exact ⟨bnd, hb1, hbM, hbmono, hbstep, hb0, hbK⟩

private lemma blk_relu {f : ℝ → ℝ} {x : ℕ → ℝ} {a b : ℕ} {A : ℝ} (hlo : 0 ≤ x a)
    (hlh : x a ≤ x b) (u : ℝ) : blk f x a b A (Real.relu u) = blk f x a b A u := by
  simp only [blk]
  rcases le_total 0 u with hu | hu
  · rw [Real.relu_of_nonneg hu]
  · rw [Real.relu_of_nonpos hu, clip_of_le hlh hlo, clip_of_le hlh (hu.trans hlo)]

private lemma le_amp {N : ℕ} {Q : ℝ} (hN : 2 ≤ N) (hQ : 1 ≤ Q) : Q ≤ 128 * N ^ 5 * Q ^ 5 := by
  have : (1 : ℝ) ≤ N ^ 5 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have : Q ≤ Q ^ 5 := le_self_pow₀ hQ (by norm_num)
  nlinarith

/-- Amplification by `A = 128 N⁵ (NL)^{5p}` and padding to depth `(⌈5p⌉ + 18) L`. -/
private lemma cpwl_amplify {p : ℝ} (hp : 0 < p) {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L)
    {g : ℝ → ℝ} {φ : (Fin 1 → ℝ) → Fin 1 → ℝ}
    (hφ : φ ∈ fnnClass 1 1 (4 * N) (3 * (2 * L - 1) - 1) 1)
    (hφt : ∀ t, φ (fun _ ↦ t) 0 = g t / (128 * N ^ 5 * (((N * L : ℕ) : ℝ) ^ p) ^ 5)) :
    g ∈ scalarFnnClass (4 * N) ((⌈5 * p⌉₊ + 18) * L) N := by
  have hP1 : (1 : ℝ) ≤ ((N * L : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N * L by nlinarith)
  set A : ℝ := 128 * N ^ 5 * (((N * L : ℕ) : ℝ) ^ p) ^ 5 with hA
  have hA1 : 1 ≤ A := (Real.one_le_rpow hP1 hp.le).trans (le_amp hN (Real.one_le_rpow hP1 hp.le))
  have hA0 : 0 < A := by linarith
  obtain ⟨ψ, hψ, hψt⟩ := exists_fnnClass_amplification hN hA1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hcomp := fnnClass_comp le_rfl hN1 hφ hψ
  have hval : ∀ t, (ψ ∘ φ) (fun _ ↦ t) 0 = g t := by
    intro t
    simp only [Function.comp, fin_one_fun (φ (fun _ ↦ t)), hφt t, hψt]
    field_simp
  have hlog : ⌈Real.logb N A⌉₊ ≤ 12 + ⌈5 * p⌉₊ * L := logb_amp_le hN hL hp
  set D₀ := 3 * (2 * L - 1) - 1 + (2 + ⌈Real.logb N A⌉₊) + 1 with hD₀
  have hD : D₀ ≤ (⌈5 * p⌉₊ + 18) * L := by rw [add_mul]; omega
  have hcomp' : ψ ∘ φ ∈ fnnClass 1 1 (4 * N) D₀ N :=
    fnnClass_mono_WB (by omega) (max_eq_right hN1).le hcomp
  rcases eq_or_lt_of_le hD with h | h
  · exact ⟨ψ ∘ φ, h ▸ hcomp', hval⟩
  · have hpad := fnnClass_pad (k := (⌈5 * p⌉₊ + 18) * L - D₀) hN1 (by omega) hcomp'
    rw [show D₀ + ((⌈5 * p⌉₊ + 18) * L - D₀) = (⌈5 * p⌉₊ + 18) * L by omega] at hpad
    exact ⟨ψ ∘ φ, fnnClass_mono_WB (by omega) le_rfl hpad, hval⟩

/-- Proposition 4.1 (piecewise-linear interpolation): for `p > 0`, `N ≥ 2`, `L ≥ 1`,
`1 ≤ M ≤ N²L`, knots `0 ≤ x₁ < ⋯ < x_M ≤ (NL)^p` with gaps at least `(NL)^{-p}`, and values
`|yᵢ| ≤ (NL)^p`, the CPwL interpolant lies in `𝓕_{1,1}(4N, (⌈5p⌉ + 18) L, N)`. -/
theorem cpwlInterp_mem {p : ℝ} (hp : 0 < p) {N L M : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L)
    (hM₁ : 1 ≤ M) (hM : M ≤ N ^ 2 * L) {x y : ℕ → ℝ}
    (hx0 : 0 ≤ x 1) (hxM : x M ≤ ((N * L : ℕ) : ℝ) ^ p)
    (hgap : ∀ i, 1 ≤ i → i < M → ((N * L : ℕ) : ℝ) ^ (-p) ≤ x (i + 1) - x i)
    (hy : ∀ i, 1 ≤ i → i ≤ M → |y i| ≤ ((N * L : ℕ) : ℝ) ^ p)
    {g : ℝ → ℝ} (hg : IsCPwLInterp M x y g) :
    g ∈ scalarFnnClass (4 * N) ((⌈5 * p⌉₊ + 18) * L) N := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set P : ℝ := ((N * L : ℕ) : ℝ) with hPdef
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hP1 : 1 ≤ P := by rw [hPdef]; exact_mod_cast (show 1 ≤ N * L by nlinarith)
  set Q : ℝ := P ^ p with hQdef
  have hQ : 1 ≤ Q := Real.one_le_rpow hP1 hp.le
  have hQ0 : 0 < Q := by linarith
  have hgap' : ∀ i, 1 ≤ i → i < M → Q⁻¹ ≤ x (i + 1) - x i := fun i hi him ↦ by
    rw [hQdef, ← Real.rpow_neg hP0]; exact hgap i hi him
  -- rescaling to `[0, 1/2]`
  obtain ⟨c, x', f', hc0, hc1, hf'I, hgf, hx'0, hx'M, hx'gap⟩ := cpwl_rescale hQ hg hx0 hxM hgap'
  have hx's : SIncr M x' := fun i hi him ↦ by
    linarith [hx'gap i hi him, (by positivity : (0 : ℝ) < 1 / (2 * Q ^ 2))]
  -- blocks of at most `N²` knots
  obtain ⟨bnd, hb1, hbM, hbmono, hbstep, hb0, hbK⟩ := exists_cpwl_blocks hN hL hM₁ hM
  set K := 2 * L - 1 with hK
  have hK1 : 1 ≤ K := by omega
  set A : ℝ := 128 * N ^ 5 * Q ^ 5 with hA
  have hQA : Q ≤ A := le_amp hN hQ
  have hA0 : 0 < A := by linarith
  set F : ℕ → ℝ → ℝ := fun ℓ ↦ blk f' x' (bnd ℓ) (bnd (ℓ + 1)) A with hF
  have hrep : ∀ ℓ < K, TwoLayerRep (3 * N - 1) (2 * N - 2) 1 (F ℓ) := fun ℓ _ ↦
    blk_twoLayerRep hN hQ hM₁ hx'0 hx'M hx'gap hy hf'I (hb1 ℓ) (hbmono (Nat.le_succ ℓ))
      (hbM _) (hbstep ℓ)
  have hFσ : ∀ ℓ < K, ∀ u, F ℓ (Real.relu u) = F ℓ u := fun ℓ _ ↦
    blk_relu (hx'0.trans (hx's.le le_rfl (hb1 ℓ) (hbM ℓ)))
      (hx's.le (hb1 ℓ) (hbmono (Nat.le_succ ℓ)) (hbM _))
  have htel : ∀ t, g t / A = y 1 / A + ∑ ℓ ∈ Finset.range K, F ℓ (c * t) := by
    intro t
    have hmono : Monotone fun ℓ ↦ x' (bnd ℓ) := fun ℓ₁ ℓ₂ h ↦
      hx's.le (hb1 ℓ₁) (hbmono h) (hbM ℓ₂)
    have := clip_telescope f' (fun ℓ ↦ x' (bnd ℓ)) hmono (c * t) K
    simp only [hb0, hbK] at this
    rw [interp_clip hM₁ hx's hf'I, hf'I.left _ le_rfl] at this
    simp only [hF, blk, ← Finset.sum_div, this, hgf t]
    ring
  have hyA : |y 1 / A| ≤ 1 := by
    rw [abs_div, abs_of_pos hA0, div_le_one hA0]
    exact (hy 1 le_rfl hM₁).trans hQA
  obtain ⟨φ, hφ, hφt⟩ := chain_net hN hK1 F hrep hFσ hc1 hyA
  -- amplification by `A`
  exact cpwl_amplify hp hN hL hφ fun t ↦ (hφt t).trans (htel t).symm

end Papers.arxiv_2610_22693
