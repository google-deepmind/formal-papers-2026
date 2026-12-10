/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.PiecewiseLinear

/-!
# Localization (arXiv:2610.22693v1, Proposition 4.7)

A staircase network mapping `x` to the lower grid point `k/K` of its cell, away from thin
strips before the cell boundaries.

## Differences from the paper's proof

The nesting step (`stair_nest`) is proved for all `K₂ ≥ 1`, so the case `K₂ = 1` needs no
separate argument.
-/


public section

noncomputable section

namespace Papers.arxiv_2610_22693

/-! ### Scalar network calculus -/

private lemma scalar_eval_const {φ : (Fin 1 → ℝ) → Fin 1 → ℝ} {g : ℝ → ℝ}
    (h : ∀ x : ℝ, φ (fun _ ↦ x) 0 = g x) (x : ℝ) : φ (fun _ ↦ x) = fun _ ↦ g x := by
  funext i
  rw [Subsingleton.elim i 0, h]

private lemma scalar_mono {W W' L : ℕ} {B B' : ℝ} (hW : W ≤ W') (hB : B ≤ B') {g : ℝ → ℝ}
    (hg : g ∈ scalarFnnClass W L B) : g ∈ scalarFnnClass W' L B' := by
  obtain ⟨φ, ⟨p, h₀, h₁, θ, v, hp, hθ, hv, rfl⟩, hφ⟩ := hg
  exact ⟨_, ⟨p, h₀, h₁, θ, v, fun i hi hi' ↦ (hp i hi hi').trans hW, hθ.mono hB,
    fun i ↦ (hv i).trans hB, rfl⟩, hφ⟩

private lemma scalar_pad {W W' L L' : ℕ} {B B' : ℝ} (hB1 : 1 ≤ B) (hW : W ≤ W') (h2 : 2 ≤ W')
    (hL : L ≤ L') (hB : B ≤ B') {g : ℝ → ℝ} (hg : g ∈ scalarFnnClass W L B) :
    g ∈ scalarFnnClass W' L' B' := by
  rcases hL.eq_or_lt with rfl | hlt
  · exact scalar_mono hW hB hg
  · obtain ⟨φ, hφ, hφg⟩ := hg
    have := fnnClass_pad (k := L' - L) hB1 (by omega) hφ
    rw [Nat.add_sub_cancel' hL] at this
    exact scalar_mono (max_le hW (by simpa using h2)) hB ⟨φ, this, hφg⟩

private lemma scalar_comp {W₁ W₂ W L₁ L₂ : ℕ} {B₁ B₂ B : ℝ} (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂)
    (hW₁ : W₁ ≤ W) (hW₂ : W₂ ≤ W) (hW : 2 ≤ W) (hB₁' : B₁ ≤ B) (hB₂' : B₂ ≤ B)
    {g₁ g₂ : ℝ → ℝ} (h₁ : g₁ ∈ scalarFnnClass W₁ L₁ B₁) (h₂ : g₂ ∈ scalarFnnClass W₂ L₂ B₂) :
    (fun x ↦ g₂ (g₁ x)) ∈ scalarFnnClass W (L₁ + L₂ + 1) B := by
  obtain ⟨φ₁, hφ₁, e₁⟩ := h₁
  obtain ⟨φ₂, hφ₂, e₂⟩ := h₂
  refine scalar_mono (W := max (max W₁ W₂) (2 * 1)) (B := max B₁ B₂)
    (max_le (max_le hW₁ hW₂) (by simpa using hW)) (max_le hB₁' hB₂')
    ⟨φ₂ ∘ φ₁, fnnClass_comp hB₁ hB₂ hφ₁ hφ₂, fun x ↦ ?_⟩
  simp only [Function.comp_apply]
  rw [scalar_eval_const e₁, e₂]

private lemma scalar_affine {W₁ W₂ W L : ℕ} {B₁ B₂ B : ℝ} (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂)
    (hW : W₁ + W₂ ≤ W) (hW4 : 4 ≤ W) (hB₁' : B₁ ≤ B) (hB₂' : B₂ ≤ B)
    {g₁ g₂ : ℝ → ℝ} (h₁ : g₁ ∈ scalarFnnClass W₁ L B₁) (h₂ : g₂ ∈ scalarFnnClass W₂ L B₂)
    (a₁ a₂ : ℝ) (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B) :
    (fun x ↦ a₁ * g₁ x + a₂ * g₂ x) ∈ scalarFnnClass W (L + 1) B := by
  obtain ⟨φ₁, hφ₁, e₁⟩ := h₁
  obtain ⟨φ₂, hφ₂, e₂⟩ := h₂
  have hB0 : 0 ≤ B := by linarith
  refine scalar_mono (max_le hW (by simpa using hW4))
    (max_le (max_le hB₁' hB₂') (max_le (max_le ha₁ ha₂) (by simpa using hB0)))
    ⟨_, fnnClass_affineComb hB₁ hB₂ hφ₁ hφ₂ a₁ a₂ 0, fun x ↦ ?_⟩
  simp [e₁, e₂]

/-! ### Direct staircases -/

/-- `g` is a staircase with `K₀` steps and strips of width `δ₀`. -/
private def IsStair (K₀ : ℕ) (δ₀ : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ k < K₀, ∀ t : ℝ, (k : ℝ) / K₀ ≤ t → (k + 2 ≤ K₀ → t ≤ ((k : ℝ) + 1) / K₀ - δ₀) →
    g t = (k : ℝ) / K₀

/-- Knots of the direct staircase. -/
private def stairX (K₀ : ℕ) (δ₀ : ℝ) (i : ℕ) : ℝ :=
  ((i / 2 : ℕ) : ℝ) / K₀ - if i % 2 = 0 then δ₀ else 0

/-- Values of the direct staircase. -/
private def stairY (K₀ : ℕ) (i : ℕ) : ℝ :=
  (((i - 1) / 2 : ℕ) : ℝ) / K₀

private lemma stairX_odd (K₀ : ℕ) (δ₀ : ℝ) (j : ℕ) : stairX K₀ δ₀ (2 * j + 1) = (j : ℝ) / K₀ := by
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  simp [stairX, h1, h2]

private lemma stairX_even (K₀ : ℕ) (δ₀ : ℝ) (j : ℕ) :
    stairX K₀ δ₀ (2 * j) = (j : ℝ) / K₀ - δ₀ := by
  have h1 : (2 * j) / 2 = j := by omega
  have h2 : (2 * j) % 2 = 0 := by omega
  simp [stairX, h1, h2]

private lemma stairY_odd (K₀ j : ℕ) : stairY K₀ (2 * j + 1) = (j : ℝ) / K₀ := by
  have h1 : (2 * j + 1 - 1) / 2 = j := by omega
  rw [stairY, h1]

private lemma stairY_even (K₀ j : ℕ) : stairY K₀ (2 * j + 2) = (j : ℝ) / K₀ := by
  have h1 : (2 * j + 2 - 1) / 2 = j := by omega
  rw [stairY, h1]

private lemma stairX_gap {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {δ₀ : ℝ} (hδ₀ : δ₀ ≤ 1 / (3 * K₀)) (i : ℕ) :
    δ₀ ≤ stairX K₀ δ₀ (i + 1) - stairX K₀ δ₀ i := by
  have hK : (0 : ℝ) < K₀ := by exact_mod_cast hK₀
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [stairX_even, stairX_odd]; linarith
  · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, stairX_even, stairX_odd]
    push_cast
    have : 1 / (3 * (K₀ : ℝ)) * 3 = 1 / K₀ := by field_simp
    have : 0 ≤ 1 / (3 * (K₀ : ℝ)) := by positivity
    rw [add_div]
    linarith

private lemma stair_of_interp {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {δ₀ : ℝ} {g : ℝ → ℝ}
    (hg : IsCPwLInterp (2 * K₀ - 1) (stairX K₀ δ₀) (stairY K₀) g) : IsStair K₀ δ₀ g := by
  intro k hk t ht1 ht2
  by_cases hk2 : k + 2 ≤ K₀
  · have := hg.2.2 (2 * k + 1) (by omega) (by omega) t ⟨by rwa [stairX_odd], by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, stairX_even]; push_cast; exact ht2 hk2⟩
    rw [this, show 2 * k + 1 + 1 = 2 * k + 2 by ring, stairY_odd, stairY_even]
    ring
  · obtain rfl : K₀ = k + 1 := by omega
    have := hg.2.1 t (by rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, stairX_odd]; exact ht1)
    rw [this, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, stairY_odd]

private lemma stairY_mem {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {i : ℕ} (hi : i ≤ 2 * K₀ - 1) :
    |stairY K₀ i| ≤ 1 := by
  have hK : (0 : ℝ) < K₀ := by exact_mod_cast hK₀
  have h1 : (i - 1) / 2 ≤ K₀ := by omega
  have h2 : ((((i - 1) / 2 : ℕ)) : ℝ) ≤ K₀ := by exact_mod_cast h1
  rw [stairY, abs_of_nonneg (by positivity), div_le_one hK]
  exact h2

/-- The direct staircase `S_{K₀,δ₀}` via Proposition 4.1 with parameters `2N`, `2L`. -/
private lemma stair_direct {r : ℕ} (hr : 1 ≤ r) {N L K₀ : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L)
    (hK₀ : 1 ≤ K₀) (hK₀' : K₀ ≤ N ^ 2 * L) {δ₀ : ℝ}
    (hδ : (((2 * N) * (2 * L) : ℕ) : ℝ) ^ (-(4 * r : ℝ)) ≤ δ₀) (hδ' : δ₀ ≤ 1 / (3 * K₀)) :
    ∃ g ∈ scalarFnnClass (4 * (2 * N)) ((⌈5 * (4 * r : ℝ)⌉₊ + 18) * (2 * L))
      ((2 * N : ℕ) : ℝ), IsStair K₀ δ₀ g := by
  have hb : (1 : ℝ) ≤ (((2 * N) * (2 * L) : ℕ) : ℝ) := by
    have : 1 ≤ (2 * N) * (2 * L) := by nlinarith
    exact_mod_cast this
  have hpos : 0 < δ₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hδ
  have hp : (0 : ℝ) < 4 * r := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hone : (1 : ℝ) ≤ (((2 * N) * (2 * L) : ℕ) : ℝ) ^ (4 * r : ℝ) :=
    Real.one_le_rpow hb hp.le
  obtain ⟨g, hg⟩ := exists_isCPwLInterp (stairX K₀ δ₀) (stairY K₀) (2 * K₀ - 1) (by omega)
    fun i _ _ ↦ by linarith [stairX_gap hK₀ hδ' i]
  refine ⟨g, cpwlInterp_mem (p := 4 * r) hp (N := 2 * N) (L := 2 * L) (by omega) (by omega)
    (by omega) ?_ ?_ ?_ ?_ ?_ hg, stair_of_interp hK₀ hg⟩
  · have : (2 * N) ^ 2 * (2 * L) = 8 * (N ^ 2 * L) := by ring
    omega
  · have := stairX_odd K₀ δ₀ 0
    simp only [mul_zero, zero_add, CharP.cast_eq_zero, zero_div] at this
    rw [this]
  · refine le_trans ?_ hone
    have hK : (0 : ℝ) < K₀ := by exact_mod_cast hK₀
    rw [show 2 * K₀ - 1 = 2 * (K₀ - 1) + 1 by omega, stairX_odd, div_le_one hK]
    exact_mod_cast Nat.sub_le K₀ 1
  · intro i _ _
    exact hδ.trans (stairX_gap hK₀ hδ' i)
  · intro i _ hi
    exact (stairY_mem hK₀ hi).trans hone

/-! ### Nesting two staircases -/

/-- `S_{K,δ}(x) = S_{K₁,δ}(x) + K₁⁻¹ S_{K₂,K₁δ}(K₁(x - S_{K₁,δ}(x)))` is a staircase. -/
private lemma stair_nest {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) {δ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : IsStair K₁ δ g₁) (h₂ : IsStair K₂ (K₁ * δ) g₂) :
    IsStair (K₁ * K₂) δ
      (fun x ↦ 1 * g₁ x + 1 / (K₁ : ℝ) * g₂ ((K₁ : ℝ) * (1 * x + -1 * g₁ x))) := by
  intro k hk t ht1 ht2
  set k₁ := k / K₂ with hk₁def
  set k₂ := k % K₂ with hk₂def
  have hkeq : k = k₁ * K₂ + k₂ := (Nat.div_add_mod' k K₂).symm
  have hk₂ : k₂ < K₂ := Nat.mod_lt _ (by omega)
  have hk₁ : k₁ < K₁ := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have ha : (0 : ℝ) < K₁ := by exact_mod_cast hK₁
  have hb : (0 : ℝ) < K₂ := by exact_mod_cast hK₂
  have hkR : (k : ℝ) = k₁ * K₂ + k₂ := by exact_mod_cast hkeq
  have hk₂R : (k₂ : ℝ) + 1 ≤ K₂ := by exact_mod_cast hk₂
  have hk₂0 : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg _
  have hcast : (((K₁ * K₂ : ℕ)) : ℝ) = K₁ * K₂ := by push_cast; ring
  rw [hcast] at ht1 ht2 ⊢
  have ht1' : (k : ℝ) ≤ t * (K₁ * K₂) := (div_le_iff₀ (by positivity)).mp ht1
  -- the first staircase
  have hg₁ : g₁ t = (k₁ : ℝ) / K₁ := by
    refine h₁ k₁ hk₁ t ?_ fun hk₁2 ↦ ?_
    · rw [div_le_iff₀ ha]
      have : (k₁ : ℝ) * K₂ ≤ (t * K₁) * K₂ := by nlinarith
      exact le_of_mul_le_mul_right this hb
    · have hk2 : k + 2 ≤ K₁ * K₂ := by nlinarith
      refine (ht2 hk2).trans ?_
      have : ((k : ℝ) + 1) / (K₁ * K₂) ≤ ((k₁ : ℝ) + 1) / K₁ := by
        rw [div_le_div_iff₀ (by positivity) ha]
        nlinarith
      linarith
  have hu : (K₁ : ℝ) * (1 * t + -1 * g₁ t) = K₁ * t - k₁ := by
    rw [hg₁]; field_simp; ring
  -- the second staircase
  have hg₂ : g₂ ((K₁ : ℝ) * (1 * t + -1 * g₁ t)) = (k₂ : ℝ) / K₂ := by
    rw [hu]
    refine h₂ k₂ hk₂ _ ?_ fun hk₂2 ↦ ?_
    · rw [div_le_iff₀ hb]
      nlinarith
    · have hk2 : k + 2 ≤ K₁ * K₂ := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left (ht2 hk2) ha.le
      have h4 : (K₁ : ℝ) * (((k : ℝ) + 1) / (K₁ * K₂) - δ) =
          ((k₂ : ℝ) + 1) / K₂ + k₁ - K₁ * δ := by
        rw [hkR]; field_simp; ring
      linarith
  simp only
  rw [hg₂, hg₁, hkR]
  field_simp

/-! ### Assembling the network -/

private lemma ceil_logb_le {N L K₁ : ℕ} (hN : 2 ≤ N) (hK₁ : 1 ≤ K₁) (hK₁' : K₁ ≤ N ^ 2 * L) :
    ⌈Real.logb N K₁⌉₊ ≤ L + 2 := by
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hK : (0 : ℝ) < K₁ := by exact_mod_cast hK₁
  have hLN : L ≤ N ^ L := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) L)
  have hnat : K₁ ≤ N ^ (L + 2) := by
    rw [pow_add, mul_comm]
    exact hK₁'.trans (Nat.mul_le_mul_left _ hLN)
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow hNR hK, Real.rpow_natCast]
  exact_mod_cast hnat

/-- Network realization of the nested staircase. -/
private lemma stair_net {N L K₁ c : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hc : 1 ≤ c) (hK₁ : 1 ≤ K₁)
    (hK₁' : K₁ ≤ N ^ 2 * L) {g₁ g₂ : ℝ → ℝ}
    (h₁ : g₁ ∈ scalarFnnClass (4 * (2 * N)) (c * (2 * L)) ((2 * N : ℕ) : ℝ))
    (h₂ : g₂ ∈ scalarFnnClass (4 * (2 * N)) (c * (2 * L)) ((2 * N : ℕ) : ℝ)) :
    (fun x ↦ 1 * g₁ x + 1 / (K₁ : ℝ) * g₂ ((K₁ : ℝ) * (1 * x + -1 * g₁ x))) ∈
      scalarFnnClass ((4 * c + 17) * N) ((4 * c + 17) * L) (((4 * c + 17) * N : ℕ) : ℝ) := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hB : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by push_cast; linarith
  have hNB : (N : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by push_cast; linarith
  have hK : (1 : ℝ) ≤ K₁ := by exact_mod_cast hK₁
  have h1B : |(1 : ℝ)| ≤ ((2 * N : ℕ) : ℝ) := by simpa using hB
  have hm1B : |(-1 : ℝ)| ≤ ((2 * N : ℕ) : ℝ) := by simpa using hB
  have hKB : |1 / (K₁ : ℝ)| ≤ ((2 * N : ℕ) : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by linarith)).mpr hK |>.trans hB
  -- identity
  have hid := exists_fnnClass_amplification hN (le_refl (1 : ℝ))
  rw [Real.logb_one, Nat.ceil_zero] at hid
  have hid' : (fun x : ℝ ↦ 1 * x) ∈ scalarFnnClass 2 (c * (2 * L)) ((2 * N : ℕ) : ℝ) :=
    scalar_pad hNR le_rfl le_rfl (by nlinarith) hNB hid
  -- `x ↦ x - S₁(x)`
  have hu := scalar_affine (W₁ := 2) (W₂ := 4 * (2 * N)) (W := 4 * (2 * N) + 2) hB hB
    (by omega) (by omega) le_rfl le_rfl hid' h₁ 1 (-1) h1B hm1B
  -- amplification by `K₁`
  have hamp := exists_fnnClass_amplification hN hK
  have hua := scalar_comp (W := 4 * (2 * N) + 2) hB hNR le_rfl (by omega) (by omega) le_rfl hNB
    hu hamp
  have hS₂ := scalar_comp (W := 4 * (2 * N) + 2) hB hB le_rfl (by omega) (by omega) le_rfl le_rfl
    hua h₂
  have hS₁ : g₁ ∈ scalarFnnClass (4 * (2 * N)) (c * (2 * L) + 1 +
      (2 + ⌈Real.logb N K₁⌉₊) + 1 + c * (2 * L) + 1) ((2 * N : ℕ) : ℝ) :=
    scalar_pad hB le_rfl (by omega) (by omega) le_rfl h₁
  have hS := scalar_affine (W := 4 * (2 * N) + (4 * (2 * N) + 2)) hB hB le_rfl (by omega) le_rfl
    le_rfl hS₁ hS₂ 1 (1 / (K₁ : ℝ)) h1B hKB
  have hlog := ceil_logb_le hN hK₁ hK₁'
  have hfin := scalar_pad (W' := (4 * c + 17) * N) (L' := (4 * c + 17) * L)
    (B' := (((4 * c + 17) * N : ℕ) : ℝ)) hB (by nlinarith) (by nlinarith) (by nlinarith)
    (by push_cast; nlinarith) hS
  convert hfin using 1
  funext x
  simp only [one_mul]

/-- Proposition 4.7 (localization): fix `r ≥ 1`. For `N ≥ 2`, `L ≥ 1`, `K = K₁K₂` with
`K₁, K₂ ∈ {1, …, N²L}`, and `K^{-r} ≤ δ ≤ 1/(3K)`, there is `S_{K,δ} ∈ 𝓕̃_{1,1}(N, L, N)`
(constant depending only on `r`) with `S_{K,δ}(x) = k/K` for
`x ∈ [k/K, (k+1)/K - δ 1_{k ≤ K-2}]`, `k = 0, …, K-1`. -/
theorem localization (r : ℕ) (hr : 1 ≤ r) :
    ∃ A : ℕ, 0 < A ∧ ∀ N L K₁ K₂ : ℕ, 2 ≤ N → 1 ≤ L → 1 ≤ K₁ → K₁ ≤ N ^ 2 * L → 1 ≤ K₂ →
      K₂ ≤ N ^ 2 * L → ∀ δ : ℝ, ((K₁ * K₂ : ℕ) : ℝ) ^ (-(r : ℝ)) ≤ δ →
      δ ≤ 1 / (3 * ((K₁ * K₂ : ℕ) : ℝ)) →
      ∃ S ∈ scalarFnnClass (A * N) (A * L) ((A * N : ℕ) : ℝ), ∀ k, k < K₁ * K₂ →
        ∀ x ∈ Set.Icc ((k : ℝ) / (K₁ * K₂ : ℕ))
            (((k : ℝ) + 1) / (K₁ * K₂ : ℕ) - δ * (if k + 2 ≤ K₁ * K₂ then 1 else 0)),
          S x = (k : ℝ) / (K₁ * K₂ : ℕ) := by
  refine ⟨4 * (⌈5 * (4 * r : ℝ)⌉₊ + 18) + 17, by positivity, ?_⟩
  intro N L K₁ K₂ hN hL hK₁ hK₁' hK₂ hK₂' δ hδ hδ'
  have hK₁R : (1 : ℝ) ≤ K₁ := by exact_mod_cast hK₁
  have hK₂R : (1 : ℝ) ≤ K₂ := by exact_mod_cast hK₂
  have hcast : (((K₁ * K₂ : ℕ)) : ℝ) = K₁ * K₂ := by push_cast; ring
  -- the lower bound on `δ` in the form required by `stair_direct`
  have hbase : (((2 * N) * (2 * L) : ℕ) : ℝ) ^ (-(4 * r : ℝ)) ≤ δ := by
    refine le_trans ?_ hδ
    have ha : (0 : ℝ) < (((2 * N) * (2 * L) : ℕ) : ℝ) := by
      have : 0 < (2 * N) * (2 * L) := by positivity
      exact_mod_cast this
    have hb : (0 : ℝ) < ((K₁ * K₂ : ℕ) : ℝ) := by rw [hcast]; positivity
    rw [show -(4 * (r : ℝ)) = (4 : ℝ) * (-(r : ℝ)) by ring, Real.rpow_mul ha.le]
    refine Real.rpow_le_rpow_of_nonpos hb ?_ (by simp)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hL2 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right hL (by norm_num)
    have hnat : K₁ * K₂ ≤ ((2 * N) * (2 * L)) ^ 4 := by
      calc K₁ * K₂ ≤ (N ^ 2 * L) * (N ^ 2 * L) := Nat.mul_le_mul hK₁' hK₂'
        _ = N ^ 4 * L ^ 2 := by ring
        _ ≤ N ^ 4 * L ^ 4 := Nat.mul_le_mul_left _ hL2
        _ ≤ ((2 * N) * (2 * L)) ^ 4 := by
          rw [show ((2 * N) * (2 * L)) ^ 4 = 256 * (N ^ 4 * L ^ 4) by ring]
          omega
    exact_mod_cast hnat
  have hδpos : 0 < δ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by
    have : 0 < (2 * N) * (2 * L) := by positivity
    exact_mod_cast this) _) hbase
  rw [hcast] at hδ'
  have hδ₁ : δ ≤ 1 / (3 * (K₁ : ℝ)) := by
    refine hδ'.trans (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith
  have hδ₂ : (K₁ : ℝ) * δ ≤ 1 / (3 * (K₂ : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hδ' (by linarith : (0 : ℝ) ≤ K₁)
    have e : (K₁ : ℝ) * (1 / (3 * (K₁ * K₂))) = 1 / (3 * K₂) := by
      field_simp
    linarith
  obtain ⟨g₁, hg₁, hs₁⟩ := stair_direct hr hN hL hK₁ hK₁' hbase hδ₁
  obtain ⟨g₂, hg₂, hs₂⟩ := stair_direct hr hN hL hK₂ hK₂'
    (hbase.trans (le_mul_of_one_le_left hδpos.le hK₁R)) hδ₂
  refine ⟨_, stair_net hN hL (by omega) hK₁ hK₁' hg₁ hg₂, fun k hk x hx ↦ ?_⟩
  exact stair_nest hK₁ hK₂ hs₁ hs₂ k hk x hx.1 fun h ↦ by simpa [h] using hx.2

end Papers.arxiv_2610_22693
