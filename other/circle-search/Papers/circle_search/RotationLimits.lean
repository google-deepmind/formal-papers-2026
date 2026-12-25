module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Why Thirds Cost More Than Quarters in Search on a Circle",
Hexagon 2612.05288v1 (2026), https://hexagonmath.org/2612.05288v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/circle-search/tree/c328901d24a212e05a3e06dbf5cebd93ecfb167e
-/

public import Mathlib
public import Papers.circle_search.RotationRanks
public import Papers.circle_search.BatchCapacity
public import Papers.circle_search.RotationCost
public import Papers.circle_search.RotationProjectedBounds
public import Papers.circle_search.RotationGrid
public import Papers.circle_search.RotationEstimates

/-!
# RotationLimits

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

/-!
# Asymptotics of `D_r(N, α)` (Equations (3), (4), and (10))

Pure real-analysis module built on `RotationCost`, `RotationProjectedBounds`, and `RotationGrid`:
1. Self-contained elementary AM-GM (`mul_pow_le_arith_pow`, `capacity_cast_le_pow`),
   concavity subadditivity `rpow_add_le_add_rpow`, and algebraic monotonicity of the
   base objective on `[2^(-1/r), ∞)`.
2. Uniform `O(N^(1/r))` bound and eventual optimal first-batch bounds (`eventually_optimal_bounds`),
   plus a unified grid-choice upper bound (`eventually_upper_from_grid_choice`).
3. Quantitative uniform irrational orbit density (`irrational_orbit_dense_half`) via
   Dirichlet pigeonhole, and modular block congruence (`exists_cong_in_block`).
4. Main asymptotic limits (no assumed bounds or extra hypotheses):
   - Eq. (3): Fixed irrational slope `0 < α < 1/2`:
     `D_r(N, α) / N^(1/r) → r * (1 / 2)^(1 / r)`.
   - Eq. (4): Rational-approaching slopes `N^(1/r) * |α_N - p/q| → 0`:
     `D_r(N, α_N) / N^(1/r) → r * (⌈q/2⌉ / q)^(1 / r)`.
   - Eq. (10): Detuning from odd denominator `q`, `N^(1/r) * |α_N - p/q| → c` with
     `0 ≤ c ≤ 1 / (2 q 2^(-1/r))`:
     `D_r(N, α_N) / N^(1/r) → min_{t > 0} [t + (r - 1) * max(1/(2t), A/t - c)^(1/(r - 1))]`,
     together with attainment of the minimum and the exact two-round closed forms.
-/

namespace RotationLimits

open Filter Topology RotationRanks BatchCapacity RotationCost RotationProjectedBounds RotationGrid

/-! ## Section 4: Quantitative Irrational Orbit Density & Modular Congruence -/

private lemma fract_add_int (a : ℝ) (z : ℤ) : Int.fract (a + (z : ℝ)) = Int.fract a := by
  change a + (z : ℝ) - (⌊a + (z : ℝ)⌋ : ℝ) = a - (⌊a⌋ : ℝ)
  have hfl : ⌊a + (z : ℝ)⌋ = ⌊a⌋ + z := by
    rw [Int.floor_eq_iff]; push_cast
    exact ⟨by linarith [Int.floor_le a], by linarith [Int.lt_floor_add_one a]⟩
  rw [hfl]; push_cast; ring

private lemma orbit_dense_half_from_step {M step T : ℕ} {α δ : ℝ} {z_step : ℤ}
    (_hstep_pos : 1 ≤ step) (hM2 : 2 ≤ M)
    (hδ_ne : δ ≠ 0) (hδ_abs : |δ| < 1 / (M : ℝ)) (hTδ : 2 < (T : ℝ) * |δ|)
    (hstep_eq : (step : ℝ) * α = δ + (z_step : ℝ)) (b₀ : ℕ) :
    ∃ j : ℕ, j < T * step + 1 ∧
      max (Int.fract (((b₀ + j : ℕ) : ℝ) * α)) (1 - Int.fract (((b₀ + j : ℕ) : ℝ) * α)) ≤
        1 / 2 + 1 / (M : ℝ) := by
  set u₀ : ℝ := Int.fract ((b₀ : ℝ) * α)
  have hu₀_0 : 0 ≤ u₀ := Int.fract_nonneg _
  have hu₀_1 : u₀ < 1 := Int.fract_lt_one _
  have hfract_shift : ∀ t : ℕ,
      Int.fract (((b₀ + t * step : ℕ) : ℝ) * α) = Int.fract (u₀ + (t : ℝ) * δ) := by
    intro t
    have heq : ((b₀ + t * step : ℕ) : ℝ) * α =
        (u₀ + (t : ℝ) * δ) + ((⌊(b₀ : ℝ) * α⌋ + (t : ℤ) * z_step : ℤ) : ℝ) := by
      have hu_def : u₀ = (b₀ : ℝ) * α - (⌊(b₀ : ℝ) * α⌋ : ℝ) := rfl
      push_cast
      calc ((b₀ : ℝ) + (t : ℝ) * (step : ℝ)) * α
          = (b₀ : ℝ) * α + (t : ℝ) * ((step : ℝ) * α) := by ring
        _ = (b₀ : ℝ) * α + (t : ℝ) * (δ + (z_step : ℝ)) := by rw [hstep_eq]
        _ = u₀ + (t : ℝ) * δ + ((⌊(b₀ : ℝ) * α⌋ : ℝ) + (t : ℝ) * (z_step : ℝ)) := by linarith
    rw [heq, fract_add_int]
  have hM_half : 1 / (M : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM2)
  rcases lt_or_gt_of_ne hδ_ne with hδneg | hδpos
  · set η : ℝ := -δ
    have hη_pos : 0 < η := by linarith
    have hη_lt : η < 1 / (M : ℝ) := by rwa [abs_of_neg hδneg] at hδ_abs
    have hTη : 2 < (T : ℝ) * η := by rwa [abs_of_neg hδneg] at hTδ
    set target : ℝ := if 1 / 2 ≤ u₀ then 1 / 2 else -1 / 2
    let S : Finset ℕ := (Finset.range (T + 1)).filter (fun t => u₀ - (t : ℝ) * η ≤ target)
    have hTS : T ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by dsimp only [target]; split_ifs <;> linarith⟩
    let t := S.min' ⟨T, hTS⟩
    have htS : t ∈ S := Finset.min'_mem S ⟨T, hTS⟩
    have htT : t ≤ T := by
      have := (Finset.mem_filter.mp htS).1; rw [Finset.mem_range] at this; omega
    have htle : u₀ - (t : ℝ) * η ≤ target := (Finset.mem_filter.mp htS).2
    have htgt : target - η < u₀ - (t : ℝ) * η := by
      cases ht0 : t with
      | zero =>
        rw [ht0] at htle; dsimp only [target] at htle ⊢
        split_ifs at htle ⊢ <;> simp at htle ⊢ <;> linarith
      | succ k =>
        have hknot : k ∉ S := fun hmem => by have := Finset.min'_le S k hmem; omega
        have hklt : target < u₀ - (k : ℝ) * η := by
          by_contra hle
          exact hknot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_of_not_gt hle⟩)
        push_cast; linarith
    refine ⟨t * step, by nlinarith, ?_⟩
    rw [hfract_shift t, show u₀ + (t : ℝ) * δ = u₀ - (t : ℝ) * η by dsimp only [η]; ring]
    dsimp only [target] at htle htgt
    split_ifs at htle htgt with hu_half
    · have hfl : ⌊u₀ - (t : ℝ) * η⌋ = 0 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hfr : Int.fract (u₀ - (t : ℝ) * η) = u₀ - (t : ℝ) * η := by
        change _ - (⌊u₀ - (t : ℝ) * η⌋ : ℝ) = _; rw [hfl]; simp
      rw [hfr]; exact max_le (by linarith) (by linarith)
    · have hfl : ⌊u₀ - (t : ℝ) * η⌋ = -1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hfr : Int.fract (u₀ - (t : ℝ) * η) = u₀ - (t : ℝ) * η + 1 := by
        change _ - (⌊u₀ - (t : ℝ) * η⌋ : ℝ) = _; rw [hfl]; push_cast; ring
      rw [hfr]; exact max_le (by linarith) (by linarith)
  · have hδ_lt : δ < 1 / (M : ℝ) := by rwa [abs_of_pos hδpos] at hδ_abs
    have hTδ' : 2 < (T : ℝ) * δ := by rwa [abs_of_pos hδpos] at hTδ
    set target : ℝ := if u₀ ≤ 1 / 2 then 1 / 2 else 3 / 2
    let S : Finset ℕ := (Finset.range (T + 1)).filter (fun t => target ≤ u₀ + (t : ℝ) * δ)
    have hTS : T ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by dsimp only [target]; split_ifs <;> linarith⟩
    let t := S.min' ⟨T, hTS⟩
    have htS : t ∈ S := Finset.min'_mem S ⟨T, hTS⟩
    have htT : t ≤ T := by
      have := (Finset.mem_filter.mp htS).1; rw [Finset.mem_range] at this; omega
    have htge : target ≤ u₀ + (t : ℝ) * δ := (Finset.mem_filter.mp htS).2
    have htlt : u₀ + (t : ℝ) * δ < target + δ := by
      cases ht0 : t with
      | zero =>
        rw [ht0] at htge; dsimp only [target] at htge ⊢
        split_ifs at htge ⊢ <;> simp at htge ⊢ <;> linarith
      | succ k =>
        have hknot : k ∉ S := fun hmem => by have := Finset.min'_le S k hmem; omega
        have hklt : u₀ + (k : ℝ) * δ < target := by
          by_contra hge
          exact hknot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_of_not_gt hge⟩)
        push_cast; linarith
    refine ⟨t * step, by nlinarith, ?_⟩
    rw [hfract_shift t]
    dsimp only [target] at htge htlt
    split_ifs at htge htlt with hu_half
    · have hfl : ⌊u₀ + (t : ℝ) * δ⌋ = 0 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hfr : Int.fract (u₀ + (t : ℝ) * δ) = u₀ + (t : ℝ) * δ := by
        change _ - (⌊u₀ + (t : ℝ) * δ⌋ : ℝ) = _; rw [hfl]; simp
      rw [hfr]; exact max_le (by linarith) (by linarith)
    · have hfl : ⌊u₀ + (t : ℝ) * δ⌋ = 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hfr : Int.fract (u₀ + (t : ℝ) * δ) = u₀ + (t : ℝ) * δ - 1 := by
        change _ - (⌊u₀ + (t : ℝ) * δ⌋ : ℝ) = _; rw [hfl]; push_cast; ring
      rw [hfr]; exact max_le (by linarith) (by linarith)

/-- Quantitative uniform density of `{ (b₀ + j) α }` near `1 / 2` for irrational `α`,
proved from first principles via Dirichlet pigeonhole. -/
theorem irrational_orbit_dense_half {α : ℝ} (hα : Irrational α) {M : ℕ} (hM : 1 ≤ M) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ b₀ : ℕ, ∃ j : ℕ, j < K ∧
      max (Int.fract (((b₀ + j : ℕ) : ℝ) * α)) (1 - Int.fract (((b₀ + j : ℕ) : ℝ) * α)) ≤
        1 / 2 + 1 / (M : ℝ) := by
  by_cases hM1 : M = 1
  · refine ⟨1, le_rfl, fun b₀ => ⟨0, by omega, ?_⟩⟩
    rw [hM1]
    have h0 : 0 ≤ Int.fract (((b₀ + 0 : ℕ) : ℝ) * α) := Int.fract_nonneg _
    have h1 : Int.fract (((b₀ + 0 : ℕ) : ℝ) * α) < 1 := Int.fract_lt_one _
    rw [show (1 : ℝ) / 2 + 1 / ((1 : ℕ) : ℝ) = 3 / 2 by norm_num]
    exact max_le (by linarith) (by linarith)
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let bin : Fin (M + 1) → Fin M := fun k =>
    ⟨⌊(M : ℝ) * Int.fract ((k.val : ℝ) * α)⌋₊, by
      have h1 : Int.fract ((k.val : ℝ) * α) < 1 := Int.fract_lt_one _
      have h0 : 0 ≤ Int.fract ((k.val : ℝ) * α) := Int.fract_nonneg _
      by_contra hge
      have : (M : ℝ) ≤ (⌊(M : ℝ) * Int.fract ((k.val : ℝ) * α)⌋₊ : ℝ) :=
        Nat.cast_le.mpr (by omega)
      have hfl := Nat.floor_le (mul_nonneg (le_of_lt hMpos) h0)
      nlinarith⟩
  have hnotinj : ¬ Function.Injective bin := by
    intro hinj
    have hle : M + 1 ≤ M := by
      calc M + 1 = (Finset.univ : Finset (Fin (M + 1))).card := by
              rw [Finset.card_univ, Fintype.card_fin]
        _ = (Finset.univ.image bin).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = M := by rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hex_pair : ∃ k₁ k₂ : Fin (M + 1), k₁.val < k₂.val ∧ bin k₁ = bin k₂ := by
    by_contra hno
    apply hnotinj
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · exact hno ⟨a, b, hlt, hab⟩
    · exact hno ⟨b, a, hgt, hab.symm⟩
  rcases hex_pair with ⟨k₁, k₂, hklt, hbin⟩
  set step : ℕ := k₂.val - k₁.val
  have hstep_pos : 1 ≤ step := by omega
  set δ : ℝ := Int.fract ((k₂.val : ℝ) * α) - Int.fract ((k₁.val : ℝ) * α)
  have hδ_abs : |δ| < 1 / (M : ℝ) := by
    have hc : ⌊(M : ℝ) * Int.fract ((k₁.val : ℝ) * α)⌋₊ =
        ⌊(M : ℝ) * Int.fract ((k₂.val : ℝ) * α)⌋₊ := congrArg Fin.val hbin
    have h1a := Nat.floor_le (mul_nonneg (le_of_lt hMpos) (Int.fract_nonneg ((k₁.val : ℝ) * α)))
    have h1b := Nat.lt_floor_add_one ((M : ℝ) * Int.fract ((k₁.val : ℝ) * α))
    have h2a := Nat.floor_le (mul_nonneg (le_of_lt hMpos) (Int.fract_nonneg ((k₂.val : ℝ) * α)))
    have h2b := Nat.lt_floor_add_one ((M : ℝ) * Int.fract ((k₂.val : ℝ) * α))
    rw [← hc] at h2a h2b
    have hδM : δ * (M : ℝ) = (M : ℝ) * Int.fract ((k₂.val : ℝ) * α) -
        (M : ℝ) * Int.fract ((k₁.val : ℝ) * α) := by dsimp only [δ]; ring
    rw [abs_lt, lt_div_iff₀ hMpos, ← neg_div, div_lt_iff₀ hMpos]
    constructor <;> linarith
  have hδ_ne : δ ≠ 0 := by
    intro h0
    set z : ℤ := ⌊(k₂.val : ℝ) * α⌋ - ⌊(k₁.val : ℝ) * α⌋
    have heq : (step : ℝ) * α = (z : ℝ) := by
      have hsR : (step : ℝ) = (k₂.val : ℝ) - (k₁.val : ℝ) := by
        dsimp only [step]; rw [Nat.cast_sub (le_of_lt hklt)]
      have hfr1 : Int.fract ((k₁.val : ℝ) * α) = (k₁.val : ℝ) * α - (⌊(k₁.val : ℝ) * α⌋ : ℝ) := rfl
      have hfr2 : Int.fract ((k₂.val : ℝ) * α) = (k₂.val : ℝ) * α - (⌊(k₂.val : ℝ) * α⌋ : ℝ) := rfl
      dsimp only [δ] at h0; dsimp only [z]; push_cast; rw [hsR, sub_mul]; linarith
    have hsne : (step : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hα ⟨(z : ℚ) / (step : ℚ), by push_cast; rw [div_eq_iff hsne, mul_comm]; exact heq.symm⟩
  set z_step : ℤ := ⌊(k₂.val : ℝ) * α⌋ - ⌊(k₁.val : ℝ) * α⌋
  have hstep_eq : (step : ℝ) * α = δ + (z_step : ℝ) := by
    have hsR : (step : ℝ) = (k₂.val : ℝ) - (k₁.val : ℝ) := by
      dsimp only [step]; rw [Nat.cast_sub (le_of_lt hklt)]
    have hfr1 : Int.fract ((k₁.val : ℝ) * α) = (k₁.val : ℝ) * α - (⌊(k₁.val : ℝ) * α⌋ : ℝ) := rfl
    have hfr2 : Int.fract ((k₂.val : ℝ) * α) = (k₂.val : ℝ) * α - (⌊(k₂.val : ℝ) * α⌋ : ℝ) := rfl
    dsimp only [δ, z_step]; push_cast; rw [hsR, sub_mul]; linarith
  have hδ_pos_abs : 0 < |δ| := abs_pos.mpr hδ_ne
  set T : ℕ := ⌈2 / |δ|⌉₊ + 1
  have hTδ : 2 < (T : ℝ) * |δ| := by
    have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 / |δ|)) (le_of_lt hδ_pos_abs)
    rw [div_mul_cancel₀ _ (ne_of_gt hδ_pos_abs)] at hmul
    dsimp only [T]; push_cast; nlinarith
  exact ⟨T * step + 1, Nat.succ_pos _,
    orbit_dense_half_from_step hstep_pos hM2 hδ_ne hδ_abs hTδ hstep_eq⟩

/-- Congruence picking in any block `[b₀, b₀ + q)` when `Nat.Coprime p q`. -/
lemma exists_cong_in_block {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    (b₀ target : ℕ) (htarget : target < q) :
    ∃ b : ℕ, b₀ ≤ b ∧ b < b₀ + q ∧ (b * p) % q = target := by
  let f : Fin q → Fin q := fun j => ⟨((b₀ + j.val) * p) % q, Nat.mod_lt _ hq⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ hEq
    have hmod : ((b₀ + j₁.val) * p) % q = ((b₀ + j₂.val) * p) % q := congrArg Fin.val hEq
    have haux : ∀ {a c : Fin q}, a.val ≤ c.val →
        ((b₀ + a.val) * p) % q = ((b₀ + c.val) * p) % q → a = c := by
      intro a c hac hm
      have hdm1 := Nat.div_add_mod ((b₀ + a.val) * p) q
      have hdm2 := Nat.div_add_mod ((b₀ + c.val) * p) q
      have hdiff : (b₀ + c.val) * p = (b₀ + a.val) * p + (c.val - a.val) * p := by
        have : b₀ + c.val = (b₀ + a.val) + (c.val - a.val) := by omega
        rw [this, Nat.add_mul]
      have hdvd : q ∣ (c.val - a.val) * p := by
        refine ⟨((b₀ + c.val) * p) / q - ((b₀ + a.val) * p) / q, ?_⟩
        have hqle : ((b₀ + a.val) * p) / q ≤ ((b₀ + c.val) * p) / q := by
          by_contra hgt
          have : q * (((b₀ + c.val) * p) / q + 1) ≤ q * (((b₀ + a.val) * p) / q) :=
            Nat.mul_le_mul_left q (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        have hmul : q * (((b₀ + c.val) * p) / q - ((b₀ + a.val) * p) / q) +
            q * (((b₀ + a.val) * p) / q) = q * (((b₀ + c.val) * p) / q) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hqle]
        omega
      have hdvd' : q ∣ (c.val - a.val) := hcop.symm.dvd_of_dvd_mul_right hdvd
      rcases hdvd' with ⟨m, hm'⟩
      have hm0 : m = 0 := by
        by_contra hne
        have : q * 1 ≤ q * m := Nat.mul_le_mul_left q (Nat.pos_of_ne_zero hne)
        have hc : c.val < q := c.isLt
        omega
      rw [hm0, mul_zero] at hm'
      exact Fin.ext (by omega)
    rcases le_total j₁.val j₂.val with h | h
    · exact haux h hmod
    · exact (haux h hmod.symm).symm
  have hcard : (Finset.univ.image f).card = (Finset.univ : Finset (Fin q)).card := by
    rw [Finset.card_image_of_injective _ hinj]
  have himg : Finset.univ.image f = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [hcard, Finset.card_univ])
  have hmem : (⟨target, htarget⟩ : Fin q) ∈ Finset.univ.image f := by
    rw [himg]; exact Finset.mem_univ _
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  exact ⟨b₀ + j.val, Nat.le_add_right _ _, by omega, congrArg Fin.val hj⟩

private lemma tendsto_block_div_B {r q : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 < t)
    {b : ℕ → ℕ}
    (hb : ∀ N : ℕ, ⌊t * (N : ℝ) ^ (1 / (r : ℝ))⌋₊ ≤ b N ∧
      b N < ⌊t * (N : ℝ) ^ (1 / (r : ℝ))⌋₊ + q) :
    Tendsto (fun N : ℕ => (b N : ℝ) / (N : ℝ) ^ (1 / (r : ℝ))) atTop (nhds t) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Filter.eventually_atTop.mp (eventually_rpow_inv_gt hr (max 1 (((q : ℝ) + 1) / ε))) with
    ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  set B := (N : ℝ) ^ (1 / (r : ℝ))
  have hB : max 1 (((q : ℝ) + 1) / ε) < B := hN₀ N hN
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_of_lt hB))
  have hfl_le : (⌊t * B⌋₊ : ℝ) ≤ t * B := Nat.floor_le (by positivity)
  have hfl_gt : t * B - 1 < (⌊t * B⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (t * B)]
  rcases hb N with ⟨hlo, hhi⟩
  have hloR : (⌊t * B⌋₊ : ℝ) ≤ (b N : ℝ) := Nat.cast_le.mpr hlo
  have hhiR : (b N : ℝ) < (⌊t * B⌋₊ : ℝ) + (q : ℝ) := by exact_mod_cast hhi
  have hqB : ((q : ℝ) + 1) / B < ε := by
    have : ((q : ℝ) + 1) / ε < B := lt_of_le_of_lt (le_max_right _ _) hB
    rw [div_lt_iff₀ hB_pos]
    have := mul_lt_mul_of_pos_left this hε
    rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h1 : t - 1 / B < (b N : ℝ) / B := by
      rw [sub_lt_iff_lt_add, ← add_div]
      exact (lt_div_iff₀ hB_pos).mpr (by linarith)
    have h2 : 1 / B ≤ ((q : ℝ) + 1) / B :=
      div_le_div_of_nonneg_right
        (by have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q; linarith) (le_of_lt hB_pos)
    linarith
  · have h1 : (b N : ℝ) / B < t + (q : ℝ) / B := by
      rw [div_lt_iff₀ hB_pos, add_mul, div_mul_cancel₀ _ (ne_of_gt hB_pos)]
      linarith
    have h2 : (q : ℝ) / B ≤ ((q : ℝ) + 1) / B :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hB_pos)
    linarith

private lemma eventually_alpha_in_interval {r p q : ℕ} (hr : 1 ≤ r)
    (hp : 0 < p) (hpq : 2 * p < q) {c : ℝ} {α : ℕ → ℝ}
    (hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds c)) :
    ∀ᶠ N in atTop, (p : ℝ) / (2 * (q : ℝ)) ≤ α N ∧ α N < 1 / 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpqR : (2 : ℝ) * (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  set δ : ℝ := min ((p : ℝ) / (2 * (q : ℝ))) ((1 / 2 - (p : ℝ) / (q : ℝ)) / 2)
  have hδ : 0 < δ := by
    apply lt_min (by positivity)
    have : (p : ℝ) / (q : ℝ) < 1 / 2 := by rw [div_lt_iff₀ hqpos]; linarith
    linarith
  have hbdd : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)| < |c| + 1 := by
    rcases (Metric.tendsto_atTop.mp hlim) 1 (by norm_num) with ⟨N₀, hN₀⟩
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN => ?_⟩
    have h := hN₀ N hN
    rw [Real.dist_eq] at h
    have hc : c ≤ |c| := le_abs_self c
    linarith [(abs_lt.mp h).2]
  have hB := eventually_rpow_inv_gt hr (max 1 ((|c| + 1) / δ))
  filter_upwards [hbdd, hB] with N hbd hBN
  set B := (N : ℝ) ^ (1 / (r : ℝ))
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_of_lt hBN))
  have hBδ : (|c| + 1) / δ < B := lt_of_le_of_lt (le_max_right _ _) hBN
  have herr : |α N - (p : ℝ) / (q : ℝ)| < δ := by
    have hmul : |c| + 1 < B * δ := by
      have := mul_lt_mul_of_pos_right hBδ hδ
      rwa [div_mul_cancel₀ _ (ne_of_gt hδ)] at this
    have : B * |α N - (p : ℝ) / (q : ℝ)| < B * δ := lt_trans hbd hmul
    exact lt_of_mul_lt_mul_left this (le_of_lt hBpos)
  have habs := abs_lt.mp herr
  have hδ1 : δ ≤ (p : ℝ) / (2 * (q : ℝ)) := min_le_left _ _
  have hδ2 : δ ≤ (1 / 2 - (p : ℝ) / (q : ℝ)) / 2 := min_le_right _ _
  have hhalf : (p : ℝ) / (q : ℝ) - (p : ℝ) / (2 * (q : ℝ)) = (p : ℝ) / (2 * (q : ℝ)) := by
    field_simp [ne_of_gt hqpos]; ring
  constructor <;> linarith

/-! ## Section 5: Equation (3) — Fixed Irrational Slope -/

/-- Equation (3): For fixed irrational `0 < α < 1 / 2` and `r ≥ 2`,
`D_r(N, α) / N^(1 / r) → r * (1 / 2)^(1 / r)`. -/
theorem tendsto_rotationCost_div_rpow_fixed {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α) :
    Tendsto (fun N : ℕ => (rotationCost r N α : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)))
      atTop (nhds ((r : ℝ) * (1 / 2 : ℝ) ^ (1 / (r : ℝ)))) := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hur : u + 1 = r := by omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  set t₀ : ℝ := (1 / 2 : ℝ) ^ (1 / (r : ℝ))
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (by norm_num) _
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Lower bound: eventually `r * t₀ - ε < D_r / B`
  have hlo : ∀ᶠ N in atTop,
      (r : ℝ) * t₀ - ε < (rotationCost r N α : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) := by
    have hopt := eventually_optimal_bounds hr hα0 1 (by norm_num : 0 < 2)
      (Filter.Eventually.of_forall (fun _ => ⟨le_rfl, hαhalf, hα⟩))
    have hB := eventually_rpow_inv_gt (by omega : 1 ≤ r) (max 1 ((u : ℝ) / ε))
    filter_upwards [hopt, hB] with N ⟨_, b, hb1, hbd, _, hbasic, _⟩ hBN
    set B := (N : ℝ) ^ (1 / (r : ℝ))
    have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_of_lt hBN))
    set D := rotationCost r N α
    set s := D - b
    have hcap := capacity_cast_le_pow hu s
    have hN_le : (N : ℝ) / 2 ≤ (b : ℝ) * (1 + (s : ℝ) / (u : ℝ)) ^ u := by
      have h1 : (N : ℝ) ≤ 2 * (b : ℝ) * (BatchCapacity.capacity u s : ℝ) := by exact_mod_cast hbasic
      have h2 : 2 * (b : ℝ) * (BatchCapacity.capacity u s : ℝ) ≤
          2 * (b : ℝ) * (1 + (s : ℝ) / (u : ℝ)) ^ u := by
        have : (0 : ℝ) ≤ 2 * (b : ℝ) := by positivity
        nlinarith
      linarith
    have ham := mul_pow_le_arith_pow (Nat.cast_nonneg b)
      (by positivity : 0 ≤ 1 + (s : ℝ) / (u : ℝ)) u
    have hsum : (b : ℝ) + (u : ℝ) * (1 + (s : ℝ) / (u : ℝ)) = (D : ℝ) + (u : ℝ) := by
      have hsb : (b : ℝ) + (s : ℝ) = (D : ℝ) := by exact_mod_cast Nat.add_sub_of_le hbd
      field_simp [ne_of_gt hu_pos]
      linarith
    have hurR : (u : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hur
    rw [hsum, hurR, hur] at ham
    have hprod_le : (N : ℝ) / 2 ≤ (((D : ℝ) + (u : ℝ)) / (r : ℝ)) ^ r := le_trans hN_le ham
    have hrp := Real.rpow_le_rpow (by positivity) hprod_le (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    rw [pow_rpow_inv (by positivity) (by omega : 1 ≤ r)] at hrp
    have hhalf_eq : ((N : ℝ) / 2) ^ (1 / (r : ℝ)) = t₀ * B := by
      rw [div_eq_mul_inv, mul_comm (N : ℝ) (2 : ℝ)⁻¹, ← one_div,
        Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
    rw [hhalf_eq, le_div_iff₀ hr_pos] at hrp
    have huB : (u : ℝ) / B < ε := by
      have : (u : ℝ) / ε < B := lt_of_le_of_lt (le_max_right _ _) hBN
      rw [div_lt_iff₀ hB_pos]
      have := mul_lt_mul_of_pos_left this hε
      rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
    have hdiv : (r : ℝ) * t₀ - (u : ℝ) / B ≤ (D : ℝ) / B := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hB_pos]
      linarith
    linarith
  -- Upper bound: eventually `D_r / B < r * t₀ + ε`
  have hhi : ∀ᶠ N in atTop,
      (rotationCost r N α : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) < (r : ℝ) * t₀ + ε := by
    set X : ℝ := (1 / 2 : ℝ) / t₀
    have hX_pos : 0 < X := div_pos (by norm_num) ht₀_pos
    have hX_rpow : X ^ (1 / (u : ℝ)) = t₀ := by
      have hX_eq : X = t₀ ^ u := by
        have ht₀_r : t₀ ^ r = 1 / 2 := rpow_inv_pow (by norm_num) (by omega)
        dsimp only [X]
        rw [← ht₀_r, ← hur, pow_succ']
        field_simp [ne_of_gt ht₀_pos]
      rw [hX_eq, pow_rpow_inv (le_of_lt ht₀_pos) hu]
    rcases rpow_upper_eps hu hX_pos (show 0 < ε / (2 * (u : ℝ)) by positivity) with
      ⟨δX, hδX, hδX_spec⟩
    set M : ℕ := max 2 (⌈2 / (t₀ * δX)⌉₊ + 1)
    have hM1 : 1 ≤ M := by omega
    have hM_lt : 1 / (M : ℝ) < t₀ * δX := by
      have hM_gt : 2 / (t₀ * δX) < (M : ℝ) := by
        have hc : 2 / (t₀ * δX) ≤ (⌈2 / (t₀ * δX)⌉₊ : ℝ) := Nat.le_ceil _
        have hle : ((⌈2 / (t₀ * δX)⌉₊ + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        push_cast at hle
        linarith
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      rw [div_lt_iff₀ hMpos]
      have := mul_lt_mul_of_pos_right hM_gt (mul_pos ht₀_pos hδX)
      rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos ht₀_pos hδX))] at this
      linarith
    rcases irrational_orbit_dense_half hα hM1 with ⟨K, hK1, hK_spec⟩
    let b : ℕ → ℕ := fun N =>
      ⌊t₀ * (N : ℝ) ^ (1 / (r : ℝ))⌋₊ + Classical.choose (hK_spec ⌊t₀ * (N : ℝ) ^ (1 / (r : ℝ))⌋₊)
    have hb_bounds : ∀ N : ℕ,
        ⌊t₀ * (N : ℝ) ^ (1 / (r : ℝ))⌋₊ ≤ b N ∧
        b N < ⌊t₀ * (N : ℝ) ^ (1 / (r : ℝ))⌋₊ + K := fun N =>
      ⟨Nat.le_add_right _ _,
        Nat.add_lt_add_left
          (Classical.choose_spec (hK_spec ⌊t₀ * (N : ℝ) ^ (1 / (r : ℝ))⌋₊)).1
          ⌊t₀ * (N : ℝ) ^ (1 / (r : ℝ))⌋₊⟩
    have hfrac : ∀ᶠ N in atTop,
        max (Int.fract ((b N : ℝ) * α)) (1 - Int.fract ((b N : ℝ) * α)) ≤ 1 / 2 + 1 / (M : ℝ) :=
      Filter.Eventually.of_forall (fun N =>
        (Classical.choose_spec (hK_spec ⌊t₀ * (N : ℝ) ^ (1 / (r : ℝ))⌋₊)).2)
    have hup :=
      eventually_upper_from_grid_choice hr hα0 ht₀_pos (by positivity : (0 : ℝ) < 1 / 2 +
      1 / (M : ℝ))
      (by positivity : 0 < ε / 2)
      (Filter.Eventually.of_forall (fun _ => ⟨le_rfl, hαhalf, hα⟩))
      (tendsto_block_div_B (by omega) ht₀_pos hb_bounds) hfrac
    have hM_X : (1 / 2 + 1 / (M : ℝ)) / t₀ ≤ X + δX := by
      dsimp only [X]
      rw [add_div]
      have : (1 / (M : ℝ)) / t₀ < δX :=
        (div_lt_iff₀ ht₀_pos).mpr (by rw [mul_comm δX t₀]; exact hM_lt)
      linarith
    have hrp_lt := hδX_spec ((1 / 2 + 1 / (M : ℝ)) / t₀) (by positivity) hM_X
    rw [hX_rpow] at hrp_lt
    have hfinal : t₀ + (u : ℝ) * ((1 / 2 + 1 / (M : ℝ)) / t₀) ^ (1 / (u : ℝ)) + ε / 2 <
        (r : ℝ) * t₀ + ε := by
      have hurR : (u : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hur
      have hrt : t₀ + (u : ℝ) * t₀ = (r : ℝ) * t₀ := by rw [← hurR]; ring
      have hmul := mul_lt_mul_of_pos_left hrp_lt hu_pos
      have hsimp : (u : ℝ) * (t₀ + ε / (2 * (u : ℝ))) = (u : ℝ) * t₀ + ε / 2 := by
        field_simp [ne_of_gt hu_pos]
      linarith
    filter_upwards [hup] with N hN
    exact lt_trans hN hfinal
  rcases Filter.eventually_atTop.mp (hlo.and hhi) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨h1, h2⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ## Section 6: Equation (4) — Approaching a Rational Slope -/

private lemma rational_eventually_lower {r p q : ℕ} (hr : 2 ≤ r)
    (hp : 0 < p) (hpq : 2 * p < q) {α : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hα_ev : ∀ᶠ N in atTop, (p : ℝ) / (2 * (q : ℝ)) ≤ α N ∧ α N < 1 / 2 ∧ Irrational (α N))
    (hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds 0)) :
    ∀ᶠ N in atTop,
      (r : ℝ) * ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) ^ (1 / (r : ℝ)) - ε <
        (rotationCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hur : u + 1 = r := by omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  set m : ℕ := (q + 1) / 2
  set A : ℝ := (m : ℝ) / (q : ℝ)
  have hA_pos : 0 < A := div_pos (Nat.cast_pos.mpr (by omega)) hqR_pos
  set tA : ℝ := A ^ (1 / (r : ℝ))
  have hαmin : (0 : ℝ) < (p : ℝ) / (2 * (q : ℝ)) := by positivity
  rcases rpow_lower_eps (by omega : 1 ≤ r) hA_pos (show 0 < ε / (2 * (r : ℝ)) by positivity) with
    ⟨δA, hδA, hδA_spec⟩
  set C : ℝ := (r : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  have hopt := eventually_optimal_bounds hr hαmin p hq_pos hα_ev
  have hlim_sm : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)| < δA / (2 * C) := by
    rcases (Metric.tendsto_atTop.mp hlim) (δA / (2 * C)) (by positivity) with ⟨N₀, hN₀⟩
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN => ?_⟩
    have h := hN₀ N hN
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hB_big := eventually_rpow_inv_gt (by omega : 1 ≤ r)
    (max 1 (max (2 * C / δA) (2 * (u : ℝ) / ε)))
  have hN2 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := Filter.eventually_atTop.mpr ⟨2, fun _ h => h⟩
  filter_upwards [hopt, hα_ev, hlim_sm, hB_big, hN2] with
    N ⟨hαirrN, b, _hb1, hbd, hD_le, _, hproj⟩ ⟨hαlo, hαhi, _⟩ hsm hBN hN2
  set B := (N : ℝ) ^ (1 / (r : ℝ))
  have hB_gt1 : 1 < B := lt_of_le_of_lt (le_max_left _ _) hBN
  have hB_pos : 0 < B := by linarith
  have hBr : B ^ r = (N : ℝ) := rpow_inv_pow (Nat.cast_nonneg N) (by omega)
  have hBu : B * B ^ u = (N : ℝ) := by rw [← pow_succ', hur, hBr]
  have hBu_ge_B : B ≤ B ^ u := by
    cases hu_eq : u with
    | zero => omega
    | succ k =>
      have : 1 ≤ B ^ k := one_le_pow₀ (by linarith)
      rw [pow_succ']; nlinarith
  set D := rotationCost r N (α N)
  set s := D - b
  set h := BatchCapacity.capacity u s
  have hE_err :=
    maxApproxError_div_le hN2 (lt_of_lt_of_le hαmin hαlo) (by linarith) hαirrN p hq_pos
  have hprojR : (N : ℝ) * A ≤ (b : ℝ) * (h : ℝ) +
      (b : ℝ) * ((maxApproxError N (α N) hαirrN p q : ℝ) / (q : ℝ)) := by
    have hpR : (N : ℝ) * (m : ℝ) ≤
        (b : ℝ) * ((q : ℝ) * (h : ℝ) + (maxApproxError N (α N) hαirrN p q : ℝ)) := by
      exact_mod_cast hproj
    have hdiv := div_le_div_of_nonneg_right hpR (le_of_lt hqR_pos)
    have hL : (N : ℝ) * (m : ℝ) / (q : ℝ) = (N : ℝ) * A := by dsimp only [A]; ring
    have hR : (b : ℝ) * ((q : ℝ) * (h : ℝ) + (maxApproxError N (α N) hαirrN p q : ℝ)) / (q : ℝ) =
        (b : ℝ) * (h : ℝ) + (b : ℝ) * ((maxApproxError N (α N) hαirrN p q : ℝ) / (q : ℝ)) := by
      field_simp [ne_of_gt hqR_pos]
    linarith
  have hb_le : (b : ℝ) ≤ C * B := le_trans (Nat.cast_le.mpr hbd) hD_le
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have herr_N : (b : ℝ) * ((maxApproxError N (α N) hαirrN p q : ℝ) / (q : ℝ)) / (N : ℝ) ≤ δA := by
    have h1 : (b : ℝ) * ((maxApproxError N (α N) hαirrN p q : ℝ) / (q : ℝ)) ≤
        (C * B) * ((N : ℝ) * |α N - (p : ℝ) / (q : ℝ)| + 1) :=
      mul_le_mul hb_le hE_err (by positivity) (by positivity)
    have h2 : (C * B) * ((N : ℝ) * |α N - (p : ℝ) / (q : ℝ)| + 1) / (N : ℝ) =
        C * (B * |α N - (p : ℝ) / (q : ℝ)|) + C / B ^ u := by
      rw [← hBu]; field_simp [ne_of_gt hB_pos, ne_of_gt (pow_pos hB_pos u)]
    have h3 : C * (B * |α N - (p : ℝ) / (q : ℝ)|) ≤ δA / 2 := by
      have := mul_le_mul_of_nonneg_left (le_of_lt hsm) (le_of_lt hC_pos)
      have hsimp : C * (δA / (2 * C)) = δA / 2 := by field_simp [ne_of_gt hC_pos]
      linarith
    have h4 : C / B ^ u ≤ δA / 2 := by
      have hB2 : 2 * C / δA < B :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hBN
      have hmul : 2 * C < B * δA := by
        have := mul_lt_mul_of_pos_right hB2 hδA
        rwa [div_mul_cancel₀ _ (ne_of_gt hδA)] at this
      rw [div_le_iff₀ (pow_pos hB_pos u)]
      nlinarith
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hNpos)
    linarith
  have hbh_div : A - δA ≤ ((b : ℝ) * (h : ℝ)) / (N : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hprojR (le_of_lt hNpos)
    rw [mul_div_cancel_left₀ A (ne_of_gt hNpos), add_div] at hdiv
    linarith
  have hcap := capacity_cast_le_pow hu s
  have ham := mul_pow_le_arith_pow (Nat.cast_nonneg b)
    (by positivity : 0 ≤ 1 + (s : ℝ) / (u : ℝ)) u
  have hsum : (b : ℝ) + (u : ℝ) * (1 + (s : ℝ) / (u : ℝ)) = (D : ℝ) + (u : ℝ) := by
    have hsb : (b : ℝ) + (s : ℝ) = (D : ℝ) := by exact_mod_cast Nat.add_sub_of_le hbd
    field_simp [ne_of_gt hu_pos]; linarith
  have hurR : (u : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hur
  rw [hsum, hurR, hur] at ham
  have hbh_le : (b : ℝ) * (h : ℝ) ≤ (((D : ℝ) + (u : ℝ)) / (r : ℝ)) ^ r :=
    le_trans (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg b)) ham
  have hpow_ge : A - δA ≤ (((D : ℝ) + (u : ℝ)) / ((r : ℝ) * B)) ^ r := by
    have heq : ((((D : ℝ) + (u : ℝ)) / (r : ℝ)) ^ r) / (N : ℝ) =
        (((D : ℝ) + (u : ℝ)) / ((r : ℝ) * B)) ^ r := by
      rw [← hBr, ← div_pow, div_div]
    rw [← heq]
    exact le_trans hbh_div (div_le_div_of_nonneg_right hbh_le (le_of_lt hNpos))
  have hge_rp := hδA_spec ((((D : ℝ) + (u : ℝ)) / ((r : ℝ) * B)) ^ r) hpow_ge
  rw [pow_rpow_inv (by positivity) (by omega : 1 ≤ r)] at hge_rp
  have hmul := mul_lt_mul_of_pos_left hge_rp hr_pos
  have hL : (r : ℝ) * (tA - ε / (2 * (r : ℝ))) = (r : ℝ) * tA - ε / 2 := by
    field_simp [ne_of_gt hr_pos]
  have hR : (r : ℝ) * (((D : ℝ) + (u : ℝ)) / ((r : ℝ) * B)) = (D : ℝ) / B + (u : ℝ) / B := by
    field_simp [ne_of_gt hr_pos, ne_of_gt hB_pos]
  have huB : (u : ℝ) / B < ε / 2 := by
    have hBu' : 2 * (u : ℝ) / ε < B :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hBN
    rw [div_lt_iff₀ hB_pos]
    have := mul_lt_mul_of_pos_left hBu' (show 0 < ε / 2 by linarith)
    have hsimp : (ε / 2) * (2 * (u : ℝ) / ε) = (u : ℝ) := by field_simp [ne_of_gt hε]
    linarith
  linarith

private lemma rational_eventually_upper {r p q : ℕ} (hr : 2 ≤ r)
    (hp : 0 < p) (hpq : 2 * p < q) (hcop : Nat.Coprime p q) {α : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hα_ev : ∀ᶠ N in atTop, (p : ℝ) / (2 * (q : ℝ)) ≤ α N ∧ α N < 1 / 2 ∧ Irrational (α N))
    (hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds 0)) :
    ∀ᶠ N in atTop,
      (rotationCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) <
        (r : ℝ) * ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) ^ (1 / (r : ℝ)) + ε := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hur : u + 1 = r := by omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hq3 : 3 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  set m : ℕ := (q + 1) / 2
  set A : ℝ := (m : ℝ) / (q : ℝ)
  have hA_pos : 0 < A := div_pos (Nat.cast_pos.mpr (by omega)) hqR_pos
  set tA : ℝ := A ^ (1 / (r : ℝ))
  have htA_pos : 0 < tA := Real.rpow_pos_of_pos hA_pos _
  have hαmin : (0 : ℝ) < (p : ℝ) / (2 * (q : ℝ)) := by positivity
  set X : ℝ := A / tA
  have hX_pos : 0 < X := div_pos hA_pos htA_pos
  have hX_rpow : X ^ (1 / (u : ℝ)) = tA := by
    have hX_eq : X = tA ^ u := by
      have htA_r : tA ^ r = A := rpow_inv_pow (le_of_lt hA_pos) (by omega)
      dsimp only [X]; rw [← htA_r, ← hur, pow_succ']; field_simp [ne_of_gt htA_pos]
    rw [hX_eq, pow_rpow_inv (le_of_lt htA_pos) hu]
  rcases rpow_upper_eps hu hX_pos (show 0 < ε / (2 * (u : ℝ)) by positivity) with
    ⟨δX, hδX, hδX_spec⟩
  set δ : ℝ := min (1 / 4) (tA * δX)
  have hδ : 0 < δ := by positivity
  let b : ℕ → ℕ := fun N =>
    Classical.choose (exists_cong_in_block hq_pos hcop ⌊tA * (N : ℝ) ^ (1 / (r : ℝ))⌋₊
      (q / 2) (by omega))
  have hb_spec : ∀ N : ℕ,
      ⌊tA * (N : ℝ) ^ (1 / (r : ℝ))⌋₊ ≤ b N ∧
      b N < ⌊tA * (N : ℝ) ^ (1 / (r : ℝ))⌋₊ + q ∧
      (b N * p) % q = q / 2 := fun N =>
    Classical.choose_spec (exists_cong_in_block hq_pos hcop ⌊tA * (N : ℝ) ^ (1 / (r : ℝ))⌋₊
      (q / 2) (by omega))
  have hb_lim := tendsto_block_div_B (by omega : 1 ≤ r) htA_pos
    (fun N => ⟨(hb_spec N).1, (hb_spec N).2.1⟩)
  have hfrac : ∀ᶠ N in atTop,
      max (Int.fract ((b N : ℝ) * α N)) (1 - Int.fract ((b N : ℝ) * α N)) ≤ A + δ := by
    have hb_bdd : ∀ᶠ N in atTop, (b N : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) < tA + 1 := by
      rcases (Metric.tendsto_atTop.mp hb_lim) 1 (by norm_num) with ⟨N₀, hN₀⟩
      rw [Filter.eventually_atTop]
      exact ⟨N₀, fun N hN => by have := hN₀ N hN; rw [Real.dist_eq, abs_lt] at this; linarith⟩
    have hlim_sm : ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)| < δ / (tA + 1) := by
      rcases (Metric.tendsto_atTop.mp hlim) (δ / (tA + 1)) (by positivity) with ⟨N₀, hN₀⟩
      rw [Filter.eventually_atTop]
      refine ⟨N₀, fun N hN => ?_⟩
      have := hN₀ N hN; rw [Real.dist_eq, sub_zero] at this
      exact lt_of_le_of_lt (le_abs_self _) this
    have hB_pos_ev := eventually_rpow_inv_gt (by omega : 1 ≤ r) (0 : ℝ)
    filter_upwards [hb_bdd, hlim_sm, hB_pos_ev] with N hbb hsm hBpos
    set B := (N : ℝ) ^ (1 / (r : ℝ))
    have herr : |(b N : ℝ) * (α N - (p : ℝ) / (q : ℝ))| < δ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (b N))]
      have hb_eq : (b N : ℝ) = ((b N : ℝ) / B) * B := (div_mul_cancel₀ _ (ne_of_gt hBpos)).symm
      rw [hb_eq, mul_assoc]
      have h1 : ((b N : ℝ) / B) * (B * |α N - (p : ℝ) / (q : ℝ)|) ≤
          (tA + 1) * (B * |α N - (p : ℝ) / (q : ℝ)|) :=
        mul_le_mul_of_nonneg_right (le_of_lt hbb) (by positivity)
      have h2 : (tA + 1) * (B * |α N - (p : ℝ) / (q : ℝ)|) < (tA + 1) * (δ / (tA + 1)) :=
        mul_lt_mul_of_pos_left hsm (by positivity)
      rw [mul_div_cancel₀ _ (ne_of_gt (by positivity : (0 : ℝ) < tA + 1))] at h2
      exact lt_of_le_of_lt h1 h2
    have hdm : q * ((b N * p) / q) + q / 2 = b N * p := by
      rw [← (hb_spec N).2.2]; exact Nat.div_add_mod (b N * p) q
    set Q : ℕ := (b N * p) / q
    have hsplit : (b N : ℝ) * α N =
        (((q / 2 : ℕ) : ℝ) / (q : ℝ) + (b N : ℝ) * (α N - (p : ℝ) / (q : ℝ))) +
        ((Q : ℤ) : ℝ) := by
      have hdmR : (q : ℝ) * (Q : ℝ) + ((q / 2 : ℕ) : ℝ) = (b N : ℝ) * (p : ℝ) := by
        exact_mod_cast hdm
      push_cast; field_simp [ne_of_gt hqR_pos]; linarith
    rw [hsplit, fract_add_int]
    have hq2_lo : (1 / 3 : ℝ) ≤ ((q / 2 : ℕ) : ℝ) / (q : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hqR_pos]
      have h : (q : ℝ) ≤ 3 * ((q / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show q ≤ 3 * (q / 2) by omega)
      linarith
    have hq2_hi : ((q / 2 : ℕ) : ℝ) / (q : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hqR_pos (by norm_num)]
      have h : 2 * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (show 2 * (q / 2) ≤ q by omega)
      linarith
    have hq2_sum : ((q / 2 : ℕ) : ℝ) / (q : ℝ) + A = 1 := by
      dsimp only [A, m]; rw [← add_div, div_eq_one_iff_eq (ne_of_gt hqR_pos)]
      exact_mod_cast (show q / 2 + (q + 1) / 2 = q by omega)
    have hq2_le_A : ((q / 2 : ℕ) : ℝ) / (q : ℝ) ≤ A := by
      dsimp only [A, m]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (le_of_lt hqR_pos)
    have habs := abs_lt.mp herr
    have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
    have hfl : ⌊((q / 2 : ℕ) : ℝ) / (q : ℝ) + (b N : ℝ) * (α N - (p : ℝ) / (q : ℝ))⌋ = 0 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hfr : Int.fract (((q / 2 : ℕ) : ℝ) / (q : ℝ) + (b N : ℝ) * (α N - (p : ℝ) / (q : ℝ))) =
        ((q / 2 : ℕ) : ℝ) / (q : ℝ) + (b N : ℝ) * (α N - (p : ℝ) / (q : ℝ)) := by
      change _ - (⌊((q / 2 : ℕ) : ℝ) / (q : ℝ) + (b N : ℝ) * (α N - (p : ℝ) / (q : ℝ))⌋ : ℝ) = _
      rw [hfl]; simp
    rw [hfr]; exact max_le (by linarith) (by linarith)
  have hup := eventually_upper_from_grid_choice hr hαmin htA_pos (by positivity : 0 < A + δ)
    (by positivity : 0 < ε / 2) hα_ev hb_lim hfrac
  have hA_X : (A + δ) / tA ≤ X + δX := by
    dsimp only [X]; rw [add_div]
    have : δ / tA ≤ δX :=
      (div_le_iff₀ htA_pos).mpr (by rw [mul_comm δX tA]; exact min_le_right _ _)
    linarith
  have hrp_lt := hδX_spec ((A + δ) / tA) (by positivity) hA_X
  rw [hX_rpow] at hrp_lt
  have hfinal : tA + (u : ℝ) * ((A + δ) / tA) ^ (1 / (u : ℝ)) + ε / 2 < (r : ℝ) * tA + ε := by
    have hurR : (u : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hur
    have hrt : tA + (u : ℝ) * tA = (r : ℝ) * tA := by rw [← hurR]; ring
    have hmul := mul_lt_mul_of_pos_left hrp_lt hu_pos
    have hsimp : (u : ℝ) * (tA + ε / (2 * (u : ℝ))) = (u : ℝ) * tA + ε / 2 := by
      field_simp [ne_of_gt hu_pos]
    linarith
  filter_upwards [hup] with N hN
  exact lt_trans hN hfinal

/-- Equation (4): For reduced `0 < p / q < 1 / 2`, `r ≥ 2`, and irrational slopes `α_N`
satisfying `N^(1 / r) * |α_N - p / q| → 0`,
`D_r(N, α_N) / N^(1 / r) → r * (⌈q / 2⌉ / q)^(1 / r)`. -/
theorem tendsto_rotationCost_div_rpow_rational {r p q : ℕ} (hr : 2 ≤ r)
    (hp : 0 < p) (hpq : 2 * p < q) (hcop : Nat.Coprime p q)
    {α : ℕ → ℝ}
    (hαirr : ∀ᶠ N in atTop, Irrational (α N))
    (hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (rotationCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)))
      atTop (nhds ((r : ℝ) * ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) ^ (1 / (r : ℝ)))) := by
  have hα_int := eventually_alpha_in_interval (by omega : 1 ≤ r) hp hpq hlim
  have hα_ev : ∀ᶠ N in atTop, (p : ℝ) / (2 * (q : ℝ)) ≤ α N ∧ α N < 1 / 2 ∧ Irrational (α N) := by
    filter_upwards [hα_int, hαirr] with N ⟨h1, h2⟩ hirr
    exact ⟨h1, h2, hirr⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlo := rational_eventually_lower hr hp hpq hε hα_ev hlim
  have hhi := rational_eventually_upper hr hp hpq hcop hε hα_ev hlim
  rcases Filter.eventually_atTop.mp (hlo.and hhi) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨h1, h2⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ## Section 7: Equation (10) — Leaving an Odd Rational Slope (Detuning) -/

/-- The manuscript's trade-off function `g_c(t) = max(1 / (2 t), A / t - c)`. -/
noncomputable def detuningG (q : ℕ) (c t : ℝ) : ℝ :=
  max (1 / (2 * t)) (((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) / t - c)

/-- The limiting objective `t + (r - 1) * g_c(t)^(1 / (r - 1))` from Eq. (10). -/
noncomputable def detuningObj (r q : ℕ) (c t : ℝ) : ℝ :=
  t + ((r - 1 : ℕ) : ℝ) * (detuningG q c t) ^ (1 / ((r - 1 : ℕ) : ℝ))

/-- The minimum value `min_{t > 0} [t + (r - 1) * g_c(t)^(1 / (r - 1))]`. -/
noncomputable def detuningMin (r q : ℕ) (c : ℝ) : ℝ :=
  sInf (detuningObj r q c '' Set.Ioi (0 : ℝ))

lemma detuningObj_nonneg {r q : ℕ} (c : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ detuningObj r q c t := by
  unfold detuningObj detuningG
  have hg : 0 ≤ max (1 / (2 * t)) (((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) / t - c) :=
    le_trans (by positivity) (le_max_left _ _)
  exact add_nonneg (le_of_lt ht) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hg _))

lemma detuning_bddBelow (r q : ℕ) (c : ℝ) :
    BddBelow (detuningObj r q c '' Set.Ioi (0 : ℝ)) :=
  ⟨0, fun _ ⟨_t, ht, hEq⟩ => hEq ▸ detuningObj_nonneg c ht⟩

lemma detuning_nonempty (r q : ℕ) (c : ℝ) :
    (detuningObj r q c '' Set.Ioi (0 : ℝ)).Nonempty :=
  ⟨detuningObj r q c 1, 1, by norm_num, rfl⟩

lemma detuningMin_le {r q : ℕ} (c : ℝ) {t : ℝ} (ht : 0 < t) :
    detuningMin r q c ≤ detuningObj r q c t :=
  csInf_le (detuning_bddBelow r q c) ⟨t, ht, rfl⟩

/-- Attainment of `detuningMin r q c` at a positive minimizer `t* > 0`. -/
theorem detuningMin_attained {r q : ℕ} (hr : 2 ≤ r) (_hq : 0 < q) (c : ℝ) :
    ∃ t ∈ Set.Ioi (0 : ℝ), detuningObj r q c t = detuningMin r q c ∧
      IsMinOn (detuningObj r q c) (Set.Ioi (0 : ℝ)) t := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  set V : ℝ := detuningObj r q c 1
  have hV_pos : 0 < V := by
    have : (1 : ℝ) ≤ V := by
      unfold V detuningObj detuningG
      have hg : 0 ≤ max (1 / (2 * 1)) (((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) / 1 - c) :=
        le_trans (by norm_num) (le_max_left _ _)
      linarith [mul_nonneg (Nat.cast_nonneg u) (Real.rpow_nonneg hg (1 / (u : ℝ)))]
    linarith
  set t_hi : ℝ := max 1 V + 1
  set t_lo : ℝ := min (1 / 2) (1 / (2 * (V / (u : ℝ) + 1) ^ u))
  have ht_lo_pos : 0 < t_lo := by positivity
  have ht_lo_le1 : t_lo ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have h1_le_hi : 1 ≤ t_hi := by linarith [le_max_left 1 V]
  have hcont : ContinuousOn (detuningObj r q c) (Set.Icc t_lo t_hi) := by
    unfold detuningObj detuningG
    have hne : ∀ x ∈ Set.Icc t_lo t_hi, x ≠ 0 :=
      fun x hx => ne_of_gt (lt_of_lt_of_le ht_lo_pos hx.1)
    have h2ne : ∀ x ∈ Set.Icc t_lo t_hi, (2 : ℝ) * x ≠ 0 := fun x hx =>
      mul_ne_zero (by norm_num) (hne x hx)
    let g1 : ℝ → ℝ := fun x => 1 / (2 * x)
    let g2 : ℝ → ℝ := fun x => ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) / x - c
    have hg1 : ContinuousOn g1 (Set.Icc t_lo t_hi) := by
      dsimp only [g1]
      exact continuousOn_const.div (continuousOn_const.mul continuousOn_id) h2ne
    have hg2 : ContinuousOn g2 (Set.Icc t_lo t_hi) := by
      dsimp only [g2]
      exact (continuousOn_const.div continuousOn_id hne).sub continuousOn_const
    have hg : ContinuousOn (fun x : ℝ => max (g1 x) (g2 x)) (Set.Icc t_lo t_hi) := by
      have hmax_eq : (fun x : ℝ => max (g1 x) (g2 x)) =
          (fun x : ℝ =>
            (g1 x + g2 x + ((g1 x - g2 x) * (g1 x - g2 x)) ^ (1 / ((2 : ℕ) : ℝ))) / 2) := by
        funext x
        have hsq : (g1 x - g2 x) * (g1 x - g2 x) = |g1 x - g2 x| ^ 2 := by
          rcases le_or_gt 0 (g1 x - g2 x) with h | h
          · rw [abs_of_nonneg h]; ring
          · rw [abs_of_neg h]; ring
        rw [hsq, pow_rpow_inv (abs_nonneg (g1 x - g2 x)) (by norm_num : 1 ≤ 2)]
        rcases le_or_gt 0 (g1 x - g2 x) with h | h
        · rw [max_eq_left (by linarith), abs_of_nonneg h]; ring
        · rw [max_eq_right (by linarith), abs_of_neg h]; ring
      rw [hmax_eq]
      have hsq_cont : ContinuousOn
          (fun x : ℝ => ((g1 x - g2 x) * (g1 x - g2 x)) ^ (1 / ((2 : ℕ) : ℝ)))
          (Set.Icc t_lo t_hi) :=
        ((hg1.sub hg2).mul (hg1.sub hg2)).rpow_const
          (fun _ _ => Or.inr (div_nonneg zero_le_one (Nat.cast_nonneg 2)))
      exact ((hg1.add hg2).add hsq_cont).div continuousOn_const
        (fun _ _ => (by norm_num : (2 : ℝ) ≠ 0))
    have hgrp : ContinuousOn
        (fun x : ℝ => (max (g1 x) (g2 x)) ^ (1 / ((r - 1 : ℕ) : ℝ)))
        (Set.Icc t_lo t_hi) :=
      hg.rpow_const (fun _ _ => Or.inr (div_nonneg zero_le_one (Nat.cast_nonneg (r - 1))))
    exact continuousOn_id.add (continuousOn_const.mul hgrp)
  rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_trans ht_lo_le1 h1_le_hi)) hcont
    with
    ⟨t_star, ht_mem, ht_min⟩
  have ht_star_pos : 0 < t_star := lt_of_lt_of_le ht_lo_pos ht_mem.1
  have h1_mem : (1 : ℝ) ∈ Set.Icc t_lo t_hi := ⟨ht_lo_le1, h1_le_hi⟩
  have hstar_le_V : detuningObj r q c t_star ≤ V := ht_min h1_mem
  have hglobal : IsMinOn (detuningObj r q c) (Set.Ioi (0 : ℝ)) t_star := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    change detuningObj r q c t_star ≤ detuningObj r q c t
    by_cases hhi : t_hi < t
    · have hobj_ge : t ≤ detuningObj r q c t := by
        unfold detuningObj detuningG
        have hg : 0 ≤ max (1 / (2 * t)) (((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) / t - c) :=
          le_trans (by positivity) (le_max_left _ _)
        linarith [mul_nonneg (Nat.cast_nonneg u) (Real.rpow_nonneg hg (1 / (u : ℝ)))]
      have : V < t := lt_of_le_of_lt (by linarith [le_max_right 1 V]) hhi
      linarith
    · by_cases hlo : t < t_lo
      · have h2t : 2 * t < 1 / (V / (u : ℝ) + 1) ^ u := by
          have hle : t_lo ≤ 1 / (2 * (V / (u : ℝ) + 1) ^ u) := min_le_right _ _
          have : t < 1 / (2 * (V / (u : ℝ) + 1) ^ u) := lt_of_lt_of_le hlo hle
          have hpos : 0 < (V / (u : ℝ) + 1) ^ u := by positivity
          rw [lt_div_iff₀ (by positivity)] at this
          rw [lt_div_iff₀ hpos]
          linarith
        have hgt_pow : (V / (u : ℝ) + 1) ^ u < 1 / (2 * t) := by
          rw [lt_div_iff₀ (by positivity)]
          have hpos : 0 < (V / (u : ℝ) + 1) ^ u := by positivity
          have := (lt_div_iff₀ hpos).mp h2t
          linarith
        have hg_gt : (V / (u : ℝ) + 1) ^ u < detuningG q c t :=
          lt_of_lt_of_le hgt_pow (le_max_left _ _)
        have hrp := Real.rpow_lt_rpow (by positivity) hg_gt (by positivity : (0 : ℝ) < 1 / (u : ℝ))
        rw [pow_rpow_inv (by positivity) hu] at hrp
        have hmul := mul_lt_mul_of_pos_left hrp hu_pos
        have hsimp : (u : ℝ) * (V / (u : ℝ) + 1) = V + (u : ℝ) := by
          field_simp [ne_of_gt hu_pos]
        have : V < detuningObj r q c t := by
          change V < t + (u : ℝ) * (detuningG q c t) ^ (1 / (u : ℝ))
          linarith
        linarith
      · exact ht_min ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩
  refine ⟨t_star, ht_star_pos, ?_, hglobal⟩
  apply le_antisymm
  · exact le_csInf (detuning_nonempty r q c) (fun _ ⟨t, ht, hEq⟩ => hEq ▸ hglobal ht)
  · exact detuningMin_le c ht_star_pos

private lemma odd_A_sub_half {q : ℕ} (hq : 0 < q) (hodd : Odd q) :
    ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) - 1 / 2 = 1 / (2 * (q : ℝ)) := by
  rcases hodd with ⟨k, rfl⟩
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [h1]
  have hq0 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hq0]
  ring

private lemma detuning_eventually_lower {r p q : ℕ} (hr : 2 ≤ r)
    (hp : 0 < p) (hpq : 2 * p < q) {c ε : ℝ} (hε : 0 < ε)
    {α : ℕ → ℝ}
    (hα_ev : ∀ᶠ N in atTop, (p : ℝ) / (2 * (q : ℝ)) ≤ α N ∧ α N < 1 / 2 ∧ Irrational (α N))
    (hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds c)) :
    ∀ᶠ N in atTop,
      detuningMin r q c - ε < (rotationCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hur : u + 1 = r := by omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  set m : ℕ := (q + 1) / 2
  set A : ℝ := (m : ℝ) / (q : ℝ)
  have hαmin : (0 : ℝ) < (p : ℝ) / (2 * (q : ℝ)) := by positivity
  set δ : ℝ := (ε / (4 * (u : ℝ))) ^ u
  have hδ_pos : 0 < δ := by positivity
  have hδ_rp : (u : ℝ) * δ ^ (1 / (u : ℝ)) = ε / 4 := by
    dsimp only [δ]; rw [pow_rpow_inv (by positivity) hu]; field_simp [ne_of_gt hu_pos]
  have hopt := eventually_optimal_bounds hr hαmin p hq_pos hα_ev
  have hlim_hi : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)| < c + δ / 2 := by
    rcases (Metric.tendsto_atTop.mp hlim) (δ / 2) (by positivity) with ⟨N₀, hN₀⟩
    rw [Filter.eventually_atTop]
    exact ⟨N₀, fun N hN => by have := hN₀ N hN; rw [Real.dist_eq, abs_lt] at this; linarith⟩
  have hB_big := eventually_rpow_inv_gt (by omega : 1 ≤ r)
    (max 1 (max (2 / δ) (2 * (u : ℝ) / ε)))
  have hN2 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := Filter.eventually_atTop.mpr ⟨2, fun _ h => h⟩
  filter_upwards [hopt, hα_ev, hlim_hi, hB_big, hN2] with
    N ⟨hαirrN, b, hb1, hbd, _, hbasic, hproj⟩ ⟨hαlo, hαhi, _⟩ hcN hBN hN2
  set B := (N : ℝ) ^ (1 / (r : ℝ))
  have hB_gt1 : 1 < B := lt_of_le_of_lt (le_max_left _ _) hBN
  have hB_pos : 0 < B := by linarith
  have hBr : B ^ r = (N : ℝ) := rpow_inv_pow (Nat.cast_nonneg N) (by omega)
  have hBu : B * B ^ u = (N : ℝ) := by rw [← pow_succ', hur, hBr]
  have hBu_ge_B : B ≤ B ^ u := by
    cases hu_eq : u with
    | zero => omega
    | succ k => have : 1 ≤ B ^ k := one_le_pow₀ (by linarith); rw [pow_succ']; nlinarith
  set D := rotationCost r N (α N)
  set s := D - b
  set h := BatchCapacity.capacity u s
  set tN : ℝ := (b : ℝ) / B
  have hbposR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have htN_pos : 0 < tN := div_pos hbposR hB_pos
  have h1 : 1 / (2 * tN) ≤ (h : ℝ) / B ^ u := by
    have hbasicR : (N : ℝ) ≤ 2 * (b : ℝ) * (h : ℝ) := by exact_mod_cast hbasic
    dsimp only [tN]; rw [div_le_div_iff₀ (by positivity) (pow_pos hB_pos u)]
    have hR : (h : ℝ) * (2 * ((b : ℝ) / B)) = (2 * (b : ℝ) * (h : ℝ)) / B := by ring
    rw [one_mul, hR, le_div_iff₀ hB_pos]; linarith
  have hE_err :=
    maxApproxError_div_le hN2 (lt_of_lt_of_le hαmin hαlo) (by linarith) hαirrN p hq_pos
  have hinv_Bu : 1 / B ^ u < δ / 2 := by
    have hBδ : 2 / δ < B := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hBN
    have hmul : 2 < B * δ := by
      have := mul_lt_mul_of_pos_right hBδ hδ_pos
      rwa [div_mul_cancel₀ _ (ne_of_gt hδ_pos)] at this
    rw [div_lt_iff₀ (pow_pos hB_pos u)]; nlinarith
  have h2 : A / tN - (c + δ) ≤ (h : ℝ) / B ^ u := by
    have hpR : (N : ℝ) * (m : ℝ) ≤
        (b : ℝ) * ((q : ℝ) * (h : ℝ) + (maxApproxError N (α N) hαirrN p q : ℝ)) := by
      exact_mod_cast hproj
    have hdiv :=
      div_le_div_of_nonneg_right hpR (by positivity : (0 : ℝ) ≤ (b : ℝ) * (q : ℝ) * B ^ u)
    have hL : (N : ℝ) * (m : ℝ) / ((b : ℝ) * (q : ℝ) * B ^ u) = A / tN := by
      dsimp only [A, tN]; rw [← hBu]
      field_simp [ne_of_gt hbposR, ne_of_gt hqR_pos, ne_of_gt hB_pos, ne_of_gt (pow_pos hB_pos u)]
    have hR : (b : ℝ) * ((q : ℝ) * (h : ℝ) + (maxApproxError N (α N) hαirrN p q : ℝ)) /
        ((b : ℝ) * (q : ℝ) * B ^ u) =
        (h : ℝ) / B ^ u + ((maxApproxError N (α N) hαirrN p q : ℝ) / (q : ℝ)) / B ^ u := by
      field_simp [ne_of_gt hbposR, ne_of_gt hqR_pos, ne_of_gt (pow_pos hB_pos u)]
    have hE_Bu : ((maxApproxError N (α N) hαirrN p q : ℝ) / (q : ℝ)) / B ^ u ≤
        B * |α N - (p : ℝ) / (q : ℝ)| + 1 / B ^ u := by
      have := div_le_div_of_nonneg_right hE_err (pow_nonneg (le_of_lt hB_pos) u)
      rw [add_div, ← hBu] at this
      have hcancel : B * B ^ u * |α N - (p : ℝ) / (q : ℝ)| / B ^ u =
          B * |α N - (p : ℝ) / (q : ℝ)| := by field_simp [ne_of_gt (pow_pos hB_pos u)]
      linarith
    linarith
  have hg_le : detuningG q (c + δ) tN ≤ (h : ℝ) / B ^ u := max_le h1 h2
  have hcap_lb := capacity_rpow_lower_bound hu s hB_pos
  have hg_nonneg : 0 ≤ detuningG q (c + δ) tN := le_trans (by positivity) (le_max_left _ _)
  have hrp_mono := Real.rpow_le_rpow hg_nonneg hg_le (by positivity : (0 : ℝ) ≤ 1 / (u : ℝ))
  have hD_split : (D : ℝ) / B = tN + (s : ℝ) / B := by
    have hsb : (b : ℝ) + (s : ℝ) = (D : ℝ) := by exact_mod_cast Nat.add_sub_of_le hbd
    dsimp only [tN]; rw [← add_div, hsb]
  have hobj_shift : detuningObj r q c tN ≤ detuningObj r q (c + δ) tN + ε / 4 := by
    have hg_shift : detuningG q c tN ≤ detuningG q (c + δ) tN + δ := by
      unfold detuningG
      apply max_le
      · exact le_trans (le_max_left _ _) (by linarith)
      · have := le_max_right (1 / (2 * tN)) (A / tN - (c + δ)); linarith
    have h1u : 1 / (u : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hu) (le_of_lt hu_pos)
    have hsub := rpow_add_le_add_rpow hg_nonneg (le_of_lt hδ_pos) (by positivity) h1u
    have hrp_le : detuningG q c tN ^ (1 / (u : ℝ)) ≤
        detuningG q (c + δ) tN ^ (1 / (u : ℝ)) + δ ^ (1 / (u : ℝ)) :=
      le_trans (Real.rpow_le_rpow (le_trans (by positivity) (le_max_left _ _))
        hg_shift (by positivity)) hsub
    change tN + (u : ℝ) * detuningG q c tN ^ (1 / (u : ℝ)) ≤
      tN + (u : ℝ) * detuningG q (c + δ) tN ^ (1 / (u : ℝ)) + ε / 4
    have hscaled := mul_le_mul_of_nonneg_left hrp_le (le_of_lt hu_pos)
    rw [mul_add, hδ_rp] at hscaled; rw [add_assoc]; exact add_le_add le_rfl hscaled
  have hmin_le : detuningMin r q c ≤ detuningObj r q c tN := detuningMin_le c htN_pos
  have huB : (u : ℝ) / B < ε / 2 := by
    have hBu' : 2 * (u : ℝ) / ε < B :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hBN
    rw [div_lt_iff₀ hB_pos]
    have := mul_lt_mul_of_pos_left hBu' (show 0 < ε / 2 by linarith)
    have hsimp : (ε / 2) * (2 * (u : ℝ) / ε) = (u : ℝ) := by field_simp [ne_of_gt hε]
    linarith
  have hD_ge : detuningObj r q (c + δ) tN - (u : ℝ) / B ≤ (D : ℝ) / B := by
    unfold detuningObj; have := mul_le_mul_of_nonneg_left hrp_mono (le_of_lt hu_pos); linarith
  linarith

private lemma detuning_eventually_upper {r p q : ℕ} (hr : 2 ≤ r)
    (hp : 0 < p) (hpq : 2 * p < q) (hcop : Nat.Coprime p q) (hodd : Odd q)
    {c ε : ℝ} (hc0 : 0 ≤ c) (hε : 0 < ε)
    (hcmax : c ≤ 1 / (2 * (q : ℝ) * (1 / 2 : ℝ) ^ (1 / (r : ℝ))))
    {α : ℕ → ℝ} (hαirr : ∀ᶠ N in atTop, Irrational (α N))
    (hα_ev : ∀ᶠ N in atTop, (p : ℝ) / (2 * (q : ℝ)) ≤ α N ∧ α N < 1 / 2 ∧ Irrational (α N))
    (hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds c)) :
    ∀ᶠ N in atTop,
      (rotationCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) < detuningMin r q c + ε := by
  set u : ℕ := r - 1
  have hu : 1 ≤ u := by omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hq3 : 3 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  set m : ℕ := (q + 1) / 2
  set A : ℝ := (m : ℝ) / (q : ℝ)
  have hA_half : A - 1 / 2 = 1 / (2 * (q : ℝ)) := odd_A_sub_half hq_pos hodd
  have hαmin : (0 : ℝ) < (p : ℝ) / (2 * (q : ℝ)) := by positivity
  rcases exists_lt_of_csInf_lt (detuning_nonempty r q c) (show detuningMin r q c <
      detuningMin r q c + ε / 2 by linarith) with ⟨_, ⟨t', ht'0, rfl⟩, ht'_lt⟩
  rw [Set.mem_Ioi] at ht'0
  have hex_t : ∃ t : ℝ, 0 < t ∧ t * c ≤ 1 / (2 * (q : ℝ)) ∧
      detuningObj r q c t < detuningMin r q c + ε / 2 := by
    rcases eq_or_lt_of_le hc0 with rfl | hcpos
    · exact ⟨t', ht'0, by simp, ht'_lt⟩
    · set T : ℝ := 1 / (2 * (q : ℝ) * c)
      have hT_pos : 0 < T := by positivity
      have hTc : T * c = 1 / (2 * (q : ℝ)) := by
        dsimp only [T]; field_simp [ne_of_gt hqR_pos, ne_of_gt hcpos]
      by_cases hleT : t' ≤ T
      · exact ⟨t', ht'0, by nlinarith, ht'_lt⟩
      · have hT_ge : (1 / 2 : ℝ) ^ (1 / (r : ℝ)) ≤ T := by
          have ht₀_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (1 / (r : ℝ)) :=
            Real.rpow_pos_of_pos (by norm_num) _
          dsimp only [T]; rw [le_div_iff₀ (by positivity)]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ) *
            (1 / 2 : ℝ) ^ (1 / (r : ℝ)))).mp hcmax
          linarith
        have hEqT : 1 / (2 * (q : ℝ) * T) = c := by
          dsimp only [T]; field_simp [ne_of_gt hqR_pos, ne_of_gt hcpos]
        have hgT : detuningG q c T = 1 / (2 * T) := by
          unfold detuningG; apply max_eq_left
          have : A / T - 1 / (2 * T) = 1 / (2 * (q : ℝ) * T) := by
            rw [← div_div (1 : ℝ) 2 T, ← sub_div, hA_half, div_div]
          linarith
        have hgt' : detuningG q c t' = 1 / (2 * t') := by
          unfold detuningG; apply max_eq_left
          have : A / t' - 1 / (2 * t') = 1 / (2 * (q : ℝ) * t') := by
            rw [← div_div (1 : ℝ) 2 t', ← sub_div, hA_half, div_div]
          have hlt : 1 / (2 * (q : ℝ) * t') ≤ 1 / (2 * (q : ℝ) * T) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith)
          linarith
        have hobj_le : detuningObj r q c T ≤ detuningObj r q c t' := by
          unfold detuningObj; rw [hgT, hgt']
          exact baseObj_mono_on_Ici hr hT_ge (le_of_lt (lt_of_not_ge hleT))
        exact ⟨T, hT_pos, le_of_eq hTc, lt_of_le_of_lt hobj_le ht'_lt⟩
  rcases hex_t with ⟨t, ht0, htc, ht_lt⟩
  have hg_eq : detuningG q c t = A / t - c := by
    unfold detuningG; apply max_eq_right
    have : A / t - 1 / (2 * t) = 1 / (2 * (q : ℝ) * t) := by
      rw [← div_div (1 : ℝ) 2 t, ← sub_div, hA_half, div_div]
    have : c ≤ 1 / (2 * (q : ℝ) * t) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp htc; linarith
    linarith
  set X : ℝ := A / t - c
  have hX_pos : 0 < X := by
    have : 1 / (2 * t) ≤ X := by rw [← hg_eq]; exact le_max_left _ _
    linarith [show (0 : ℝ) < 1 / (2 * t) by positivity]
  rcases rpow_upper_eps hu hX_pos (show 0 < ε / (4 * (u : ℝ)) by positivity) with
    ⟨δX, hδX, hδX_spec⟩
  set δ : ℝ := min (1 / 4) (t * δX)
  have hδ_pos : 0 < δ := by positivity
  let target : ℕ → ℕ := fun N => if (p : ℝ) / (q : ℝ) < α N then (q - 1) / 2 else (q + 1) / 2
  have hb_ex : ∀ N : ℕ, ∃ x : ℕ,
      ⌊t * (N : ℝ) ^ (1 / (r : ℝ))⌋₊ ≤ x ∧ x < ⌊t * (N : ℝ) ^ (1 / (r : ℝ))⌋₊ + q ∧
      (x * p) % q = target N := fun N =>
    exists_cong_in_block hq_pos hcop ⌊t * (N : ℝ) ^ (1 / (r : ℝ))⌋₊
      (target N) (by dsimp only [target]; split_ifs <;> omega)
  let b : ℕ → ℕ := fun N => Classical.choose (hb_ex N)
  have hb_spec : ∀ N : ℕ, ⌊t * (N : ℝ) ^ (1 / (r : ℝ))⌋₊ ≤ b N ∧
      b N < ⌊t * (N : ℝ) ^ (1 / (r : ℝ))⌋₊ + q ∧ (b N * p) % q = target N :=
    fun N => Classical.choose_spec (hb_ex N)
  have hb_lim := tendsto_block_div_B (by omega : 1 ≤ r) ht0
    (fun N => ⟨(hb_spec N).1, (hb_spec N).2.1⟩)
  have herr_lim : Tendsto (fun N : ℕ => (b N : ℝ) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds (t * c)) := by
    have heq : ∀ᶠ N in atTop,
        ((b N : ℝ) / (N : ℝ) ^ (1 / (r : ℝ))) *
          ((N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|) =
        (b N : ℝ) * |α N - (p : ℝ) / (q : ℝ)| := by
      filter_upwards [eventually_rpow_inv_gt (by omega : 1 ≤ r) (0 : ℝ)] with N hBpos
      field_simp [ne_of_gt hBpos]
    exact (hb_lim.mul hlim).congr' heq
  have hfrac : ∀ᶠ N in atTop,
      max (Int.fract ((b N : ℝ) * α N)) (1 - Int.fract ((b N : ℝ) * α N)) ≤ A - t * c + δ := by
    have herr_close : ∀ᶠ N in atTop, |(b N : ℝ) * |α N - (p : ℝ) / (q : ℝ)| - t * c| < δ := by
      rcases (Metric.tendsto_atTop.mp herr_lim) δ hδ_pos with ⟨N₀, hN₀⟩
      rw [Filter.eventually_atTop]
      exact ⟨N₀, fun N hN => by simpa [Real.dist_eq] using hN₀ N hN⟩
    filter_upwards [herr_close, hαirr] with N herr hαirrN
    set err : ℝ := (b N : ℝ) * |α N - (p : ℝ) / (q : ℝ)|
    have herr_abs := abs_lt.mp herr
    have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
    have hdm : q * ((b N * p) / q) + target N = b N * p := by
      rw [← (hb_spec N).2.2]; exact Nat.div_add_mod (b N * p) q
    set Q : ℕ := (b N * p) / q
    have hsplit : (b N : ℝ) * α N =
        ((target N : ℝ) / (q : ℝ) + (b N : ℝ) * (α N - (p : ℝ) / (q : ℝ))) + ((Q : ℤ) : ℝ) := by
      have hdmR : (q : ℝ) * (Q : ℝ) + (target N : ℝ) = (b N : ℝ) * (p : ℝ) := by exact_mod_cast hdm
      push_cast; field_simp [ne_of_gt hqR_pos]; linarith
    rw [hsplit, fract_add_int]
    have h1mA : (((q - 1) / 2 : ℕ) : ℝ) / (q : ℝ) = 1 - A := by
      dsimp only [A, m]
      have hsum : (q - 1) / 2 + (q + 1) / 2 = q := by obtain ⟨k, hk⟩ := hodd; omega
      have hsumR : (((q - 1) / 2 : ℕ) : ℝ) + ((q + 1) / 2 : ℕ) = (q : ℝ) := by exact_mod_cast hsum
      field_simp [ne_of_gt hqR_pos]; linarith
    have hq3_bound : 1 / (2 * (q : ℝ)) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num)
        (by have : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq3; linarith)
    by_cases hgt : (p : ℝ) / (q : ℝ) < α N
    · have htarg : target N = (q - 1) / 2 := ite_eq_left hgt
      have hdiff_eq : (b N : ℝ) * (α N - (p : ℝ) / (q : ℝ)) = err := by
        dsimp only [err]; rw [abs_of_pos (by linarith)]
      rw [htarg, h1mA, hdiff_eq]
      have hfl : ⌊1 - A + err⌋ = 0 := by
        have herr0 : 0 ≤ err := by positivity
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hfr : Int.fract (1 - A + err) = 1 - A + err := by
        change _ - (⌊1 - A + err⌋ : ℝ) = _; rw [hfl]; simp
      rw [hfr]; exact max_le (by linarith) (by linarith)
    · have hne : α N ≠ (p : ℝ) / (q : ℝ) := fun heq =>
        hαirrN ⟨(p : ℚ) / (q : ℚ), by push_cast; exact heq.symm⟩
      have hlt : α N < (p : ℝ) / (q : ℝ) := lt_of_le_of_ne (le_of_not_gt hgt) hne
      have htarg : target N = (q + 1) / 2 := ite_eq_right hgt
      have hdiff_eq : (b N : ℝ) * (α N - (p : ℝ) / (q : ℝ)) = -err := by
        dsimp only [err]; rw [abs_of_neg (by linarith)]; ring
      rw [htarg, hdiff_eq]
      change max (Int.fract (A + -err)) (1 - Int.fract (A + -err)) ≤ A - t * c + δ
      have hfl : ⌊A + -err⌋ = 0 := by
        have herr0 : 0 ≤ err := by positivity
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hfr : Int.fract (A + -err) = A - err := by
        change _ - (⌊A + -err⌋ : ℝ) = _; rw [hfl]; simp; ring
      rw [hfr]; exact max_le (by linarith) (by linarith)
  have hM_pos : 0 < A - t * c + δ := by linarith
  have hup := eventually_upper_from_grid_choice hr hαmin ht0 hM_pos
    (show 0 < ε / 4 by linarith) hα_ev hb_lim hfrac
  have hM_X : (A - t * c + δ) / t ≤ X + δX := by
    have heq : (A - t * c + δ) / t = X + δ / t := by dsimp only [X]; field_simp [ne_of_gt ht0]
    rw [heq]
    have : δ / t ≤ δX := (div_le_iff₀ ht0).mpr (by linarith [min_le_right (1 / 4) (t * δX)])
    linarith
  have hrp_lt := hδX_spec ((A - t * c + δ) / t) (by positivity) hM_X
  have hfinal : t + (u : ℝ) * ((A - t * c + δ) / t) ^ (1 / (u : ℝ)) + ε / 4 <
      detuningObj r q c t + ε / 2 := by
    unfold detuningObj; rw [hg_eq]
    have hmul := mul_lt_mul_of_pos_left hrp_lt hu_pos
    have hsimp : (u : ℝ) * (X ^ (1 / (u : ℝ)) + ε / (4 * (u : ℝ))) =
        (u : ℝ) * X ^ (1 / (u : ℝ)) + ε / 4 := by field_simp [ne_of_gt hu_pos]
    linarith
  filter_upwards [hup] with N hN; linarith

/-- Equation (10): Detuning from an odd rational slope `p / q` with `B * |α_N - p / q| → c`
and `0 ≤ c ≤ 1 / (2 * q * 2^(-1 / r))`. -/
theorem tendsto_rotationCost_div_rpow_detuning {r p q : ℕ} (hr : 2 ≤ r)
    (hp : 0 < p) (hpq : 2 * p < q) (hcop : Nat.Coprime p q) (hodd : Odd q)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hcmax : c ≤ 1 / (2 * (q : ℝ) * (1 / 2 : ℝ) ^ (1 / (r : ℝ))))
    {α : ℕ → ℝ}
    (hαirr : ∀ᶠ N in atTop, Irrational (α N))
    (hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ)) * |α N - (p : ℝ) / (q : ℝ)|)
      atTop (nhds c)) :
    Tendsto (fun N : ℕ => (rotationCost r N (α N) : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)))
      atTop (nhds (detuningMin r q c)) := by
  have hα_int := eventually_alpha_in_interval (by omega : 1 ≤ r) hp hpq hlim
  have hα_ev : ∀ᶠ N in atTop, (p : ℝ) / (2 * (q : ℝ)) ≤ α N ∧ α N < 1 / 2 ∧ Irrational (α N) := by
    filter_upwards [hα_int, hαirr] with N ⟨h1, h2⟩ hirr
    exact ⟨h1, h2, hirr⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlo := detuning_eventually_lower hr hp hpq hε hα_ev hlim
  have hhi := detuning_eventually_upper hr hp hpq hcop hodd hc0 hε hcmax hαirr hα_ev hlim
  rcases Filter.eventually_atTop.mp (hlo.and hhi) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨h1, h2⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ## Section 8: Explicit Two-Round Detuning Formulas -/

/-- Two-round detuning minimum for small detuning `0 ≤ c ≤ 1 / (2 q √A)`:
`detuningMin 2 q c = 2 * √A - c`. -/
theorem detuningMin_two_small {q : ℕ} (hq : 0 < q) (hodd : Odd q) {c : ℝ}
    (_hc0 : 0 ≤ c)
    (hc : c ≤ 1 / (2 * (q : ℝ) * Real.sqrt ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)))) :
    detuningMin 2 q c = 2 * Real.sqrt ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)) - c := by
  set A : ℝ := (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hA_pos : 0 < A := by
    have : 1 ≤ (q + 1) / 2 := by omega
    exact div_pos (Nat.cast_pos.mpr this) hqR_pos
  have hsq_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have hsq_sq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt (le_of_lt hA_pos)
  have hA_half : A - 1 / 2 = 1 / (2 * (q : ℝ)) := odd_A_sub_half hq hodd
  have hobj_simp : ∀ t : ℝ, detuningObj 2 q c t = t + max (1 / (2 * t)) (A / t - c) := by
    intro t
    unfold detuningObj detuningG
    norm_num
    rfl
  apply le_antisymm
  · have hle := detuningMin_le (r := 2) (q := q) c hsq_pos
    rw [hobj_simp] at hle
    have hmax : max (1 / (2 * Real.sqrt A)) (A / Real.sqrt A - c) = A / Real.sqrt A - c := by
      apply max_eq_right
      have hsub : A / Real.sqrt A - 1 / (2 * Real.sqrt A) = 1 / (2 * (q : ℝ) * Real.sqrt A) := by
        rw [← div_div (1 : ℝ) 2 (Real.sqrt A), ← sub_div, hA_half, div_div]
      linarith
    have hA_div : A / Real.sqrt A = Real.sqrt A := by
      rw [div_eq_iff (ne_of_gt hsq_pos)]; exact hsq_sq.symm
    rw [hmax, hA_div] at hle
    linarith
  · apply le_csInf (detuning_nonempty 2 q c)
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_Ioi] at ht
    rw [hobj_simp]
    have hge : A / t - c ≤ max (1 / (2 * t)) (A / t - c) := le_max_right _ _
    have ham : 2 * Real.sqrt A ≤ t + A / t := by
      have hsq : 0 ≤ (t - Real.sqrt A) ^ 2 := sq_nonneg _
      have : 2 * t * Real.sqrt A ≤ t ^ 2 + A := by nlinarith [hsq_sq]
      rw [← mul_le_mul_iff_right₀ ht]
      have hR : (t + A / t) * t = t ^ 2 + A := by
        rw [add_mul, div_mul_cancel₀ A (ne_of_gt ht)]
        ring
      linarith
    linarith

/-- Two-round detuning minimum in the intermediate regime
`1 / (2 q √A) ≤ c ≤ 1 / (2 q / √2)`:
with `T = 1 / (2 q c)`, `detuningMin 2 q c = T + 1 / (2 T)`. -/
theorem detuningMin_two_mid {q : ℕ} (hq : 0 < q) (hodd : Odd q) {c : ℝ}
    (hc_lo : 1 / (2 * (q : ℝ) * Real.sqrt ((((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ))) ≤ c)
    (hc_hi : c ≤ 1 / (2 * (q : ℝ) * Real.sqrt (1 / 2))) :
    detuningMin 2 q c =
      1 / (2 * (q : ℝ) * c) + 1 / (2 * (1 / (2 * (q : ℝ) * c))) := by
  set A : ℝ := (((q + 1) / 2 : ℕ) : ℝ) / (q : ℝ)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hA_pos : 0 < A := by
    have : 1 ≤ (q + 1) / 2 := by omega
    exact div_pos (Nat.cast_pos.mpr this) hqR_pos
  have hsq_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have hsq_sq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt (le_of_lt hA_pos)
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_lo
  have hA_half : A - 1 / 2 = 1 / (2 * (q : ℝ)) := odd_A_sub_half hq hodd
  set T : ℝ := 1 / (2 * (q : ℝ) * c)
  have hT_pos : 0 < T := by positivity
  have hTc : 1 / (2 * (q : ℝ) * T) = c := by
    dsimp only [T]; field_simp [ne_of_gt hqR_pos, ne_of_gt hc_pos]
  have hT_le : T ≤ Real.sqrt A := by
    dsimp only [T]
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ) * Real.sqrt A)).mp hc_lo
    linarith
  have hT_ge : Real.sqrt (1 / 2) ≤ T := by
    dsimp only [T]
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ) * Real.sqrt (1 / 2))).mp hc_hi
    linarith
  have hT_sq_le : T ^ 2 ≤ A := by
    have : T * T ≤ Real.sqrt A * Real.sqrt A := mul_self_le_mul_self (le_of_lt hT_pos) hT_le
    nlinarith [hsq_sq]
  have hT_sq_ge : 1 / 2 ≤ T ^ 2 := by
    have hsq2 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    have : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) ≤ T * T :=
      mul_self_le_mul_self (Real.sqrt_nonneg _) hT_ge
    nlinarith
  have hobj_simp : ∀ t : ℝ, detuningObj 2 q c t = t + max (1 / (2 * t)) (A / t - c) := by
    intro t
    unfold detuningObj detuningG
    norm_num
    rfl
  have hcross : A / T - c = 1 / (2 * T) := by
    have : A / T - 1 / (2 * T) = 1 / (2 * (q : ℝ) * T) := by
      rw [← div_div (1 : ℝ) 2 T, ← sub_div, hA_half, div_div]
    linarith
  apply le_antisymm
  · have hle := detuningMin_le (r := 2) (q := q) c hT_pos
    rw [hobj_simp, hcross, max_self] at hle
    exact hle
  · apply le_csInf (detuning_nonempty 2 q c)
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_Ioi] at ht
    rw [hobj_simp]
    rcases le_or_gt T t with hTt | htT
    · have hge : 1 / (2 * t) ≤ max (1 / (2 * t)) (A / t - c) := le_max_left _ _
      have hdiff : 0 ≤ (t - T) * (2 * t * T - 1) / (2 * t * T) := by
        have h1 : 0 ≤ t - T := by linarith
        have h2 : 0 ≤ 2 * t * T - 1 := by nlinarith
        exact div_nonneg (mul_nonneg h1 h2) (by positivity)
      have hid : (t + 1 / (2 * t)) - (T + 1 / (2 * T)) =
          (t - T) * (2 * t * T - 1) / (2 * t * T) := by
        have hden : (0 : ℝ) < 2 * t * T := by positivity
        have h1 : 1 / (2 * t) * (2 * t * T) = T := by
          rw [← mul_assoc, one_div_mul_cancel (ne_of_gt (by positivity : (0 : ℝ) < 2 * t)), one_mul]
        have h2 : 1 / (2 * T) * (2 * t * T) = t := by
          have : (2 * t * T : ℝ) = (2 * T) * t := by ring
          rw [this, ← mul_assoc, one_div_mul_cancel (ne_of_gt (by positivity : (0 : ℝ) < 2 *
            T)), one_mul]
        have hmul : ((t + 1 / (2 * t)) - (T + 1 / (2 * T))) * (2 * t * T) =
            (t - T) * (2 * t * T - 1) := by
          calc ((t + 1 / (2 * t)) - (T + 1 / (2 * T))) * (2 * t * T)
              = (t * (2 * t * T) + 1 / (2 * t) * (2 * t * T)) -
                  (T * (2 * t * T) + 1 / (2 * T) * (2 * t * T)) := by ring
            _ = (t * (2 * t * T) + T) - (T * (2 * t * T) + t) := by rw [h1, h2]
            _ = (t - T) * (2 * t * T - 1) := by ring
        symm
        rw [div_eq_iff (ne_of_gt hden)]
        exact hmul.symm
      linarith
    · have hge : A / t - c ≤ max (1 / (2 * t)) (A / t - c) := le_max_right _ _
      have hdiff : 0 ≤ (T - t) * (A - t * T) / (t * T) := by
        have h1 : 0 ≤ T - t := by linarith
        have h2 : 0 ≤ A - t * T := by nlinarith
        exact div_nonneg (mul_nonneg h1 h2) (by positivity)
      have hid : (t + (A / t - c)) - (T + (A / T - c)) =
          (T - t) * (A - t * T) / (t * T) := by
        have hden : (0 : ℝ) < t * T := mul_pos ht hT_pos
        have h1 : (A / t) * (t * T) = A * T := by
          rw [← mul_assoc, div_mul_cancel₀ A (ne_of_gt ht)]
        have h2 : (A / T) * (t * T) = A * t := by
          rw [mul_comm t T, ← mul_assoc, div_mul_cancel₀ A (ne_of_gt hT_pos)]
        have hmul : ((t + (A / t - c)) - (T + (A / T - c))) * (t * T) =
            (T - t) * (A - t * T) := by
          calc ((t + (A / t - c)) - (T + (A / T - c))) * (t * T)
              = (t * (t * T) + (A / t) * (t * T) - c * (t * T)) -
                  (T * (t * T) + (A / T) * (t * T) - c * (t * T)) := by ring
            _ = (t * (t * T) + A * T - c * (t * T)) -
                  (T * (t * T) + A * t - c * (t * T)) := by rw [h1, h2]
            _ = (T - t) * (A - t * T) := by ring
        symm
        rw [div_eq_iff (ne_of_gt hden)]
        exact hmul.symm
      linarith

end RotationLimits

end

end Papers.circle_search
