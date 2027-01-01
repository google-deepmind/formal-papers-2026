/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.PolynomialCount
public import Papers.arxiv_2612_42617.CrossoverMeasurementBounds
import Mathlib.Algebra.Order.Floor.Semifield

/-! # The minimax measurement term for polynomial spectra -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ} {d : Fin p → ℝ} {a L U ν R : ℝ}

/-- The upper measurement bound applies even below the smallest eigenvalue. -/
theorem polynomial_perturbation_upper (c : ℝ≥0) (hs : HasPolynomialSpectrum d a L U)
    (ha : 0 < a) (hL : 0 < L) (hU : 0 < U) (hν : 1 ≤ ν) :
    sourcePerturbationRate d c ν R ≤ (R^2*(max 1 U)^(ν-min ν 2))*(c:ℝ)^(min ν 2) := by
  apply boundedSpectrum_perturbation_upper c _ hν
  intro i
  have hi : 1 ≤ ((i.val+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  exact ⟨(by positivity : 0 ≤ L*((i.val+1:ℕ):ℝ)^(-a)).trans (hs i).1,
    (hs i).2.trans (mul_le_of_le_one_right hU.le (Real.rpow_le_one_of_one_le_of_nonpos hi
      (neg_nonpos.mpr ha.le)))⟩

/-- The first eigenvalue gives the lower c² cost even when c lies below the last
eigenvalue. This is the matching measurement term at smoothness at least two. -/
theorem polynomial_perturbation_lower_head (c : ℝ≥0) (hs : HasPolynomialSpectrum d a L U)
    (_ha : 0 < a) (hL : 0 < L) (_hU : 0 < U) (hν : 1 ≤ ν) (hp : 0 < p) (hc : (c : ℝ) ≤ 1) :
    (R^2*L^(ν+1)/(U+1)^3)*(c:ℝ)^2 ≤ sourcePerturbationRate d c ν R := by
  let i : Fin p := ⟨0, hp⟩
  have hdi : L ≤ d i ∧ d i ≤ U := by simpa [i] using hs i
  exact pivot_perturbation_lower_head c i hL hν hdi hc

/-- A polynomial spectrum contains an eigenvalue within a fixed multiple of any
resolved scale up to its lower envelope constant. -/
theorem polynomial_noise_pivot (c : ℝ≥0) (hs : HasPolynomialSpectrum d a L U)
    (ha : 0 < a) (hL : 0 < L) (hU : 0 < U) (hc : 0 < c) (hcL : (c : ℝ) ≤ L)
    (hcap : (L / (c : ℝ)) ^ a⁻¹ ≤ (p : ℝ)) :
    ∃ i, (c:ℝ) ≤ d i ∧ d i ≤ (U*(2:ℝ)^a/L)*(c:ℝ) := by
  let x := (L/(c:ℝ))^a⁻¹
  have hc' : 0 < (c:ℝ) := hc
  have hx : 1 ≤ x := Real.one_le_rpow ((one_le_div hc').mpr hcL) (inv_nonneg.mpr ha.le)
  have hxpos := zero_lt_one.trans_le hx
  let k := ⌊x⌋₊
  have hk : 1 ≤ k := (Nat.one_le_floor_iff x).mpr hx
  have hkle : (k:ℝ) ≤ x := Nat.floor_le hxpos.le
  have hhalf : x/2 ≤ (k:ℝ) := (Nat.div_two_lt_floor hx).le
  have hkp : k ≤ p := by exact_mod_cast hkle.trans hcap
  let i : Fin p := ⟨k-1, by omega⟩
  have hidx : i.val+1 = k := by dsimp [i]; omega
  have hspec := hs i
  rw [hidx] at hspec
  have hka : x^a = L/(c:ℝ) := Real.rpow_inv_rpow (div_pos hL hc').le ha.ne'
  refine ⟨i, le_trans ?_ hspec.1, hspec.2.trans ?_⟩
  · have hstep := Real.rpow_le_rpow (Nat.cast_nonneg k) hkle ha.le
    rw [hka] at hstep
    rw [Real.rpow_neg (Nat.cast_nonneg k), ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hk : 0 < (k:ℝ)) _)).mpr
      (by simpa [mul_comm] using (le_div_iff₀ hc').mp hstep)
  · have hstep := Real.rpow_le_rpow_of_nonpos (half_pos hxpos) hhalf (neg_nonpos.mpr ha.le)
    apply (mul_le_mul_of_nonneg_left hstep hU.le).trans_eq
    rw [Real.div_rpow hxpos.le (by norm_num : 0 ≤ (2:ℝ)), Real.rpow_neg hxpos.le,
      hka, Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ))]
    field_simp

/-- A polynomial eigenvalue at the noise scale gives a lower c^ν bound
whenever its rank is resolved in the finite spectrum. -/
theorem polynomial_perturbation_lower_crossing (c : ℝ≥0) (hs : HasPolynomialSpectrum d a L U)
    (ha : 0 < a) (hL : 0 < L) (hU : 0 < U) (hν : 1 ≤ ν) (hc : 0 < c) (hcL : (c : ℝ) ≤ L)
    (hcap : (L / (c : ℝ)) ^ a⁻¹ ≤ (p : ℝ)) :
    (R^2/(1+U*(2:ℝ)^a/L)^3)*(c:ℝ)^ν ≤ sourcePerturbationRate d c ν R := by
  obtain ⟨i, hlo, hhi⟩ := polynomial_noise_pivot c hs ha hL hU hc hcL hcap
  let K := U*(2:ℝ)^a/L
  have hK : 0 < K := by dsimp [K]; positivity
  exact pivot_perturbation_lower_crossing c hK hν hc i hlo hhi

/-- Below the smallest positive eigenvalue m, smoothness up to two gives
a dimension-sensitive measurement rate c² m^(ν-2). The bounds include
zero measurement noise, a singular covariance, and equality at the gap. -/
theorem polynomial_perturbation_below_tail (c : ℝ≥0) {m : ℝ} (hm : 0 < m)
    (hgap : ∀ i, d i = 0 ∨ m ≤ d i) (hmin : ∃ i, d i = m)
    (hν : 1 ≤ ν) (hν₂ : ν ≤ 2) (hc : (c : ℝ) ≤ m) :
    (R^2/8)*(c:ℝ)^2*m^(ν-2) ≤ sourcePerturbationRate d c ν R ∧
    sourcePerturbationRate d c ν R ≤ R^2*(c:ℝ)^2*m^(ν-2) := by
  have hpower {z : ℝ} (hz : 0 < z) : z^(ν+1) = z^(ν-2)*z^3 := by
    rw [← Real.rpow_natCast z 3, ← Real.rpow_add hz]
    congr 1
    ring
  constructor
  · obtain ⟨i, hi⟩ := hmin
    have hpivot := coordinate_le_sourcePerturbation d i c ν R
    rw [hi] at hpivot
    apply le_trans _ hpivot
    calc
      _ = R^2*((c:ℝ)^2*m^(ν+1)/(2*m)^3) := by rw [hpower hm]; field_simp; ring
      _ ≤ _ := by gcongr; linarith
  · by_cases hp : 0 < sourcePerturbationRate d c ν R
    · have hd (i) : 0 ≤ d i := (hgap i).elim (fun h => h.ge) (fun h => hm.le.trans h)
      obtain ⟨i, hi, hval⟩ := exists_positive_perturbation_pivot d hd c hν hp
      have hmi := (hgap i).resolve_left hi.ne'
      have he := Real.rpow_le_rpow_of_nonpos hm hmi (sub_nonpos.mpr hν₂)
      rw [hval]
      calc
        _ ≤ R^2*(c:ℝ)^2*(d i)^(ν+1)/(d i)^3 := by gcongr; exact le_add_of_nonneg_left c.val_nonneg
        _ = R^2*(c:ℝ)^2*(d i)^(ν-2) := by rw [hpower hi]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    · exact (le_of_not_gt hp).trans (by positivity)

end Papers.arxiv_2612_42617
