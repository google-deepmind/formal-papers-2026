/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Defs
public import Papers.arxiv_2609_07802.Convolution
import Papers.arxiv_2609_07802.LUE
import Mathlib.Analysis.Analytic.Binomial
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic

/-!
# Section 2: Laguerre moments, the three-term recurrence, and generating functions

* (2.2)–(2.3): `Y_d = √π Σ_{k<d} u_k` (LUE one-point density; proved from PaperLib's complex
  Wishart eigenvalue law, Laguerre orthogonality, and Andréief's identity).
* Proposition 3 (1.14). The paper derives it from the continuous dual Hahn recurrence (2.4)–(2.7);
  here it is proved directly from (2.3) and (2.10): `Y_{n+1} = (√π/2) S_n` with
  `S_n = Σ_{m≤n} ((−1/2)_m/m!)² (5/2)_{n−m}/(n−m)!`, whose three-term recurrence is proved in
  `Papers.arxiv_2609_07802.Convolution` by a telescoping certificate.
* (2.8)–(2.11) and (3.1): Laguerre connection, orthogonality, convolution, generating functions.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open MeasureTheory ProbabilityTheory Real Finset

/-! (2.2) `lintegral_sum_eigenvalues_eq` and (2.3) `Y_eq_sqrt_pi_mul_sum_u` are proved in
`Papers.arxiv_2609_07802.LUE`. -/

/-! ### (2.8)–(2.11), (3.1) -/

/-- Chu–Vandermonde for multisets: `((r+s+n−1) choose n) = Σ ...`. -/
theorem multichoose_add (r s : ℝ) (n : ℕ) :
    Ring.multichoose (r + s) n =
      ∑ ij ∈ antidiagonal n, Ring.multichoose r ij.1 * Ring.multichoose s ij.2 := by
  have key : ∀ (t : ℝ) (m : ℕ), Ring.multichoose t m = (-1) ^ m * Ring.choose (-t) m := by
    intro t m
    rw [Ring.choose_neg', Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc,
      ← mul_pow]
    simp
  rw [key, neg_add, Ring.add_choose_eq _ (Commute.all _ _), mul_sum]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [key, key, ← (mem_antidiagonal.mp hij), pow_add]
  ring

theorem multichoose_eq_ascPochhammer_div (r : ℝ) (m : ℕ) :
    Ring.multichoose r m = (ascPochhammer ℝ m).eval r / (m.factorial : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  rw [← h]
  field_simp

/-- The connection formula `L_n^{(α)} = Σ_{k≤n} ((α−β)_{n−k}/(n−k)!) L_k^{(β)}`. -/
theorem genLaguerre_connection (α β : ℝ) (n : ℕ) :
    Polynomial.genLaguerre ℝ α n = ∑ k ∈ range (n + 1),
      Polynomial.C (Ring.multichoose (α - β) (n - k)) * Polynomial.genLaguerre ℝ β k := by
  ext i
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_genLaguerre]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, ← sum_range_add_sum_Ico _ (show i ≤ n + 1 by omega),
      sum_eq_zero (fun k hk ↦ by rw [ite_eq_right (by rw [mem_range] at hk; omega), mul_zero]),
      zero_add, sum_Ico_eq_sum_range, show n + 1 - i = (n - i) + 1 by omega]
    simp_rw [ite_eq_left (Nat.le_add_right i _)]
    have hV := multichoose_add (β + i + 1) (α - β) (n - i)
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      Ring.multichoose (β + i + 1) a * Ring.multichoose (α - β) b)] at hV
    have hL : Ring.choose (α + n) (n - i) = Ring.multichoose (β + i + 1 + (α - β)) (n - i) := by
      rw [Ring.multichoose_eq]
      congr 1
      push_cast [Nat.cast_sub hi]
      ring
    rw [hL, hV, mul_sum, sum_div]
    refine sum_congr rfl fun b hb ↦ ?_
    have hb' : b ≤ n - i := Nat.lt_succ_iff.mp (mem_range.mp hb)
    have hc : Ring.choose (β + ((i + b : ℕ) : ℝ)) (i + b - i) =
        Ring.multichoose (β + i + 1) b := by
      rw [Ring.multichoose_eq, Nat.add_sub_cancel_left]
      congr 1
      push_cast
      ring
    rw [hc, show n - (i + b) = n - i - b by omega]
    ring
  · rw [ite_eq_right hi]
    refine (sum_eq_zero fun k hk ↦ ?_).symm
    rw [ite_eq_right (by rw [mem_range] at hk; omega), mul_zero]

/-- Equation (2.8): `L_n = Σ_{k≤n} ((−1/2)_{n−k}/(n−k)!) L_k^{(1/2)}`. -/
theorem laguerre_connection (n : ℕ) (x : ℝ) :
    laguerre n x = ∑ k ∈ range (n + 1),
      (ascPochhammer ℝ (n - k)).eval (-1 / 2) / ((n - k).factorial : ℝ) *
        genLaguerreFun (1 / 2) k x := by
  rw [laguerre_def, genLaguerre_connection 0 (1 / 2), Polynomial.eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, multichoose_eq_ascPochhammer_div, genLaguerreFun_def,
    show (0 : ℝ) - 1 / 2 = -1 / 2 by norm_num]

/-- Equation (2.9): orthogonality of `L^{(1/2)}` for the weight `x^{1/2} e^{-x}`. -/
theorem integral_genLaguerreHalf_mul (j k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ ((1 : ℝ) / 2) * Real.exp (-x) *
        genLaguerreFun (1 / 2) j x * genLaguerreFun (1 / 2) k x =
      if j = k then Real.Gamma (k + 3 / 2) / (k.factorial : ℝ) else 0 := by
  have h := Polynomial.integral_genLaguerre_mul (α := (1 / 2 : ℝ)) (by norm_num) j k
  rw [show (1 / 2 : ℝ) + k + 1 = k + 3 / 2 by ring] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [genLaguerreFun_def]
  ring

theorem integrableOn_genLaguerreHalf_mul (j k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) * Real.exp (-x) *
      genLaguerreFun (1 / 2) j x * genLaguerreFun (1 / 2) k x) (Set.Ioi 0) := by
  have := Polynomial.integrableOn_poly_mul_laguerreWeight (α := (1 / 2 : ℝ)) (by norm_num)
    (Polynomial.genLaguerre ℝ (1 / 2) j * Polynomial.genLaguerre ℝ (1 / 2) k)
  refine this.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [Polynomial.eval_mul, genLaguerreFun_def]
  ring

/-- Equation (2.10): `u_n = Σ_{k≤n} ((−1/2)_{n−k}/(n−k)!)² Γ(k+3/2)/(√π k!)`. -/
theorem u_eq_sum (n : ℕ) :
    u n = ∑ k ∈ range (n + 1),
      ((ascPochhammer ℝ (n - k)).eval (-1 / 2) / ((n - k).factorial : ℝ)) ^ 2 *
        (Real.Gamma (k + 3 / 2) / (Real.sqrt π * (k.factorial : ℝ))) := by
  set c : ℕ → ℝ := fun k ↦ (ascPochhammer ℝ (n - k)).eval (-1 / 2) / ((n - k).factorial : ℝ)
    with hc
  set g : ℕ → ℕ → ℝ → ℝ := fun j k x ↦ x ^ ((1 : ℝ) / 2) * Real.exp (-x) *
    genLaguerreFun (1 / 2) j x * genLaguerreFun (1 / 2) k x with hg
  have hsq : ∀ x, x ^ ((1 : ℝ) / 2) * Real.exp (-x) * laguerre n x ^ 2 =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), c j * c k * g j k x := by
    intro x
    rw [laguerre_connection, sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [hc, hg]
    ring
  rw [u_def]
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (integrableOn_genLaguerreHalf_mul j k).const_mul _), mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ (fun k _ ↦ (integrableOn_genLaguerreHalf_mul j k).const_mul _)]
  simp_rw [integral_const_mul]
  simp only [integral_genLaguerreHalf_mul, mul_ite, mul_zero]
  rw [sum_ite_eq, ite_eq_left hj]
  ring

/-- Gauss's summation (2.1) specialized: `F(1) = ₂F₁(−1/2, −1/2; 1; 1) = 4/π`. -/
theorem hasSum_F_one :
    HasSum (fun m : ℕ ↦ ((ascPochhammer ℝ m).eval (-1 / 2) / (m.factorial : ℝ)) ^ 2) (4 / π) := by
  simpa only [gaussCoeff_def] using hasSum_gaussCoeff_sq

/-! ### Proposition 3 -/

/-- `u_n = ½ Σ_{m≤n} a_m² h_{n−m}` (from (2.10)). -/
theorem u_eq_convU (n : ℕ) : u n = convU n := by
  rw [u_eq_sum, convU_def, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k < n + 1 := mem_range.mp hk
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, ← gaussCoeff_def,
    Gamma_div_eq_hCoeff]
  ring

/-- `Y_{n+1} = (√π/2) S_n`. -/
theorem Y_succ_eq (n : ℕ) : Y (n + 1) = Real.sqrt π / 2 * convS n := by
  rw [Y_eq_sqrt_pi_mul_sum_u]
  simp_rw [u_eq_convU]
  rw [sum_convU]
  ring

/-! ### Generating functions (2.11) and (3.1) -/

theorem ascPochhammer_eval_ofReal (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast [ih]; rfl

/-- `(1 − z)^{−a} = Σ (a)_n/n! zⁿ` with absolute convergence, for `‖z‖ < 1`. -/
theorem hasSum_one_sub_cpow_neg (a : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n ↦ (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) * z ^ n)
        ((1 - z) ^ (-(a : ℂ))) ∧
      Summable fun n ↦ ‖(((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) * z ^ n‖ := by
  have H := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)
  have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [mem_eball_zero_iff, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one,
      coe_nnNorm]
    exact hz
  have hcoef : ∀ n : ℕ, Ring.choose ((a : ℂ) + n - 1) n =
      (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) := by
    intro n
    rw [← multichoose_eq_ascPochhammer_div, Ring.multichoose_eq, Complex.ofReal_choose]
    push_cast; rfl
  have hfun : (fun n ↦ (FormalMultilinearSeries.ofScalars ℂ
      fun n : ℕ ↦ Ring.choose ((a : ℂ) + n - 1) n) n fun _ ↦ z) =
      fun n ↦ (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) * z ^ n := by
    funext n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, hcoef, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have := H.hasSum hz'
    rw [hfun] at this
    simpa [Complex.cpow_neg] using this
  · have := FormalMultilinearSeries.summable_norm_apply _
      (Metric.eball_subset_eball H.r_le hz')
    exact this.congr fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, hcoef, smul_eq_mul]

/-- `F z = Σ a_m² zᵐ` with absolute convergence, for `‖z‖ < 1`. -/
theorem hasSum_F {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m ↦ ((gaussCoeff m ^ 2 : ℝ) : ℂ) * z ^ m) (F z) ∧
      Summable fun m ↦ ‖((gaussCoeff m ^ 2 : ℝ) : ℂ) * z ^ m‖ := by
  have hn : Summable fun m ↦ ‖((gaussCoeff m ^ 2 : ℝ) : ℂ) * z ^ m‖ := by
    refine hasSum_gaussCoeff_sq.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)
  refine ⟨?_, hn⟩
  convert (Summable.of_norm hn).hasSum using 1
  rw [F_def, ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [smul_eq_mul, ascPochhammer_eval_one, gaussCoeff_def,
    show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ascPochhammer_eval_ofReal]
  have : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  push_cast
  field_simp

/-- Equation (2.11): `Σ u_n zⁿ = ½ (1−z)^{−3/2} F(z)` for `|z| < 1`. -/
theorem hasSum_u {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n ↦ (u n : ℂ) * z ^ n) (1 / 2 * (1 - z) ^ (-(3 / 2 : ℂ)) * F z) := by
  obtain ⟨hF, hF'⟩ := hasSum_F hz
  obtain ⟨hH, hH'⟩ := hasSum_one_sub_cpow_neg (3 / 2) hz
  have hc := hasSum_sum_range_mul_of_summable_norm hF' hH'
  rw [hF.tsum_eq, hH.tsum_eq] at hc
  have h := hc.mul_left (1 / 2)
  convert h using 1
  · funext n
    rw [u_eq_convU, convU_def, mul_sum, mul_sum]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [hCoeff_def, ← pow_mul_pow_sub z (Nat.le_of_lt_succ (mem_range.mp hk))]
    push_cast
    ring
  · push_cast
    ring

/-- Proposition 3, initial value `Y_0 = 0`. -/
theorem Y_zero : Y 0 = 0 := by simp [Y_def]

/-- Equation (3.1): `Σ_{n≥1} Y_n zⁿ = (√π/2) z (1−z)^{−5/2} F(z)` for `|z| < 1`. -/
theorem hasSum_Y {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n ↦ (Y n : ℂ) * z ^ n)
      ((Real.sqrt π : ℂ) / 2 * z * (1 - z) ^ (-(5 / 2 : ℂ)) * F z) := by
  obtain ⟨hF, hF'⟩ := hasSum_F hz
  obtain ⟨hE, hE'⟩ := hasSum_one_sub_cpow_neg (5 / 2) hz
  have hc := hasSum_sum_range_mul_of_summable_norm hF' hE'
  rw [hF.tsum_eq, hE.tsum_eq] at hc
  have h := hc.mul_left ((Real.sqrt π : ℂ) / 2 * z)
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Y_zero, Complex.ofReal_zero, zero_mul, sub_zero]
  convert h using 1
  · funext n
    rw [Y_succ_eq, convS_def]
    push_cast
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [eCoeff_def, pow_succ z n, ← pow_mul_pow_sub z (Nat.le_of_lt_succ (mem_range.mp hk))]
    push_cast
    ring
  · push_cast
    ring

/-- Proposition 3, initial value `Y_1 = √π/2`. -/
theorem Y_one : Y 1 = Real.sqrt π / 2 := by rw [Y_succ_eq 0, convS_zero, mul_one]

/-- Proposition 3, the recurrence (1.14): `Y_{d+1} = (2 + 3/(4d²)) Y_d − Y_{d−1}` for `d ≥ 1`. -/
theorem Y_recurrence (d : ℕ) (hd : 1 ≤ d) :
    Y (d + 1) = (2 + 3 / (4 * (d : ℝ) ^ 2)) * Y d - Y (d - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rcases n with _ | n
  · rw [Y_succ_eq 1, Y_succ_eq 0, convS_one, convS_zero]
    simp only [zero_add, Nat.cast_one, one_pow, mul_one, tsub_self, Y_def, CharP.cast_eq_zero,
      ne_eq, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_self, not_false_eq_true, zero_rpow, zero_mul,
      sub_zero]
    ring
  · rw [show n + 1 + 1 + 1 = (n + 2) + 1 by ring, show n + 1 + 1 - 1 = n + 1 by omega,
      Y_succ_eq (n + 2), Y_succ_eq (n + 1), Y_succ_eq n]
    have h := convS_recurrence n
    have hd : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hd]
    have h2 : ((n : ℝ) + 2) ^ 2 ≠ 0 := by positivity
    have : convS (n + 2) = ((2 * ((n : ℝ) + 2) ^ 2 + 3 / 4) * convS (n + 1) -
        ((n : ℝ) + 2) ^ 2 * convS n) / ((n : ℝ) + 2) ^ 2 := by
      field_simp; linarith
    rw [this]
    field_simp

/-- Proposition 3 (1.14): `Y_0 = 0`, `Y_1 = √π/2`, and
`Y_{d+1} = (2 + 3/(4d²)) Y_d − Y_{d−1}` for `d ≥ 1`. -/
theorem prop3 :
    Y 0 = 0 ∧ Y 1 = Real.sqrt π / 2 ∧
      ∀ d : ℕ, 1 ≤ d → Y (d + 1) = (2 + 3 / (4 * (d : ℝ) ^ 2)) * Y d - Y (d - 1) :=
  ⟨Y_zero, Y_one, Y_recurrence⟩

end Papers.arxiv_2609_07802
