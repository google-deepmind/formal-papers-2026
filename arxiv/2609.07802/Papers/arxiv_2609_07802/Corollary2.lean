/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Elementary
public import Papers.arxiv_2609_07802.TailSums
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Papers.arxiv_2609_07802.Identify
import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2609_07802.Common

/-!
# Proof of Corollary 2 (Section 5)

Lower bound: `α_ℂ(d) − 8/(3π) ≥ τ_{C₀}(d)/(8π)` and each `w_{C₀}(k)` dominates
`G(k+1) − G(k)` for the antiderivative `G` of `(log x + C₀)/(x+1)³`.
Upper bound: summation by parts, packaged as the telescoping majorant
`Φ(k) = a_k/k² + 1/(2(k+1/2)²)`, `a_k = H_k + 6 log 2 − 10/3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Filter Topology

/-! ### Lower bound -/

/-- The antiderivative `G(x) = −(log x + C₀)/(2(x+1)²) + ½ (log x − log(x+1) + 1/(x+1))`. -/
def Gant (x : ℝ) : ℝ :=
  -(Real.log x + C0) / (2 * (x + 1) ^ 2) + 1 / 2 * (Real.log x - Real.log (x + 1) + 1 / (x + 1))

theorem hasDerivAt_Gant {x : ℝ} (hx : 0 < x) :
    HasDerivAt Gant ((Real.log x + C0) / (x + 1) ^ 3) x := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 : HasDerivAt (fun x ↦ Real.log x + C0) (1 / x) x := by
    simpa [one_div] using (Real.hasDerivAt_log hx.ne').add_const C0
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * (x + 1) ^ 2) (2 * (2 * (x + 1))) x := by
    have := ((hasDerivAt_id x).add_const (1 : ℝ)).pow 2
    simpa using this.const_mul 2
  have h3 : HasDerivAt (fun x ↦ Real.log (x + 1)) (1 / (x + 1)) x := by
    have := ((hasDerivAt_id x).add_const (1 : ℝ)).log hx1.ne'
    simpa [one_div] using this
  have h4 : HasDerivAt (fun x : ℝ ↦ 1 / (x + 1)) (-(1 / (x + 1) ^ 2)) x := by
    have := ((hasDerivAt_id x).add_const (1 : ℝ)).inv hx1.ne'
    convert this using 1
    · funext y; simp [one_div]
    · simp only [id]; ring
  have hG := (h1.neg.div h2 (by positivity)).add
    ((((Real.hasDerivAt_log hx.ne').sub h3).add h4).const_mul (1 / 2 : ℝ))
  unfold Gant
  convert hG using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

private theorem log_succ_le (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) ≤ Real.log k + 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / k by positivity)
  rw [Real.log_div (by positivity) hk'.ne'] at h
  have : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
  linarith

/-- Bernoulli's inequality for the exponent `3/2`: `k^{3/2} (1 + 3/(2k)) ≤ (k+1)^{3/2}`. -/
private theorem rpow_three_halves_bernoulli {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ ((3 : ℝ) / 2) * (1 + 3 / 2 * (1 / k)) ≤ ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hb := one_add_mul_self_le_rpow_one_add (s := 1 / (k : ℝ)) (by
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith) (p := 3 / 2) (by norm_num)
  have : ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) =
      (k : ℝ) ^ ((3 : ℝ) / 2) * (1 + 1 / k) ^ ((3 : ℝ) / 2) := by
    rw [← Real.mul_rpow hk0.le (by positivity)]; congr 1; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- `(log(k+1) + C₀)/(k+1)³ < w_{C₀}(k) = (log k + C₀)/(k^{3/2}(k+1)^{3/2})`. -/
private theorem log_succ_div_cube_lt_wt (k : ℕ) (hk : 1 ≤ k) :
    (Real.log ((k : ℝ) + 1) + C0) / ((k : ℝ) + 1) ^ 3 < wt C0 k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hC := two_thirds_lt_C0
  have hlk := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  rw [wt_def]
  set A := Real.log k + C0 with hA
  have hApos : 2 / 3 < A := by linarith
  have hl1 := log_succ_le k hk
  have hP : 0 < (k : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hQ : 0 < ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
  have hQ2 : ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]; norm_num
  rw [hQ2, div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : (Real.log ((k : ℝ) + 1) + C0) * (k : ℝ) ^ ((3 : ℝ) / 2) <
      A * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    calc (Real.log ((k : ℝ) + 1) + C0) * (k : ℝ) ^ ((3 : ℝ) / 2)
        ≤ (A + 1 / k) * (k : ℝ) ^ ((3 : ℝ) / 2) := by
          apply mul_le_mul_of_nonneg_right _ hP.le; linarith
      _ < A * ((k : ℝ) ^ ((3 : ℝ) / 2) * (1 + 3 / 2 * (1 / k))) := by
          have h0 : 0 < 1 / (k : ℝ) := by positivity
          have h := mul_pos (by linarith : (0 : ℝ) < 3 / 2 * A - 1) (mul_pos hP h0)
          have e : A * ((k : ℝ) ^ ((3 : ℝ) / 2) * (1 + 3 / 2 * (1 / k))) -
              (A + 1 / k) * (k : ℝ) ^ ((3 : ℝ) / 2) =
              (3 / 2 * A - 1) * ((k : ℝ) ^ ((3 : ℝ) / 2) * (1 / k)) := by ring
          linarith
      _ ≤ A * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by gcongr; exact rpow_three_halves_bernoulli hk
  calc (Real.log ((k : ℝ) + 1) + C0) * ((k : ℝ) ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2))
      = ((Real.log ((k : ℝ) + 1) + C0) * (k : ℝ) ^ ((3 : ℝ) / 2)) *
          ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by ring
    _ < (A * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
        mul_lt_mul_of_pos_right key hQ
    _ = A * (((k : ℝ) + 1) ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by ring

/-- `G(k+1) − G(k) < w_{C₀}(k)` and `0 < G(k+1) − G(k)`. -/
theorem Gant_step (k : ℕ) (hk : 1 ≤ k) :
    0 < Gant ((k : ℝ) + 1) - Gant k ∧ Gant ((k : ℝ) + 1) - Gant k < wt C0 k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_hasDerivAt_eq_slope Gant
    (fun x ↦ (Real.log x + C0) / (x + 1) ^ 3) (show (k : ℝ) < k + 1 by linarith)
    (fun x hx ↦ (hasDerivAt_Gant (by linarith [hx.left])).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_Gant (by linarith [hx.left]))
  rw [show (k : ℝ) + 1 - k = 1 by ring, div_one] at hξ
  rw [← hξ]
  have hξ0 : 0 < ξ := by linarith
  have hlogξ : 0 ≤ Real.log ξ := Real.log_nonneg (by linarith)
  have hC := two_thirds_lt_C0
  refine ⟨by positivity, ?_⟩
  -- `g(ξ) ≤ (log(k+1) + C₀)/(k+1)³`
  have h1 : (Real.log ξ + C0) / (ξ + 1) ^ 3 ≤
      (Real.log ((k : ℝ) + 1) + C0) / ((k : ℝ) + 1) ^ 3 := by
    have hl : Real.log ξ ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hξ0 hξ2.le
    have hp : ((k : ℝ) + 1) ^ 3 ≤ (ξ + 1) ^ 3 := by gcongr
    calc (Real.log ξ + C0) / (ξ + 1) ^ 3 ≤ (Real.log ((k : ℝ) + 1) + C0) / (ξ + 1) ^ 3 := by
          gcongr
      _ ≤ (Real.log ((k : ℝ) + 1) + C0) / ((k : ℝ) + 1) ^ 3 := by
          apply div_le_div_of_nonneg_left (by linarith [Real.log_nonneg (by linarith :
            (1 : ℝ) ≤ (k : ℝ) + 1)]) (by positivity) hp
  exact h1.trans_lt (log_succ_div_cube_lt_wt k hk)

theorem tendsto_Gant : Tendsto (fun k : ℕ ↦ Gant k) atTop (𝓝 0) := by
  have hlog := tendsto_log_div_sq
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlog1 : Tendsto (fun k : ℕ ↦ Real.log (1 + 1 / (k : ℝ))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [add_zero, Real.log_one] at h
    exact h
  -- bound `|G(k)|` by a null sequence
  have hbound : ∀ᶠ k : ℕ in atTop, |Gant k| ≤
      (Real.log k / (k : ℝ) ^ 2 + C0 * (1 / ((k : ℝ) + 1))) / 2 +
        1 / 2 * (Real.log (1 + 1 / (k : ℝ)) + 1 / ((k : ℝ) + 1)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hl := Real.log_nonneg hk'
    have hC := C0_pos
    have hl1 : Real.log k - Real.log ((k : ℝ) + 1) = -Real.log (1 + 1 / (k : ℝ)) := by
      rw [← Real.log_div hk0.ne' (by positivity), ← Real.log_inv]
      congr 1; field_simp
    have hl1pos : 0 ≤ Real.log (1 + 1 / (k : ℝ)) := Real.log_nonneg (by
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith)
    unfold Gant
    rw [hl1]
    have e1 : (Real.log k + C0) / (2 * ((k : ℝ) + 1) ^ 2) ≤
        (Real.log k / (k : ℝ) ^ 2 + C0 * (1 / ((k : ℝ) + 1))) / 2 := by
      have h1 : Real.log k / ((k : ℝ) + 1) ^ 2 ≤ Real.log k / (k : ℝ) ^ 2 := by
        gcongr; linarith
      have h2 : C0 / ((k : ℝ) + 1) ^ 2 ≤ C0 * (1 / ((k : ℝ) + 1)) := by
        rw [mul_one_div]; gcongr; nlinarith
      rw [show (Real.log k + C0) / (2 * ((k : ℝ) + 1) ^ 2) =
          (Real.log k / ((k : ℝ) + 1) ^ 2 + C0 / ((k : ℝ) + 1) ^ 2) / 2 by field_simp]
      exact div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)
    have e0 : -(Real.log k + C0) / (2 * ((k : ℝ) + 1) ^ 2) =
        -((Real.log k + C0) / (2 * ((k : ℝ) + 1) ^ 2)) := neg_div _ _
    rw [e0]
    have e2 : 0 ≤ (Real.log k + C0) / (2 * ((k : ℝ) + 1) ^ 2) := by positivity
    have e3 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  refine squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbound) ?_
  have := (((hlog.add (hinv.const_mul C0)).div_const 2).add
    ((hlog1.add hinv).const_mul (1 / 2)))
  simpa using this

/-- `τ_{C₀}(d) > −G(d)`. -/
theorem neg_Gant_lt_tailWt (d : ℕ) (hd : 1 ≤ d) : -Gant d < tailWt C0 d := by
  have hstep : ∀ j, Gant ((d + j : ℕ) + 1 : ℝ) - Gant (d + j : ℕ) < wt C0 (d + j) :=
    fun j ↦ (Gant_step (d + j) (by omega)).right
  have hnn : ∀ j, 0 ≤ Gant ((d + j : ℕ) + 1 : ℝ) - Gant (d + j : ℕ) :=
    fun j ↦ (Gant_step (d + j) (by omega)).left.le
  have htel : HasSum (fun j ↦ Gant ((d + j : ℕ) + 1 : ℝ) - Gant (d + j : ℕ)) (-Gant d) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hpart : ∀ M, ∑ j ∈ range M, (Gant ((d + j : ℕ) + 1 : ℝ) - Gant (d + j : ℕ)) =
        Gant ((d + M : ℕ) : ℝ) - Gant d := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [sum_range_succ, ih]; push_cast; ring_nf
    simp_rw [hpart]
    have := (tendsto_Gant.comp (tendsto_add_atTop_nat d)).sub_const (Gant d)
    simp only [zero_sub] at this
    refine this.congr fun M ↦ ?_
    simp [Function.comp, add_comm]
  exact hasSum_lt (fun j ↦ (hstep j).le) (hstep 0) htel (hasSum_wt_shift C0 d)

/-- Corollary 2, lower bound. -/
theorem corollary2_lower (d : ℕ) (hd : 1 ≤ d) : 8 / (3 * π) + Lambda d < alphaC d := by
  have h1 := le_alphaC_sub_of_le_Eseq hd (c := C0) fun k hk ↦ C0_le_Eseq k (hd.trans hk)
  have h2 := neg_Gant_lt_tailWt d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpi := Real.pi_pos
  have hΛ : Lambda d = -Gant d / (8 * π) := by
    rw [Lambda_def, Gant, ell_eq_log_add]
    have : Real.log (1 + 1 / (d : ℝ)) = Real.log ((d : ℝ) + 1) - Real.log d := by
      rw [← Real.log_div (by positivity) hd'.ne']; congr 1; field_simp
    rw [this]
    field_simp
    ring
  have : -Gant d / (8 * π) < tailWt C0 d / (8 * π) := div_lt_div_of_pos_right h2 (by positivity)
  linarith

/-! ### Upper bound -/

/-- `a_k = H_k + 6 log 2 − 10/3`. -/
def acor (k : ℕ) : ℝ := (harmonic k : ℝ) + 6 * Real.log 2 - 10 / 3

theorem acor_def (k : ℕ) : acor k = (harmonic k : ℝ) + 6 * Real.log 2 - 10 / 3 := (rfl)

theorem acor_pos (k : ℕ) (hk : 1 ≤ k) : 0 < acor k := by
  rw [acor_def]
  have h1 := log_add_one_le_harmonic k
  push_cast at h1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : Real.log 2 ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  have h2 := Real.log_two_gt_d9
  linarith

/-- The telescoping majorant `Φ(k) = a_k/k² + 1/(2(k+1/2)²)`. -/
def Phi (k : ℕ) : ℝ := acor k / (k : ℝ) ^ 2 + 1 / (2 * ((k : ℝ) + 1 / 2) ^ 2)

theorem Phi_def (k : ℕ) : Phi k = acor k / (k : ℝ) ^ 2 + 1 / (2 * ((k : ℝ) + 1 / 2) ^ 2) := (rfl)

/-- `a_k/(8π k(k+1)√(k(k+1))) < a_k (1/k² − 1/(k+1)²)/(16π)`, using `2√(k(k+1)) < 2k + 1`. -/
private theorem acor_div_lt_acor_mul_sub (k : ℕ) (hk : 1 ≤ k) :
    acor k / (8 * π * ((k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)))) <
      acor k * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) / (16 * π) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have ha := acor_pos k hk
  set g := Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) with hg_def
  have hg2 : g ^ 2 = (k : ℝ) * ((k : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hg0 : 0 < g := Real.sqrt_pos.mpr (by positivity)
  have hgu : 2 * g < 2 * (k : ℝ) + 1 := by nlinarith
  have e : 1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2 =
      (2 * k + 1) / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
    field_simp; ring
  have key : 2 < (2 * (k : ℝ) + 1) * g / ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  calc acor k / (8 * π * ((k : ℝ) * ((k : ℝ) + 1) * g))
      = acor k / (8 * π) * (1 / ((k : ℝ) * ((k : ℝ) + 1) * g)) := by
        field_simp
    _ < acor k / (8 * π) * (1 / ((k : ℝ) * ((k : ℝ) + 1) * g) *
          ((2 * (k : ℝ) + 1) * g / ((k : ℝ) * ((k : ℝ) + 1)) / 2)) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        have h0 : 0 < 1 / ((k : ℝ) * ((k : ℝ) + 1) * g) := by positivity
        have : 1 < (2 * (k : ℝ) + 1) * g / ((k : ℝ) * ((k : ℝ) + 1)) / 2 := by linarith
        nlinarith
    _ = acor k * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) / (16 * π) := by
        rw [e]; field_simp; ring

/-- `a_k (1/k² − 1/(k+1)²) < Φ(k) − Φ(k+1)`. -/
private theorem acor_mul_sub_lt_Phi_sub (k : ℕ) :
    acor k * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) < Phi k - Phi (k + 1) := by
  rw [Phi_def, Phi_def]
  have hsucc : acor (k + 1) = acor k + 1 / ((k : ℝ) + 1) := by
    rw [acor_def, acor_def, harmonic_succ]; push_cast; ring
  rw [hsucc]
  push_cast
  -- `ψ(k) − ψ(k+1) > 1/(k+1)³`
  have hψ : 1 / ((k : ℝ) + 1) ^ 3 < 1 / (2 * ((k : ℝ) + 1 / 2) ^ 2) -
      1 / (2 * ((k : ℝ) + 1 + 1 / 2) ^ 2) := by
    rw [show 1 / (2 * ((k : ℝ) + 1 / 2) ^ 2) - 1 / (2 * ((k : ℝ) + 1 + 1 / 2) ^ 2) =
        ((k : ℝ) + 1) / (((k : ℝ) + 1 / 2) ^ 2 * ((k : ℝ) + 3 / 2) ^ 2) by field_simp; ring]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (k : ℝ)]
  have e : (acor k + 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 =
      acor k / ((k : ℝ) + 1) ^ 2 + 1 / ((k : ℝ) + 1) ^ 3 := by
    field_simp
  rw [e]
  have : acor k * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) =
      acor k / (k : ℝ) ^ 2 - acor k / ((k : ℝ) + 1) ^ 2 := by ring
  linarith

theorem Delta_lt_Phi_sub (k : ℕ) (hk : 1 ≤ k) : Delta k < (Phi k - Phi (k + 1)) / (16 * π) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hT := theorem1_upper k hk
  -- `1/(k^{3/2}(k+1)^{3/2}) < (1/k² − 1/(k+1)²)/2`
  have hP : 8 * π * (k : ℝ) ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) =
      8 * π * ((k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hk0.le (by norm_num),
      Real.rpow_add' (by positivity) (by norm_num), Real.rpow_one, Real.rpow_one,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hk0.le]
    ring
  rw [hP, ← acor_def] at hT
  calc Delta k < acor k * (1 / (k : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2) / (16 * π) :=
        hT.trans (acor_div_lt_acor_mul_sub k hk)
    _ < (Phi k - Phi (k + 1)) / (16 * π) :=
        div_lt_div_of_pos_right (acor_mul_sub_lt_Phi_sub k) (by positivity)

theorem tendsto_Phi : Tendsto Phi atTop (𝓝 0) := by
  have hlog := tendsto_log_div_sq
  have hinv2 := tendsto_inv_sq
  have hψ : Tendsto (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_ hinv2
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hupper : Tendsto (fun k : ℕ ↦ Real.log k / (k : ℝ) ^ 2 + 4 * (1 / (k : ℝ) ^ 2)) atTop
      (𝓝 0) := by simpa using hlog.add (hinv2.const_mul 4)
  have ha : Tendsto (fun k : ℕ ↦ acor k / (k : ℝ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have := acor_pos k hk; positivity
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hle : acor k ≤ Real.log k + 4 := by
        rw [acor_def]
        have hH := harmonic_le_one_add_log k
        have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        linarith
      calc acor k / (k : ℝ) ^ 2 ≤ (Real.log k + 4) / (k : ℝ) ^ 2 := by gcongr
        _ = Real.log k / (k : ℝ) ^ 2 + 4 * (1 / (k : ℝ) ^ 2) := by ring
  have := ha.add hψ
  rw [add_zero] at this
  exact this.congr fun k ↦ (Phi_def k).symm

/-- Corollary 2, upper bound. -/
theorem corollary2_upper (d : ℕ) (hd : 1 ≤ d) : alphaC d < 8 / (3 * π) + Omega d := by
  have hpi := Real.pi_pos
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  -- `α_d − 8/(3π) = Σ_j Δ_{d+j}`
  have hΔpos : ∀ j, 0 ≤ Delta (d + j) := fun j ↦
    ((theorem1_lower_pos (d + j) (by omega)).trans (theorem1_lower (d + j) (by omega))).le
  have hsumΔ : HasSum (fun j ↦ Delta (d + j)) (alphaC d - 8 / (3 * π)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hΔpos]
    refine (tendsto_alphaC_shift d).congr fun M ↦ ?_
    exact alphaC_sub_eq_sum d M
  have hstep : ∀ j, Delta (d + j) < (Phi (d + j) - Phi (d + j + 1)) / (16 * π) :=
    fun j ↦ Delta_lt_Phi_sub (d + j) (by omega)
  have htel : HasSum (fun j ↦ (Phi (d + j) - Phi (d + j + 1)) / (16 * π)) (Phi d / (16 * π)) := by
    have hnn : ∀ j, 0 ≤ (Phi (d + j) - Phi (d + j + 1)) / (16 * π) :=
      fun j ↦ (hΔpos j).trans (hstep j).le
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hpart : ∀ M, ∑ j ∈ range M, (Phi (d + j) - Phi (d + j + 1)) / (16 * π) =
        (Phi d - Phi (d + M)) / (16 * π) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih => rw [sum_range_succ, ih, show d + (M + 1) = d + M + 1 by ring]; ring
    simp_rw [hpart]
    have := ((tendsto_const_nhds (x := Phi d)).sub
      (tendsto_Phi.comp (tendsto_add_atTop_nat d))).div_const (16 * π)
    simp only [sub_zero] at this
    refine this.congr fun M ↦ ?_
    simp [Function.comp, add_comm]
  have hlt := hasSum_lt (fun j ↦ (hstep j).le) (hstep 0) hsumΔ htel
  -- `Φ(d) < 16π Ω_d`
  have hΦ : Phi d < 16 * π * Omega d := by
    rw [Phi_def, acor_def, Omega_def, ell_def]
    have hH := harmonic_sub_log_sub_gamma_lt d hd
    have e : 16 * π * ((Real.log d + Real.eulerMascheroniConstant + 6 * Real.log 2 - 17 / 6) /
        (16 * π * (d : ℝ) ^ 2) +
          (3 * (d : ℝ) + 1) / (32 * π * (d : ℝ) ^ 3 * (2 * (d : ℝ) + 1) ^ 2)) =
        (Real.log d + Real.eulerMascheroniConstant + 6 * Real.log 2 - 10 / 3 + 1 / (2 * d)) /
          (d : ℝ) ^ 2 + 1 / (2 * ((d : ℝ) + 1 / 2) ^ 2) := by
      field_simp; ring
    rw [e]
    have : ((harmonic d : ℝ) + 6 * Real.log 2 - 10 / 3) / (d : ℝ) ^ 2 <
        (Real.log d + Real.eulerMascheroniConstant + 6 * Real.log 2 - 10 / 3 + 1 / (2 * d)) /
          (d : ℝ) ^ 2 := by
      apply div_lt_div_of_pos_right _ (by positivity); linarith
    linarith
  have : Phi d / (16 * π) < Omega d := by rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

end Papers.arxiv_2609_07802
