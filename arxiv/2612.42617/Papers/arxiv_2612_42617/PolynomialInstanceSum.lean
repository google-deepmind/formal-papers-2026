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

public import Papers.arxiv_2612_42617.PolynomialInstanceSumKernel
public import Papers.arxiv_2612_42617.PolynomialInstanceHead
public import Papers.arxiv_2612_42617.PolynomialRegularity
import Mathlib.Algebra.Order.Floor.Semifield

/-! # The finite head of the polynomial fixed-instance measurement sum -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

private theorem power_le_headRate {m : ℕ} (hm : 0 < m) (s : ℝ) :
    (m : ℝ)^s ≤ polynomialHeadRate s m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  by_cases hs : 0 < s
  · simp [polynomialHeadRate,hs]
  by_cases hz : s = 0
  · simp [polynomialHeadRate,hz,Real.log_nonneg hm']
  · simp only [polynomialHeadRate,ite_eq_right hs,ite_eq_right hz]
    exact Real.rpow_le_one_of_one_le_of_nonpos hm' (le_of_not_gt hs)

/-- The finite spectrum truncates the power sum at p even when the measurement
variance is much smaller than the smallest eigenvalue. The lower estimate uses
only the head. The upper estimate also bounds a possibly empty finite tail. -/
theorem polynomial_instance_measurement_sum {a ν L U : ℝ} (ha : 0 < a)
    (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ {p : ℕ}, 0 < p → ∀ (d : Fin p → ℝ),
      HasPolynomialSpectrum d a L U → ∀ (c : ℝ≥0), 0 < c → (c:ℝ) ≤ 1 →
      let m := min p ⌊(1/(c:ℝ))^(a⁻¹)⌋₊
      let s := a*(2-ν)
      let H := ∑ j ∈ Finset.range m, ((j+1:ℕ):ℝ)^(s-1)
      l * ((c:ℝ)^2*H) ≤ instancePerturbationSpectrum d ν c ∧
        instancePerturbationSpectrum d ν c ≤ u * ((c:ℝ)^2*H) := by
  let s := a*(2-ν)
  let η := a*(ν+1)
  have hη : 0 < η := mul_pos ha (by linarith)
  obtain ⟨A,B,C,hA,hB,hC,hkernel⟩ := polynomial_instance_kernel_bounds ha hν hL hLU
  obtain ⟨v,_,hv,_,hheads⟩ := polynomial_head_sum_bounds s
  let E := C*2^(3*a)/(η*v)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨A,B+E,hA,add_pos hB hE,?_⟩
  intro p hp d hs c hc hc1 m _ H
  have hc' : 0 < (c:ℝ) := hc
  let z := (1/(c:ℝ))^(a⁻¹)
  have hz1 : 1 ≤ z := Real.one_le_rpow ((one_le_div hc').mpr hc1) (inv_nonneg.mpr ha.le)
  have hz := zero_lt_one.trans_le hz1
  have hza : z^a = 1/(c:ℝ) := Real.rpow_inv_rpow (by positivity) ha.ne'
  have hmp : m ≤ p := min_le_left ..
  have hm : 0 < m := lt_min hp (Nat.le_floor (by simpa [z] using hz1))
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hmz : (m:ℝ) ≤ z := (Nat.cast_le.mpr (min_le_right p ⌊z⌋₊)).trans (Nat.floor_le hz.le)
  let w (j : ℕ) := if h : j < p then
    let D := d ⟨j,h⟩
    D^(ν+1) / ((D+c)^3 * eigenvalueCountAt d D) else 0
  let hterm (j : ℕ) := ((j+1:ℕ):ℝ)^(s-1)
  have hhead (j : ℕ) (hj : j < m) : A*hterm j ≤ w j ∧ w j ≤ B*hterm j := by
    have hjp := hj.trans_le hmp
    have hle : ((j+1:ℕ):ℝ) ≤ z := (Nat.cast_le.mpr hj).trans hmz
    have hjpos : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
    have hr := Real.rpow_le_rpow hjpos.le hle ha.le
    rw [hza] at hr
    have hcb : (c:ℝ) ≤ ((j+1:ℕ):ℝ)^(-a) := by
      rw [Real.rpow_neg hjpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hjpos _)]
      simpa [mul_comm] using (le_div_iff₀ hc').mp hr
    have hk := hkernel d hs ⟨j,hjp⟩ c hc'
    simpa [w,hjp,hterm,s] using And.intro (hk.1 hcb) hk.2.1
  have hheadbounds : A*H ≤ ∑ j ∈ Finset.range m, w j ∧
      ∑ j ∈ Finset.range m, w j ≤ B*H := by
    change A*(∑ j ∈ Finset.range m, hterm j) ≤ _ ∧ _ ≤ B*(∑ j ∈ Finset.range m, hterm j)
    simp only [Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j hj => (hhead j (Finset.mem_range.mp hj)).1,
      Finset.sum_le_sum fun j hj => (hhead j (Finset.mem_range.mp hj)).2⟩
  have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htail0 : 0 ≤ ∑ j ∈ Finset.Ico m p, w j := by
    apply Finset.sum_nonneg
    intro j hj
    have hjp := (Finset.mem_Ico.mp hj).2
    simp only [w,dite_eq_left hjp]
    have hd := (hs ⟨j,hjp⟩).1
    have hdi : 0 ≤ d ⟨j, hjp⟩ := (show 0 ≤ L*((((⟨j, hjp⟩ :
      Fin p).val+1:ℕ):ℝ)^(-a)) by positivity).trans hd
    positivity
  have htail : ∑ j ∈ Finset.Ico m p, w j ≤ E*H := by
    rcases eq_or_lt_of_le hmp with he | he
    · simp [he,mul_nonneg hE.le hH]
    have hmin : m = min p ⌊z⌋₊ := rfl
    have hmf : m = ⌊z⌋₊ := by omega
    have hzm : z ≤ 2*(m:ℝ) := by
      have hh := Nat.div_two_lt_floor hz1
      rw [← hmf] at hh
      linarith
    have hr : 1/(c:ℝ)^3 ≤ (2:ℝ)^(3*a)*(m:ℝ)^(3*a) := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hm'.le]
      calc 1/(c:ℝ)^3 = z^(3*a) := by
             rw [mul_comm (3:ℝ), Real.rpow_mul hz.le, hza, Real.rpow_ofNat]
             ring
           _ ≤ _ := Real.rpow_le_rpow hz.le hzm (by positivity)
    have htp (j : ℕ) (hj : j ∈ Finset.Ico m p) :
        w j ≤ (C/(c:ℝ)^3)*((j+1:ℕ):ℝ)^(-η-1) := by
      have hjp := (Finset.mem_Ico.mp hj).2
      simpa [w,hjp,η] using (hkernel d hs ⟨j,hjp⟩ c hc').2.2
    have hts : ∑ j ∈ Finset.Ico m p, ((j+1:ℕ):ℝ)^(-η-1) ≤ (m:ℝ)^(-η)/η := by
      simpa only [show -(η+1) = -η-1 by ring, show 1-(η+1) = -η by ring,
        show η+1-1=η by ring] using polynomial_tail_sum (a:=η+1) (by linarith) hm hmp
    have hsum := (Finset.sum_le_sum htp).trans_eq (Finset.mul_sum ..).symm
    have hpow : (m:ℝ)^(3*a)*(m:ℝ)^(-η) = (m:ℝ)^s := by
      rw [← Real.rpow_add hm']; congr 1; dsimp only [η,s]; ring
    have hpay : v*(m:ℝ)^s ≤ H := (mul_le_mul_of_nonneg_left (power_le_headRate hm s) hv.le).trans
      (hheads m hm).1
    calc
      _ ≤ (C/(c:ℝ)^3) * ((m:ℝ)^(-η)/η) :=
        hsum.trans (mul_le_mul_of_nonneg_left hts (by positivity))
      _ ≤ (C*((2:ℝ)^(3*a)*(m:ℝ)^(3*a)))*((m:ℝ)^(-η)/η) := by
        rw [div_eq_mul_one_div C]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC.le) (by positivity)
      _ = E*(v*(m:ℝ)^s) := by
        rw [← hpow]
        dsimp only [E]
        field_simp [hv.ne',hη.ne']
      _ ≤ E*H := mul_le_mul_of_nonneg_left hpay hE.le
  have heq : instancePerturbationSpectrum d ν c = (c:ℝ)^2 * ∑ j ∈ Finset.range p, w j := by
    unfold instancePerturbationSpectrum
    rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [w,dite_eq_left i.isLt]
    ring
  rw [heq, ← Finset.sum_range_add_sum_Ico w hmp]
  constructor
  · rw [← mul_assoc, mul_comm A ((c:ℝ)^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hheadbounds.1.trans
      (le_add_of_nonneg_right htail0)) (sq_nonneg _)
  · rw [← mul_assoc, mul_comm (B+E) ((c:ℝ)^2), mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hheadbounds.2 htail) (sq_nonneg _)

/-- The noiseless endpoint of the spectral sum, also for singular covariances. -/
@[simp] theorem instancePerturbationSpectrum_zero {p : ℕ} (d : Fin p → ℝ) (ν : ℝ) :
    instancePerturbationSpectrum d ν 0 = 0 := by
  simp [instancePerturbationSpectrum]

end Papers.arxiv_2612_42617
