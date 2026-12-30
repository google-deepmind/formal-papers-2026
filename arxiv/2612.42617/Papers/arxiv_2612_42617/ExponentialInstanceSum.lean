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

public import Papers.arxiv_2612_42617.ExponentialInstanceSumKernel
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The finite geometrically weighted harmonic head of the instance measurement loss -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

/-- The finite dimension caps the cutoff even for arbitrarily accurate measurements.
When the tail is nonempty, its geometric sum is bounded by a constant times the
last included term. All constants are uniform in the noise level and dimension. -/
theorem exponential_instance_measurement_sum {η ν L U : ℝ} (hη : 0 < η)
    (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ {p : ℕ}, 0 < p → ∀ (d : Fin p → ℝ),
      HasExponentialSpectrum d η L U → ∀ (c : ℝ≥0), 0 < c → (c:ℝ) ≤ Real.exp (-η) →
      let m := min p ⌊Real.log (1/(c:ℝ))/η⌋₊
      let s := η*(2-ν)
      let H := ∑ j ∈ Finset.range m, Real.exp (s*((j+1:ℕ):ℝ))/((j+1:ℕ):ℝ)
      l * ((c:ℝ)^2*H) ≤ instancePerturbationSpectrum d ν c ∧
        instancePerturbationSpectrum d ν c ≤ u * ((c:ℝ)^2*H) := by
  let s := η*(2-ν)
  let β := η*(ν+1)
  let q := Real.exp (-β)
  have hβ : 0 < β := mul_pos hη (by linarith)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)
  obtain ⟨A,B,C,hA,hB,hC,hkernel⟩ := exponential_instance_kernel_bounds hη hν hL hLU
  let E := C*Real.exp s*(1-q)⁻¹
  have hE : 0 < E := mul_pos (mul_pos hC (Real.exp_pos _)) (inv_pos.mpr (sub_pos.mpr hq'))
  refine ⟨A,B+E,hA,add_pos hB hE,?_⟩
  intro p hp d hs c hc hc1 m _ H
  have hc' : 0 < (c:ℝ) := hc
  let z := Real.log (1/(c:ℝ))/η
  have hz1 : 1 ≤ z := (exponential_index_iff (j:=1) hη zero_lt_one hc').mp (by simpa using hc1)
  have hmp : m ≤ p := min_le_left ..
  have hm : 0 < m := lt_min hp (Nat.le_floor (by simpa [z] using hz1))
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hmz : (m:ℝ) ≤ z := (Nat.cast_le.mpr (min_le_right p ⌊z⌋₊)).trans
    (Nat.floor_le (by linarith))
  let w (j : ℕ) := if h : j < p then
    let D := d ⟨j,h⟩
    D^(ν+1) / ((D+c)^3 * eigenvalueCountAt d D) else 0
  let hterm (j : ℕ) := Real.exp (s*((j+1:ℕ):ℝ))/((j+1:ℕ):ℝ)
  have hhead (j : ℕ) (hj : j < m) : A*hterm j ≤ w j ∧ w j ≤ B*hterm j := by
    have hjp := hj.trans_le hmp
    have hle : ((j+1:ℕ):ℝ) ≤ z := (Nat.cast_le.mpr hj).trans hmz
    have hcb : (c:ℝ) ≤ Real.exp (-η*((j+1:ℕ):ℝ)) := by
      simpa only [one_mul] using (exponential_index_iff hη zero_lt_one hc').mpr hle
    have hk := hkernel d hs ⟨j,hjp⟩ c hc'
    simpa [w,hjp,hterm,s] using And.intro (hk.1 hcb) hk.2.1
  have hheadbounds : A*H ≤ ∑ j ∈ Finset.range m, w j ∧
      ∑ j ∈ Finset.range m, w j ≤ B*H := by
    change A*(∑ j ∈ Finset.range m, hterm j) ≤ _ ∧ _ ≤ B*(∑ j ∈ Finset.range m, hterm j)
    simp only [Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j hj => (hhead j (Finset.mem_range.mp hj)).1,
      Finset.sum_le_sum fun j hj => (hhead j (Finset.mem_range.mp hj)).2⟩
  have hlast : Real.exp (s*m)/m ≤ H := by
    change _ ≤ ∑ j ∈ Finset.range m, hterm j
    have hmem : m-1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hsum := Finset.single_le_sum (f:=hterm) (fun j _ => by dsimp [hterm]; positivity) hmem
    simpa only [hterm, Nat.sub_add_cancel hm] using hsum
  have hH : 0 ≤ H := (div_nonneg (Real.exp_pos _).le hm'.le).trans hlast
  have htail0 : 0 ≤ ∑ k ∈ Finset.range (p-m), w (m+k) := by
    apply Finset.sum_nonneg
    intro k hk
    have hjp : m+k < p := by have := Finset.mem_range.mp hk; omega
    simp only [w,dite_eq_left hjp]
    have hd := (hs ⟨m+k,hjp⟩).1
    have hdi : 0 ≤ d ⟨m+k,hjp⟩ := (mul_nonneg hL.le (Real.exp_pos _).le).trans hd
    positivity
  have htail : ∑ k ∈ Finset.range (p-m), w (m+k) ≤ E*H := by
    rcases eq_or_lt_of_le hmp with he | he
    · simp [he,mul_nonneg hE.le hH]
    have hmin : m = min p ⌊z⌋₊ := rfl
    have hmf : m = ⌊z⌋₊ := by omega
    have hcut : z < (m:ℝ)+1 := by rw [hmf]; exact Nat.lt_floor_add_one _
    have hcut' := (div_lt_iff₀ hη).mp hcut
    have hbase : Real.exp (-η*((m:ℝ)+1)) ≤ (c:ℝ) := by
      have h := Real.exp_le_exp.mpr (show -η*((m:ℝ)+1) ≤ -Real.log (1/(c:ℝ)) by linarith)
      rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hc'), one_div, inv_inv] at h
      exact h
    have hcoef : Real.exp (-β*((m:ℝ)+1))/(c:ℝ)^3 ≤ Real.exp s*Real.exp (s*m) := by
      apply (div_le_iff₀ (pow_pos hc' 3)).mpr
      calc _ = (Real.exp s*Real.exp (s*m))*Real.exp (-η*((m:ℝ)+1))^3 := by
                rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
                congr 1
                dsimp [s,β]
                ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
             (Real.exp_pos _).le hbase _) (by positivity)
    have hpoint (k : ℕ) (hk : k < p-m) :
        w (m+k) ≤ (C*Real.exp s*(Real.exp (s*m)/m))*q^k := by
      have hjp : m+k < p := by omega
      have hkern := (hkernel d hs ⟨m+k,hjp⟩ c hc').2.2
      have hex : Real.exp (-β*((m+k+1:ℕ):ℝ)) = Real.exp (-β*((m:ℝ)+1))*q^k := by
        dsimp only [q]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      have hden : (m:ℝ) ≤ ((m+k+1:ℕ):ℝ) := by exact_mod_cast (by omega : m ≤ m+k+1)
      calc w (m+k) ≤ (C/(c:ℝ)^3)*(Real.exp (-β*((m+k+1:ℕ):ℝ))/((m+k+1:ℕ):ℝ)) := by
               simpa [w,hjp,β] using hkern
           _ ≤ (C/(c:ℝ)^3)*(Real.exp (-β*((m+k+1:ℕ):ℝ))/m) :=
             mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
               (Real.exp_pos _).le hm' hden) (by positivity)
           _ = (C*(Real.exp (-β*((m:ℝ)+1))/(c:ℝ)^3)/m)*q^k := by rw [hex]; ring
           _ ≤ (C*(Real.exp s*Real.exp (s*m))/m)*q^k :=
             mul_le_mul_of_nonneg_right
               (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hC.le) hm'.le)
                 (pow_nonneg hq.le _)
           _ = _ := by ring
    let D := C*Real.exp s*(Real.exp (s*m)/m)
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    calc
      _ ≤ ∑ k ∈ Finset.range (p-m), D*q^k :=
        Finset.sum_le_sum (fun k hk => hpoint k (Finset.mem_range.mp hk))
      _ = D*(∑ k ∈ Finset.range (p-m), q^k) := (Finset.mul_sum ..).symm
      _ ≤ D*(∑' k : ℕ, q^k) := mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hq.le hq').sum_le_tsum _ (fun k _ => pow_nonneg hq.le k)) hD
      _ = E*(Real.exp (s*m)/m) := by rw [tsum_geometric_of_lt_one hq.le hq']; dsimp [D,E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlast hE.le
  have heq : instancePerturbationSpectrum d ν c = (c:ℝ)^2 * ∑ j ∈ Finset.range p, w j := by
    unfold instancePerturbationSpectrum
    rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [w,dite_eq_left i.isLt]
    ring
  have hsplit : (∑ j ∈ Finset.range p, w j) =
      (∑ j ∈ Finset.range m, w j) + ∑ k ∈ Finset.range (p-m), w (m+k) := by
    rw [← Finset.sum_range_add, Nat.add_sub_of_le hmp]
  rw [heq, hsplit]
  constructor
  · rw [← mul_assoc, mul_comm A ((c:ℝ)^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hheadbounds.1.trans
      (le_add_of_nonneg_right htail0)) (sq_nonneg _)
  · rw [← mul_assoc, mul_comm (B+E) ((c:ℝ)^2), mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hheadbounds.2 htail) (sq_nonneg _)

end Papers.arxiv_2612_42617
