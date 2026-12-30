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

public import Papers.arxiv_2612_42617.GaussianDecayInstanceSumKernel
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The finite head and tail of the Gaussian-decay instance measurement term -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

/-- The Gaussian head with reciprocal rank weights, through rank m. -/
noncomputable def gaussianDecayInstanceHead (s : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, Real.exp (s*((j+1:ℕ):ℝ)^2)/((j+1:ℕ):ℝ)

/-- An empty tail is allowed. In an unsaturated tail the first omitted
eigenvalue is below c, and the remaining ratios are geometrically summable. -/
theorem gaussianDecay_instance_measurement_sum {η ν L U : ℝ} (hη : 0 < η)
    (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) :
    ∃ A B E : ℝ, 0 < A ∧ 0 < B ∧ 0 < E ∧ ∀ {p : ℕ}, 0 < p → ∀ (d : Fin p → ℝ),
      HasGaussianDecaySpectrum d η L U → ∀ (c : ℝ≥0), 0 < c → (c:ℝ) ≤ Real.exp (-η) →
      let m := min p ⌊Real.sqrt (Real.log (1/(c:ℝ))/η)⌋₊
      let H := gaussianDecayInstanceHead (η*(2-ν)) m
      A*((c:ℝ)^2*H) ≤ instancePerturbationSpectrum d ν c ∧
        instancePerturbationSpectrum d ν c ≤ B*((c:ℝ)^2*H) + E*((c:ℝ)^ν/m) := by
  let s := η*(2-ν)
  let β := η*(ν+1)
  let q := Real.exp (-β)
  have hβ : 0 < β := mul_pos hη (by linarith)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)
  obtain ⟨A,B,C,hA,hB,hC,hkernel⟩ := gaussianDecay_instance_kernel_bounds hη hν hL hLU
  let E := C*(1-q)⁻¹
  have hE : 0 < E := mul_pos hC (inv_pos.mpr (sub_pos.mpr hq'))
  refine ⟨A,B,E,hA,hB,hE,?_⟩
  intro p hp d hs c hc hc1 m H
  have hc' : 0 < (c:ℝ) := hc
  let z := Real.sqrt (Real.log (1/(c:ℝ))/η)
  have hz1 : 1 ≤ z := (gaussianDecay_index_iff (j:=1) zero_lt_one hη
    zero_lt_one hc').mp (by simpa using hc1)
  have hmp : m ≤ p := min_le_left ..
  have hm : 0 < m := lt_min hp (Nat.le_floor (by simpa [z] using hz1))
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hmz : (m:ℝ) ≤ z := (Nat.cast_le.mpr (min_le_right p ⌊z⌋₊)).trans
    (Nat.floor_le (by linarith))
  let w (j : ℕ) := if h : j < p then
    let D := d ⟨j,h⟩
    D^(ν+1) / ((D+c)^3 * eigenvalueCountAt d D) else 0
  let hterm (j : ℕ) := Real.exp (s*((j+1:ℕ):ℝ)^2)/((j+1:ℕ):ℝ)
  have hhead (j : ℕ) (hj : j < m) : A*hterm j ≤ w j ∧ w j ≤ B*hterm j := by
    have hjp := hj.trans_le hmp
    have hle : ((j+1:ℕ):ℝ) ≤ z := (Nat.cast_le.mpr hj).trans hmz
    have hcb : (c:ℝ) ≤ Real.exp (-η*((j+1:ℕ):ℝ)^2) := by
      simpa only [one_mul] using (gaussianDecay_index_iff
        (by positivity) hη zero_lt_one hc').mpr hle
    have hk := hkernel d hs ⟨j,hjp⟩ c hc'
    simpa [w,hjp,hterm,s] using And.intro (hk.1 hcb) hk.2.1
  have hheadbounds : A*H ≤ ∑ j ∈ Finset.range m, w j ∧
      ∑ j ∈ Finset.range m, w j ≤ B*H := by
    change A*(∑ j ∈ Finset.range m, hterm j) ≤ _ ∧ _ ≤ B*(∑ j ∈ Finset.range m, hterm j)
    simp only [Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j hj => (hhead j (Finset.mem_range.mp hj)).1,
      Finset.sum_le_sum fun j hj => (hhead j (Finset.mem_range.mp hj)).2⟩
  have htail0 : 0 ≤ ∑ k ∈ Finset.range (p-m), w (m+k) := by
    apply Finset.sum_nonneg
    intro k hk
    have hjp : m+k < p := by have := Finset.mem_range.mp hk; omega
    simp only [w,dite_eq_left hjp]
    have hd := (hs ⟨m+k,hjp⟩).1
    have hdi : 0 ≤ d ⟨m+k,hjp⟩ := (mul_nonneg hL.le (Real.exp_pos _).le).trans hd
    positivity
  have htail : (c:ℝ)^2*(∑ k ∈ Finset.range (p-m), w (m+k)) ≤ E*((c:ℝ)^ν/m) := by
    rcases eq_or_lt_of_le hmp with he | he
    · simp only [he, Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero]; positivity
    have hmin : m = min p ⌊z⌋₊ := rfl
    have hmf : m = ⌊z⌋₊ := by omega
    have hcut : z < (m:ℝ)+1 := by rw [hmf]; exact Nat.lt_floor_add_one _
    have hbase : Real.exp (-η*((m:ℝ)+1)^2) ≤ (c:ℝ) := by
      apply le_of_lt
      apply lt_of_not_ge
      intro hb
      have := (gaussianDecay_index_iff (j:=(m:ℝ)+1) (by positivity) hη
        zero_lt_one hc').mp (by simpa using hb)
      exact (not_le_of_gt hcut) this
    have hbpow := Real.rpow_le_rpow (Real.exp_pos _).le hbase (show 0 ≤ ν+1 by linarith)
    have hexp : Real.exp (-β*((m:ℝ)+1)^2) ≤ (c:ℝ)^(ν+1) := by
      convert hbpow using 1
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      dsimp only [β]
      ring
    have hpoint (k : ℕ) (hk : k < p-m) :
        (c:ℝ)^2*w (m+k) ≤ (C*((c:ℝ)^ν/m))*q^k := by
      have hjp : m+k < p := by omega
      have hkern := (hkernel d hs ⟨m+k,hjp⟩ c hc').2.2
      have hex : Real.exp (-β*((m+k+1:ℕ):ℝ)^2) ≤ Real.exp (-β*((m:ℝ)+1)^2)*q^k := by
        dsimp only [q]; rw [← Real.exp_natCast_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq : ((m:ℝ)+1)^2+k ≤ ((m+k+1:ℕ):ℝ)^2 := by
          push_cast
          nlinarith [Nat.cast_nonneg (α:=ℝ) k, mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
            (Nat.cast_nonneg (α:=ℝ) m), sq_nonneg (k:ℝ)]
        linarith [mul_le_mul_of_nonneg_left hsq hβ.le]
      have hden : (m:ℝ) ≤ ((m+k+1:ℕ):ℝ) := by exact_mod_cast (by omega : m ≤ m+k+1)
      calc (c:ℝ)^2*w (m+k) ≤ (c:ℝ)^2*((C/(c:ℝ)^3)*(Real.exp
        (-β*((m+k+1:ℕ):ℝ)^2)/((m+k+1:ℕ):ℝ))) := by
               apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
               simpa [w,hjp,β] using hkern
           _ ≤ (c:ℝ)^2*((C/(c:ℝ)^3)*(((c:ℝ)^(ν+1)*q^k)/m)) := by
               gcongr
               exact hex.trans (mul_le_mul_of_nonneg_right hexp (pow_nonneg hq.le _))
           _ = _ := by rw [Real.rpow_add_one hc'.ne']; field_simp
    let D := C*((c:ℝ)^ν/m)
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    calc
      _ = ∑ k ∈ Finset.range (p-m), (c:ℝ)^2*w (m+k) := by rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range (p-m), D*q^k :=
        Finset.sum_le_sum (fun k hk => hpoint k (Finset.mem_range.mp hk))
      _ = D*(∑ k ∈ Finset.range (p-m), q^k) := (Finset.mul_sum ..).symm
      _ ≤ D*(∑' k : ℕ, q^k) := mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hq.le hq').sum_le_tsum _ (fun k _ => pow_nonneg hq.le k)) hD
      _ = _ := by rw [tsum_geometric_of_lt_one hq.le hq']; dsimp [D,E]; ring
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
  · rw [mul_add]
    apply add_le_add _ htail
    rw [← mul_assoc,mul_comm B ((c:ℝ)^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left hheadbounds.2 (sq_nonneg _)

end Papers.arxiv_2612_42617
