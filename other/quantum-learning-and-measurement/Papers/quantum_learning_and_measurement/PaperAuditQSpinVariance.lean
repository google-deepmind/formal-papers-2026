/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PaperAuditQSpinEstimate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # The zero mean and variance for an even number of qubits -/

open Phase Finset
noncomputable section
namespace QuantumLearning.PaperAuditQ.Spin

theorem centered_sum {j l : ℕ} (h : l ≤ j) :
    ∑ x, (center (2*j) l x)^2 * reading (bit x) = 0 := by
  let s := j-l
  let t := j+l
  let f := fun k : ℕ => (layer (2*j) s t k)^2 * (((2*j:ℕ):ℝ)-2*k)
  have ht : t ≤ 2*j := by unfold t; omega
  have he : ∑ x, (center (2*j) l x)^2 * reading (bit x) =
      ∑ k ∈ Icc s t, (2*j).choose k * f k := by
    rw [← sum_window ht (f := f) (fun k hk => by unfold f; rw [layer,ite_eq_right hk]; simp)]
    simp only [f,center,band,sign_sum,Nat.mul_div_cancel_left _ (by decide : 0 < 2),s,t]
  rw [he]
  let g := fun k : ℕ => ((2*j:ℕ).choose k : ℝ) * f k
  have hr (k : ℕ) (hk : k ∈ Icc s t) : 2*j-k ∈ Icc s t := by
    unfold s t at *
    rw [mem_Icc] at hk ⊢
    omega
  have hh : ∑ k ∈ Icc s t, g k = ∑ k ∈ Icc s t, -g k := by
    refine sum_bij (fun k _ => 2*j-k) hr ?_ ?_ ?_
    · intro k hk i hi hki
      have hk' := (mem_Icc.mp hk).2
      have hi' := (mem_Icc.mp hi).2
      omega
    · intro k hk
      have hk' := (mem_Icc.mp hk).2
      exact ⟨_,hr k hk,by omega⟩
    · intro k hk
      have hk' : k ≤ 2*j := (mem_Icc.mp hk).2.trans ht
      unfold g f
      rw [← mul_assoc,layer_mass ht hk,← mul_assoc,layer_mass ht (hr k hk),Nat.cast_sub hk']
      ring
  rw [sum_neg_distrib] at hh
  change ∑ k ∈ Icc s t, g k = 0
  linarith only [hh]

theorem output_zero {j l : ℕ} (h : l ≤ j) (v : ℝ) :
    ∑ y, reading y * rp (effect (center (2*j) l) y) (Stream.tensor (base (Fin (2*j)) v)) = 0 := by
  have he {m : ℕ} (x : Finset (Fin m)) :
      ∑ y, reading y * weight (law v (bit x)) y = v * reading (bit x) := by
    simp only [reading,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [one_site]
    simp only [law,(kernel_moments _ _).1,(kernel_moments _ _).2,prod_const_one,mul_one]
  simp only [nominal_law,mul_sum]
  rw [sum_comm]
  calc
    _ = v * ∑ x, (center (2*j) l x)^2 * reading (bit x) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      conv_rhs => rw [mul_left_comm,← he x,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by rw [centered_sum h,mul_zero]

theorem variance {j l : ℕ} (h : l ≤ j) (v : ℝ) :
    let a := center (2*j) l
    let p := fun y => rp (effect a y) (Stream.tensor (base (Fin (2*j)) v))
    let μ := ∑ y, reading y * p y
    ∑ y, ((reading y - μ)/2)^2 * p y =
      v^2 * (longitudinal a / 4) + ((2*j:ℕ):ℝ) * (1-v^2)/4 := by
  have ha : ∑ x, (center (2*j) l x)^2 = 1 := band_normalized (by omega) (by omega)
  dsimp only
  rw [output_zero h v]
  simp only [sub_zero,div_pow,div_mul_eq_mul_div,← sum_div,measured_second v ha,Fintype.card_fin]
  ring


end QuantumLearning.PaperAuditQ.Spin
end

end Papers.quantum_learning_and_measurement
