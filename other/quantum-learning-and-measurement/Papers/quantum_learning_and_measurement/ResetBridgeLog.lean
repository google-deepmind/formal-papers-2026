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

public import Papers.quantum_learning_and_measurement.ResetBridgeInventory
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two elementary logarithmic increment bounds
-/

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory

open StopTail


lemma log_step {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    2*((y-x)/(y+x)) ≤ Real.log y - Real.log x ∧
      Real.log y - Real.log x ≤ (y-x)/x := by
  have hy' := hx.trans_le hy
  constructor
  · rcases hy.eq_or_lt with h|h
    · simp [h]
    let f := fun z => Real.log z - 2*((z-x)/(z+x))
    let g := fun z => z⁻¹ - 2*((1*(z+x)-(z-x)*1)/(z+x)^2)
    have hd (z) (hz : 0 < z) : HasDerivAt f (g z) z :=
      (Real.hasDerivAt_log hz.ne').sub
        ((((hasDerivAt_id' z).sub_const x).div ((hasDerivAt_id' z).add_const x)
          (by positivity)).const_mul 2)
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z hz => (hd z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (hx.trans hz.1))
    have ht' := hx.trans ht.1
    have hnon : 0 ≤ g t := by
      unfold g
      field_simp
      nlinarith [sq_nonneg (t-x)]
    rw [he] at hnon
    have hle := (le_div_iff₀ (sub_pos.mpr h)).mp hnon
    simp only [f,zero_mul,sub_self,zero_div,mul_zero,sub_zero] at hle
    linarith
  · rw [← Real.log_div hy'.ne' hx.ne',sub_div,div_self hx.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy' hx)

lemma log_below {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ Real.log y - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [sub_div,div_self hy.ne']
  linarith

end QuantumLearning.ResetInventory

end

end Papers.quantum_learning_and_measurement
