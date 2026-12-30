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

public import Papers.quantum_learning_and_measurement.PhaseFisherPath
public import Papers.quantum_learning_and_measurement.ResetBridgeLabels

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Event slopes and Fisher information in passages 14 and 17 -/

open Phase Phase.Metrology
noncomputable section
namespace QuantumLearning.PaperAuditQ

/-- Both events have the same absolute derivative. Information also depends
on the nominal probability. -/
theorem binary_slope {p : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt p d t)
    (hp : 0 < p t) (hq : p t < 1) :
    |deriv p t| = |d| ∧ |deriv (fun x => 1 - p x) t| = |d| ∧
      bitInformation p t = d^2 / (p t * (1 - p t)) := by
  have he : deriv (fun x => 1 - p x) t = -d := (h.const_sub 1).deriv
  refine ⟨by rw [h.deriv],by rw [he,abs_neg],?_⟩
  have hq' := sub_pos.mpr hq
  rw [bitInformation,ite_eq_left hp,ite_eq_left hq',he,h.deriv]
  field_simp
  ring

/-- The same unit slope is compatible with arbitrarily large information
in a binary law defined on a neighborhood of the operating point. -/
theorem rare_event (B : ℝ) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (fun x : ℝ => x) 1 t ∧
      bitInformation (fun x => x) t = 1 / (t * (1-t)) ∧
      B < bitInformation (fun x => x) t := by
  let t := 1 / (|B| + 2)
  have hd : 1 < |B| + 2 := by linarith [abs_nonneg B]
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).mpr hd
  have hi := (binary_slope (hasDerivAt_id' t) ht ht').2.2
  rw [one_pow] at hi
  refine ⟨t,⟨ht,ht'⟩,hasDerivAt_id' t,hi,?_⟩
  rw [hi]
  have hh : B < 1/t := by
    simp only [t,one_div,inv_inv]
    linarith [le_abs_self B]
  exact hh.trans_le (one_div_le_one_div_of_le
    (mul_pos ht (sub_pos.mpr ht')) (by nlinarith only [sq_nonneg t]))

/-- Strict improvement over reading the label, at any positive budget. -/
theorem strict_label {n Λ : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype Λ]
    {V : Submodule ℝ (Mat n)} (s : Reset.Labels.Source Λ V)
    (hv : traceless V) {m : ℕ} (hm : 0 < m) (hj : 0 < s.J) (hk : s.J < s.K) :
    jAll V m s.X s.D < m * s.K := by
  have hK := hj.trans hk
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < 1 + ((m:ℝ)-1) * s.J / s.K :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hm') hj.le) hK.le)
  apply lt_of_le_of_lt (s.finite hv hK m)
  rw [div_lt_iff₀ hpos, mul_add, mul_one, mul_assoc (m:ℝ) s.K,
    mul_div_cancel₀ _ hK.ne']
  nlinarith only [mul_lt_mul_of_pos_left hk (show 0 < (m:ℝ) by positivity)]


end QuantumLearning.PaperAuditQ
end

end Papers.quantum_learning_and_measurement
