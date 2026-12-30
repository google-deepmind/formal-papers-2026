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

public import Papers.quantum_learning_and_measurement.ResetBridgeDecay

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Comparison by the ratio of information to energy
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Envelope
variable {m : Menu} {next : Fin m.L → Tree}


namespace Tree
variable {n : ℝ} {t : Tree}


lemma stopping_sq (t : Tree) (a : Bool) :
    (t.value a false prior)^2 ≤ min 1 t.info := by
  have h := t.sine_upper a false
  have hu := h.trans (Real.sin_le_one _)
  have hv := h.trans ((Real.sin_le (le_min Real.pi_div_two_pos.le
    (Real.sqrt_nonneg _))).trans (min_le_right _ _))
  have hn := t.nonnegative a false prior
  exact le_min (by simpa using pow_le_pow_left₀ hn hu 2)
    ((pow_le_pow_left₀ hn hv 2).trans_eq (Real.sq_sqrt t.info_nonneg))

theorem zero_values (t : Tree) (a b : Bool) (hw : t.energy = 0) :
    t.value a false prior = 0 ∧ t.value b true prior = 0 := by
  have h := t.stopping_sq a
  have h' := (t.declared_bounds b).2
  rw [t.zero_information hw,min_eq_right zero_le_one] at h
  rw [hw] at h'
  exact ⟨by nlinarith only [h],by nlinarith only [h']⟩

lemma rational_energy {W : ℝ} (h : 0 ≤ W) :
    W/(W+1) ≤ 1 - Real.exp (-W) := by
  have hp : 0 < W+1 := by positivity
  have he := Real.add_one_le_exp W
  rw [Real.exp_neg,← one_div]
  exact le_trans (show W/(W+1) ≤ 1 - 1/(W+1) by
    field_simp
    linarith) (sub_le_sub_left (one_div_le_one_div_of_le hp he) _)

theorem declared_positive (t : Tree) (b : Bool) (hw : 0 < t.energy) :
    0 < t.value b true prior := by
  have h := (rational_energy hw.le).trans (t.declared_bounds b).1
  have hp := (div_pos hw (add_pos hw zero_lt_one)).trans_le h
  exact lt_of_le_of_ne (t.nonnegative _ _ _) fun h' => by rw [← h'] at hp; norm_num at hp

theorem ratio_energy (t : Tree) (a b : Bool) :
    (t.value a false prior / t.value b true prior)^2 ≤ 1 + t.info/t.energy := by
  rcases t.energy_nonneg.eq_or_lt with hw|hw
  · simp [← hw,(t.zero_values a b hw.symm).1]
  rw [div_pow,div_le_iff₀ (by have h := t.declared_positive b hw; positivity)]
  have he := (rational_energy hw.le).trans (t.declared_bounds b).1
  have h := t.info_nonneg
  refine (t.stopping_sq a).trans (le_trans ?_ (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 1+t.info/t.energy)))
  rw [show (1+t.info/t.energy)*(t.energy/(t.energy+1)) =
    (t.energy+t.info)/(t.energy+1) by field_simp]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_add,mul_one]
  exact add_le_add (mul_le_of_le_one_left hw.le (min_le_left _ _)) (min_le_right _ _)

theorem ratio_finite (t : Tree) (a b : Bool) (hn : 2 ≤ n) (hb : t.budget ≤ n) :
    (t.value a false prior / t.value b true prior)^2 ≤ 1 + varyingFactor n := by
  refine (t.ratio_energy a b).trans (add_le_add le_rfl ?_)
  rcases t.energy_nonneg.eq_or_lt with hw|hw
  · rw [← hw,div_zero,varyingFactor]
    have h := Real.log_nonneg (count_log hn)
    have h' := Real.log_nonneg (show 1 ≤ n by linarith)
    positivity
  exact varying hn hb hw

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
