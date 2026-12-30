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

public import Papers.quantum_learning_and_measurement.ReceiverSkyReveal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fisher information in a partially observed binary source
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- `priorF` is given by `1/(t*(1-t))`. -/
def priorF (t : ℝ) := 1/(t*(1-t))

lemma erased_derivative (w t : ℝ) (i : Option Bool) :
    deriv (fun u => erased w u i) t = symbol w true i - symbol w false i := by
  have h := ((hasDerivAt_id' t).mul_const (symbol w true i)).add
    (((hasDerivAt_id' t).const_sub 1).mul_const (symbol w false i))
  have he : HasDerivAt (fun u => erased w u i)
      (1 * symbol w true i + (-1) * symbol w false i) t := h
  rw [he.deriv]
  ring

theorem erased_fisher {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (ht' : t < 1) :
    fisher (erased w) t = w * priorF t := by
  have hn := sub_pos.mpr ht'
  rw [fisher,Fintype.sum_option,Fintype.sum_bool]
  obtain ⟨ha,hb,hc⟩ := erased_atoms w t
  simp only [erased_derivative,ha,hb,hc,symbol,Bool.true_eq_false,Bool.false_eq_true,
    ite_true,ite_false,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add,
    sub_zero,zero_sub,neg_sq,priorF]
  field_simp
  ring

theorem relative_fisher {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (ht' : t < 1) :
    fisher (erased w) t / fisher (erased 1) t = w := by
  have hn := sub_pos.mpr ht'
  have he : 0 < priorF t := by unfold priorF; positivity
  rw [erased_fisher hw ht ht',erased_fisher one_pos ht ht',one_mul,mul_div_cancel_right₀ _ he.ne']

lemma mix_score {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) (ht' : t < 1) :
    (a-b)^2/(c+t*a+(1-t)*b) ≤ a/t+b/(1-t) := by
  have hn := sub_pos.mpr ht'
  have h0 : 0 ≤ c+t*a+(1-t)*b := by positivity
  rcases h0.eq_or_lt with he|he
  · rw [← he,div_zero]
    positivity
  apply (div_le_iff₀ he).mpr
  have h : (a/t+b/(1-t))*(c+t*a+(1-t)*b) =
      (a-b)^2 + a*b/(t*(1-t)) + (a/t+b/(1-t))*c := by
    field_simp
    ring
  rw [h]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
