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

public import Papers.quantum_learning_and_measurement.DustFocusScalar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Opposite tidal forcings on any symmetric background
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)

variable {F : ℝ → Mat} (plus : Path T S (K + F)) (minus : Path T S (K - F))

theorem sum_identity (ht : 0 ≤ T) :
    (areaLog p T - areaLog plus T) + (areaLog p T - areaLog minus T) =
    (∫ s in (0:ℝ)..T, cost p plus s) + ∫ s in (0:ℝ)..T, cost p minus s := by
  have hp (s : ℝ) : tested p (fun u => (K+F) u - K u) s = tested p F s := by
    simp [tested]
  have hn (s : ℝ) : tested p (fun u => (K-F) u - K u) s = -tested p F s := by
    simp [tested]
  rw [log_difference p plus ht,log_difference p minus ht,funext hp,funext hn,
    intervalIntegral.integral_neg]
  ring

theorem sign_gap (ht : 0 < T) (hn : ∃ s ∈ Icc 0 T, F s ≠ 0) :
    (plus.J T).det * (minus.J T).det < (p.J T).det ^ 2 := by
  obtain ⟨s,hs,hf⟩ := hn
  have a := cost_positive p plus ht ⟨s,hs,by simpa using hf⟩
  have b := cost_positive p minus ht ⟨s,hs,by simpa using hf⟩
  have e := sum_identity p plus minus ht.le
  have h := right_mem_Icc.mpr ht.le
  have hp := p.regular _ h
  have hu := plus.regular _ h
  have hv := minus.regular _ h
  rw [sq,← Real.log_lt_log_iff (mul_pos hu hv) (mul_pos hp hp),
    Real.log_mul hu.ne' hv.ne',Real.log_mul hp.ne' hp.ne']
  unfold areaLog at e
  linarith only [e,a,b]

theorem each_sign (ht : 0 < T) (hn : ∃ s ∈ Icc 0 T, F s ≠ 0)
    (hi : Isotropic p) (hz : ∀ s ∈ Icc 0 T, trace (F s) = 0) :
    (plus.J T).det < (p.J T).det ∧ (minus.J T).det < (p.J T).det := by
  obtain ⟨s,hs,hf⟩ := hn
  constructor
  · exact smaller p plus ht hi ⟨s,hs,by simpa using hf⟩ (by
      intro u hu; simp [hz u hu])
  · exact smaller p minus ht hi ⟨s,hs,by simpa using hf⟩ (by
      intro u hu; simp [hz u hu])

end QuantumLearning.Receiver.Grain.Focus


end

end Papers.quantum_learning_and_measurement
