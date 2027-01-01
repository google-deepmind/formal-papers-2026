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

public import Papers.quantum_learning_and_measurement.ReceiverJacobiBest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The gain and cost of keeping the nominal controls
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi



theorem retention_numbers :
    0 < fiveBound ∧
    9999991075/10^10 * (cap:ℝ) < infoLo ∧
    infoHi < 9999991097/10^10 * fiveBound := by
  norm_num [infoLo,infoHi,gainLo,gainHi,top,low,lowScale,highScale,
    fiveBound,fiveDot,fiveCost,cap]

theorem single_numbers :
    0 < oneBound ∧
    648280118/10^8 * (capEnd:ℝ) < infoLo ∧
    infoHi < 648280121/10^8 * oneBound := by
  norm_num [infoLo,infoHi,gainLo,gainHi,top,low,lowScale,highScale,
    oneBound,oneDot,oneCost,capEnd]

theorem retention {w : Fit} (hw : optimal w) :
    9999991075/10^10 < info w / unrestricted ∧ info w / unrestricted < 9999991097/10^10 := by
  obtain ⟨a,b⟩ := free_bracket
  obtain ⟨p,c,d⟩ := retention_numbers
  obtain ⟨e,f⟩ := info_bounds hw
  rw [lt_div_iff₀ (p.trans_le a),div_lt_iff₀ (p.trans_le a)]
  constructor
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by norm_num)) (c.trans_le e)
  · exact lt_of_lt_of_le (f.trans_lt d) (mul_le_mul_of_nonneg_left a (by norm_num))

theorem improvement {w : Fit} (hw : optimal w) :
    648280118/10^8 < info w / oneRead ∧ info w / oneRead < 648280121/10^8 := by
  obtain ⟨a,b⟩ := last_bracket
  obtain ⟨p,c,d⟩ := single_numbers
  obtain ⟨e,f⟩ := info_bounds hw
  rw [lt_div_iff₀ (p.trans_le a),div_lt_iff₀ (p.trans_le a)]
  constructor
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by norm_num)) (c.trans_le e)
  · exact lt_of_lt_of_le (f.trans_lt d) (mul_le_mul_of_nonneg_left a (by norm_num))

theorem change_of_source :
    ∃ w f s, optimal w ∧ Survey (prescribed w) common source f s ∧
      Report actual f s ∧ Selective f 1 ∧ (∀ d, f d 0 = 0) ∧ 0 < s ∧
      8903/10^4 < 10^6*(1-(1/s)/unrestricted) ∧
      10^6*(1-(1/s)/unrestricted) < 8925/10^4 ∧
      648280118/10^8 < (1/s) / oneRead ∧ (1/s) / oneRead < 648280121/10^8 := by
  obtain ⟨w,hw⟩ := choose_fit
  obtain ⟨f,s,h,hs,hz,hp,hi⟩ := calibrated_report hw
  refine ⟨w,f,s,hw,h,report h,hs,hz,hp,?_⟩
  rw [hi]
  obtain ⟨a,b⟩ := retention hw
  refine ⟨?_,?_,improvement hw⟩ <;> linarith only [a,b]

end QuantumLearning.Receiver.Robust.Jacobi


end

end Papers.quantum_learning_and_measurement
