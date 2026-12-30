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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseWaves

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two physical output Gram matrices before correction
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


/-- `overlap` is given by `star (plus v x) ⬝ᵥ minus v x`. -/
def overlap (v : ℝ) (x : Q → ℂ) := star (plus v x) ⬝ᵥ minus v x

theorem overlap_value {x y : ℝ} (hv : Valid v) :
    overlap v ![(x:ℂ),y] =
      wave (-Real.arccos v) * phasor ((x^2+y^2)*v) ((x^2-y^2)*amplitude v) := by
  rw [overlap,wave_neg hv]
  apply Complex.ext <;>
    simp [plus,minus,passed,gate,phasor,sq,mulVec,dotProduct,Fin.sum_univ_two]
  · linear_combination -(x^2) * on_circle (valid_sq hv)
  · ring

theorem grams (hv : Valid v) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    overlap v (left b) = wave (-Real.arccos v) * phasor v (b * amplitude v) ∧
    overlap v (right b) = wave (-Real.arccos v) * phasor v (-(b * amplitude v)) := by
  have h : ground b ^ 2 + excited b ^ 2 = 1 := by rw [ground_sq hb,excited_sq hb];ring
  have h' : ground b ^ 2 - excited b ^ 2 = b := by rw [ground_sq hb,excited_sq hb];ring
  rw [left,right,overlap_value hv,overlap_value hv,h,h',add_comm (excited b^2),h,
    ← neg_sub,h',neg_mul,one_mul]
  exact ⟨rfl,rfl⟩

lemma preserved {U : Mat Q} (hu : Uᴴ * U = 1) (x y : Q → ℂ) :
    star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hu,one_mulVec]

theorem relation (hv : Valid v) (hm : 0 < m) :
    overlap v (right (strength m v)) =
      wave (-2 * gamma m v) * overlap v (left (strength m v)) := by
  rw [overlap,overlap,← preserved (correction_unitary hv hm),
    (identify hv hm).1,(identify hv hm).2,star_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,Complex.star_def,wave_conj,← mul_assoc,wave_two,
    mul_neg,neg_mul]

end Encoder
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
