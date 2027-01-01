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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseLink

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Matched branch responses and the local derivative of the explicit arm
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


/-- `design` is given by `block (strength m v) (kept m v) (runSin m v)`. -/
def design (m : ℕ) (v : ℝ) :=
  block (strength m v) (kept m v) (runSin m v)

theorem valid (hv : Valid v) (hm : 0 < m) :
    cross channelSpace (design m v) := by
  apply block_cross (range hv hm) (on_circle (valid_sq hv)) (run hv m)
  rw [phase_sine hv hm,← cos_gamma hv hm,Real.cos_sq_add_sin_sq]

lemma pure (h : v ^ 2 + t ^ 2 = 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    star (passed v t (left b)) ⬝ᵥ passed v t (left b) = 1 :=
  (preserved (unitary (unit h)) _ _).trans (normalized hb).1

theorem matched (hv : Valid v) (hm : 0 < m) :
    (output v (amplitude v) * design m v).trace = wave (gamma m v) ∧
    (output v (-amplitude v) * design m v).trace = wave (-gamma m v) := by
  have h := on_circle (valid_sq hv)
  have ht : v^2 + (-amplitude v)^2 = 1 := by rw [neg_sq,h]
  obtain ⟨hp,hn⟩ := identify hv hm
  unfold correction plus at hp
  unfold correction minus at hn
  rw [design,link h,link ht,hp,hn,dotProduct_smul,dotProduct_smul,
    pure h (range hv hm),pure ht (range hv hm),smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

open Reset.Labels

theorem arm (hv : Valid v) (hm : 0 < m) :
    Arm v (design m v) (kept m v) (slopeSize m v) := by
  obtain ⟨hp,hn⟩ := matched hv hm
  rw [wave_eq,phasor] at hp hn
  rw [Real.sin_neg,Real.cos_neg] at hn
  refine ⟨valid hv hm,?_,?_⟩
  · rw [← hidden_nominal hv]
    simp only [Source.X,hidden,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,
      Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,Complex.real_smul,hp,hn,
      cos_gamma hv hm]
    push_cast
    ring
  · rw [← hidden_derivative hv,velocity hv hm]
    simp only [Source.D,hidden,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,
      Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,Complex.real_smul,hp,hn]
    push_cast
    ring

end Encoder
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
