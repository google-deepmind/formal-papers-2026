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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionInteraction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The fixed change from labelled configurations to a real qubit rotation
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

open scoped InnerProductSpace

/-- `half` is given by `(Real.sqrt 2/2:ℝ)`. -/
def half : ℂ := (Real.sqrt 2/2:ℝ)

lemma real_half : conj half = half := Complex.conj_ofReal _

lemma twice_half : 2*half^2 = 1 := by
  have h : 2 * (Real.sqrt 2/2)^2 = 1 := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  unfold half
  exact_mod_cast h

/-- `encode` is given by `two half (Complex.I*half) half (-Complex.I*half)`. -/
def encode := two half (Complex.I*half) half (-Complex.I*half)
/-- `decode` is given by `two half half (-Complex.I*half) (Complex.I*half)`. -/
def decode := two half half (-Complex.I*half) (Complex.I*half)

theorem decode_encode (v : Qubit) : decode (encode v) = v := by
  apply qubit_ext <;> simp only [decode,encode,two_apply,ket_zero,ket_one]
  · linear_combination v 0 * twice_half
  linear_combination v 1 * twice_half - (2*half^2*v 1) * Complex.I_sq

theorem encode_decode (v : Qubit) : encode (decode v) = v := by
  apply qubit_ext <;> simp only [decode,encode,two_apply,ket_zero,ket_one]
  · linear_combination v 0 * twice_half + (half^2*(v 1 - v 0)) * Complex.I_sq
  linear_combination v 1 * twice_half + (half^2*(v 0 - v 1)) * Complex.I_sq

lemma change_inner (v w : Qubit) : ⟪encode v,w⟫_ℂ = ⟪v,decode w⟫_ℂ := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,
    encode,decode,two_apply,ket_zero,ket_one,map_add,map_mul,map_neg,
    real_half,Complex.conj_I]
  ring

/-- `splitter` in the fixed change from labelled configurations to a real qubit rotation. -/
def splitter : Qubit ≃ₗᵢ[ℂ] Qubit where
  toLinearEquiv := { encode with
    invFun := decode
    left_inv := decode_encode
    right_inv := encode_decode }
  norm_map' v := by
    change ‖encode v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ),change_inner,decode_encode]

theorem balanced : splitter (rotated 0) = ket half half := by
  change encode (rotated 0) = _
  simp [encode,two_apply,rotated,ket_zero,ket_one]

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
