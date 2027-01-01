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

public import Papers.quantum_learning_and_measurement.WordSpectralAngle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single call on a common pure input with an arbitrary reference
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory Real
variable {d n : Type} [Fintype n] [Fintype d]
  {Q T U V : Mat n} {p : d → ℝ} {x : d → n}

variable [DecidableEq n] (P : Pair U V) (B : Matrix n d ℂ)

omit [DecidableEq n] in
lemma pure_band {f : ℝ → Mat n} {b : ℝ}
    (h : ∀ i j, Band b (fun t => f t i j)) : Band b (fun t => pureKet B (f t)) := by
  apply ket_band
  rintro ⟨i,k⟩
  unfold pureKet pureVec
  apply sum_band
  intro j
  simp only [mul_comm _ (B j k)]
  exact (h i j).const_mul _

theorem Pair.common (hu : Uᴴ * U = 1) (hb : (B * Bᴴ).trace = 1) :
    cos P.b ≤ ‖⟪pureKet B U,pureKet B V⟫_ℂ‖ := by
  rcases P.le.eq_or_lt with he|he
  · rw [he,cos_pi_div_two]
    exact norm_nonneg _
  obtain ⟨f,hs,hf,hv,hg⟩ := P.traverse hu
  have h := (pure_band B hg).endpoint_bound P.le
    (fun t => by rw [pureKet_unit rfl hb (hv t),one_pow])
  rw [hs,hf he] at h
  exact h.trans ((Complex.re_le_norm _).trans_eq (by rw [pureKet_inner,pureKet_inner,
    Matrix.mul_smul,trace_smul,smul_eq_mul,norm_mul,P.norm_turn,one_mul]))

omit [DecidableEq n] in
theorem input_trace (h : ‖pureVec B‖ = 1) : (B * Bᴴ).trace = 1 := by
  rw [trace_mul_comm,← pureVec_inner]
  exact of_norm h

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
