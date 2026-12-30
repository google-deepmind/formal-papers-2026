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

public import Papers.quantum_learning_and_measurement.ResetBridgeTransform
public import Papers.quantum_learning_and_measurement.UnitaryWhiten

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reducing a singular joint report to exactly its response rank
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open QuantumLearning.StopBridge

noncomputable section
namespace QuantumLearning.Reset.Precision

variable {p h r : ℕ} {Ω : Type} [Fintype Ω]
variable {P : Ω → (Fin p → ℝ) → ℝ} {Y : Fin h → Ω → ℝ}
variable {μ : Fin h → ℝ}
variable {G : Matrix (Fin h) (Fin p) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
variable {b : ℝ} {B : Procedures (Fin p → ℝ)}


theorem Centered.within (hj : Centered P Y G V) (hp : Law P) :
    ∃ H : Matrix (Fin h) (Fin p) ℝ, V * H = G := by
  obtain ⟨D,hd⟩ := Phase.UnitaryMemory.matrix_section V
  have hm : Gᵀ * D * V = Gᵀ := by
    apply Matrix.mulVec_injective
    funext x
    have hz : V *ᵥ ((D * V) *ᵥ x - x) = 0 := by
      rw [mulVec_sub,mulVec_mulVec,← Matrix.mul_assoc,hd,sub_self]
    have he := hj.kernel hp hz
    rwa [mulVec_sub,mulVec_mulVec,← Matrix.mul_assoc,sub_eq_zero] at he
  have hs : Vᵀ = V := by simpa using (hj.positive hp).isHermitian.eq
  refine ⟨Dᵀ * G,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,hs] using
    congrArg Matrix.transpose hm

theorem Centered.whiten (hj : Centered P Y G V) (hp : Law P) (hr : G.rank = r) :
    ∃ (Z : Fin r → Ω → ℝ) (D : Matrix (Fin r) (Fin p) ℝ) (R : Matrix (Fin h) (Fin r) ℝ),
      Centered P Z D 1 ∧ R * D = G ∧ R * Rᵀ ≤ V := by
  obtain ⟨H,hh⟩ := hj.within hp
  have hv := (hj.positive hp).nonneg
  have ht : (CFC.sqrt V)ᵀ = CFC.sqrt V := by
    simpa using (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq
  have he : (CFC.sqrt V)ᵀ * CFC.sqrt V = V := by rw [ht,CFC.sqrt_mul_sqrt_self _ hv]
  obtain ⟨T,R,hi,hg,ho⟩ := Phase.UnitaryMemory.reduction he hh hr
  have hz := hj.transform T
  rw [hi] at hz
  exact ⟨_,_,R,hz,hg,Matrix.le_iff.mpr ho⟩

theorem Joint.whiten (hj : Joint P Y μ G V) (hp : Law P) (hr : G.rank = r) :
    ∃ (Z : Fin r → Ω → ℝ) (D : Matrix (Fin r) (Fin p) ℝ) (R : Matrix (Fin h) (Fin r) ℝ),
      Centered P Z D 1 ∧ R * D = G ∧ R * Rᵀ ≤ V :=
  (hj.centered hp).whiten hp hr

end QuantumLearning.Reset.Precision

end

end Papers.quantum_learning_and_measurement
