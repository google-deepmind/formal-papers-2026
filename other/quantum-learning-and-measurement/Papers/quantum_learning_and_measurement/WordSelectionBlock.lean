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

public import Papers.quantum_learning_and_measurement.WordSelectionFisherNetwork

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A linear matrix representation of a uniform amplitude bound
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordContour WordArms
variable {n : Type} [Fintype n] [DecidableEq n]
    {S : Submodule ℝ (Mat n)} {V W X D Z : Mat n}
    {r b K : ℝ}

/-- `MatrixBound` is given by `∃ P : Mat n, P - b • 1 ∈ S ∧ (fromBlocks P Z Zᴴ 1).PosSemidef`. -/
def MatrixBound (S : Submodule ℝ (Mat n)) (b : ℝ) (Z : Mat n) :=
  ∃ P : Mat n, P - b • 1 ∈ S ∧ (fromBlocks P Z Zᴴ 1).PosSemidef

theorem block_iff (hv : traceless S) (hb : 0 ≤ b) :
    MatrixBound S b Z ↔ ∀ F, tester S F → ampSq F Z ≤ b := by
  let _ : Invertible (1 : Mat n) := ⟨1,Matrix.one_mul _,Matrix.one_mul _⟩
  have schur (P : Mat n) :
      (fromBlocks P Z Zᴴ 1).PosSemidef ↔ (P-Z*Zᴴ).PosSemidef := by
    simpa only [inv_one,Matrix.mul_one] using Matrix.PosDef.fromBlocks₂₂ P Z
      (Matrix.PosDef.one (n:=n) (R:=ℂ))
  constructor
  · rintro ⟨P,hP,hz⟩ F hf
    have h := (schur P).mp hz
    have hp : P.PosSemidef := by simpa using h.add (posSemidef_self_mul_conjTranspose Z)
    have he := (tester_affine.mp hf).2.2 _ hP (hp.isHermitian.sub
      (PosSemidef.one.smul hb).isHermitian)
    rw [rp_comm, rp_sub, rp_smul, rp_one, hf.trace, Complex.one_re, mul_one] at he
    have hn := rp_nonneg hf.1 h
    rw [rp_sub] at hn
    unfold ampSq
    linarith
  · intro h
    obtain ⟨Y,hY,hy⟩ := dominate hv (posSemidef_self_mul_conjTranspose Z) hb h
    exact ⟨b • Y, by rw [← smul_sub]; exact S.smul_mem b hY.2,(schur _).mpr hy⟩

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
