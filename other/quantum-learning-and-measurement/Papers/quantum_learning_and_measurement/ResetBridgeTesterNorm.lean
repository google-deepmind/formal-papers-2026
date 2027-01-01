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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputNorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace-norm representations for affine process testers
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]

open QuantumLearning.Block.Lower
variable {k : Type*} [Fintype k] [DecidableEq k] {L : Matrix k n ℂ}


theorem tester_bound (hv : traceless V) (hj : J.IsHermitian) (ht : tester V T) :
    compressedNorm J T ≤ support V J := by
  obtain ⟨F,G,hf,hg,rfl,he⟩ := compressed_attained ht.1 hj
  exact he.symm.trans_le (binary_bound hv J hf hg ht)

theorem tester_maximum (hv : traceless V) (hj : J.IsHermitian) :
    IsGreatest (compressedNorm J '' {T | tester V T}) (support V J) := by
  constructor
  · obtain ⟨F,G,hf,hg,ht,he⟩ := binary_maximum hv hj
    exact ⟨_,ht,le_antisymm (tester_bound hv hj ht)
      (he.symm.trans_le (compressed_bound hf hg J))⟩
  · rintro _ ⟨T,ht,rfl⟩
    exact tester_bound hv hj ht

theorem classical_maximum (hv : traceless V) (hj : J.IsHermitian) :
    IsGreatest {z : ℝ | ∃ (Ω : Type v) (_ : Fintype Ω) (H : Ω → Mat n),
      (∀ y, (H y).PosSemidef) ∧ tester V (∑ y, H y) ∧
      ∑ y, |rp (H y) J| = z} (support V J) := by
  constructor
  · obtain ⟨F,G,hf,hg,ht,he⟩ := binary_maximum hv hj
    refine ⟨ULift.{v} Bool, inferInstance,fun i => if i.down then F else G,?_,?_,?_⟩
    · intro i
      cases i with | up i => cases i <;> assumption
    · rw [← Equiv.ulift.symm.sum_comp]
      simpa using ht
    · rw [← Equiv.ulift.symm.sum_comp]
      simpa using he
  · rintro _ ⟨_,_,_,hh,ht,rfl⟩
    exact signed hv J hh ht

theorem output_bound_total (hv : traceless V) (hj : J.IsHermitian) (ht : tester V (Lᴴ * L)) :
    traceNorm (L * J * Lᴴ) ≤ support V J :=
  (output_invariant L hj).trans_le (tester_bound hv hj ht)

theorem output_maximum (hv : traceless V) (hj : J.IsHermitian) :
    IsGreatest {z : ℝ | ∃ L : Mat n, tester V (Lᴴ*L) ∧ traceNorm (L*J*Lᴴ) = z} (support V J) := by
  constructor
  · obtain ⟨T,ht,he⟩ := (tester_maximum hv hj).1
    have hp : (CFC.sqrt T)ᴴ * CFC.sqrt T = T := by
      rw [root,CFC.sqrt_mul_sqrt_self _ (show tester V T from ht).1.nonneg]
    exact ⟨CFC.sqrt T,by rw [hp];exact ht,by rw [output_invariant _ hj,hp,he]⟩
  · rintro _ ⟨_,ht,rfl⟩
    exact output_bound_total hv hj ht

theorem contrast_maximum (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    IsGreatest ((fun T => compressedNorm (Y-X) T / 2) '' {T | tester V T}) (tAll V 1 X Y) := by
  have h := tester_maximum hv (hy.1.isHermitian.sub hx.1.isHermitian)
  rw [(single_identity hv hx hy).1]
  constructor
  · obtain ⟨T,ht,he⟩ := h.1
    exact ⟨T,ht,congrArg (fun z : ℝ => z/2) he⟩
  · rintro _ ⟨T,ht,rfl⟩
    exact div_le_div_of_nonneg_right (h.2 ⟨_,ht,rfl⟩) (by norm_num)

end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
