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

public import Papers.quantum_learning_and_measurement.ResetBridgeBinaryRange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact optimum for a fixed tester output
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


omit [DecidableEq n] [Nonempty n] [DecidableEq k] in
lemma pullback (L : Matrix k n ℂ) (J : Mat n) (H : Mat k) :
    rp (Lᴴ * H * L) J = pair H (L * J * Lᴴ) := by
  rw [rp,pair,Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,
    trace_mul_comm (L*J*Lᴴ)]

omit [Nonempty n] in
omit [DecidableEq n] in
theorem output_bound (hf : F.PosSemidef) (hg : G.PosSemidef) (hl : Lᴴ * L = F + G)
    (J : Mat n) : |rp F J| + |rp G J| ≤ traceNorm (L * J * Lᴴ) := by
  classical
  obtain ⟨A,B,ha,hb,ht,rfl,rfl⟩ := split_bit hf hg hl
  rw [pullback,pullback]
  have hh : ∀ i : Bool, 0 ≤ if i then A else B := by
    intro i
    cases i
    · exact hb.nonneg
    · exact ha.nonneg
  have he : (∑ i : Bool, if i then A else B) = 1 := by simpa using ht
  simpa using povm_trace_bound (L * J * Lᴴ) _ hh he

omit [DecidableEq n] [Nonempty n] in
theorem output_attained (L : Matrix k n ℂ) (hj : J.IsHermitian) :
    ∃ F G : Mat n, F.PosSemidef ∧ G.PosSemidef ∧ F+G = Lᴴ * L ∧
      |rp F J| + |rp G J| = traceNorm (L * J * Lᴴ) := by
  have h : (L * J * Lᴴ).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,
      conjTranspose_mul,hj.eq,Matrix.mul_assoc]
  obtain ⟨H,hh,ht⟩ := helstrom h.isSelfAdjoint
  have hp := Matrix.nonneg_iff_posSemidef.mp hh.nonneg
  have hq := Matrix.nonneg_iff_posSemidef.mp hh.one_sub_nonneg
  refine ⟨_,_,hp.conjTranspose_mul_mul_same L,hq.conjTranspose_mul_mul_same L,?_,?_⟩
  · rw [← Matrix.add_mul,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one]
  · rwa [pullback,pullback]

/-- `compressedNorm` is given by `traceNorm (CFC.sqrt F * J * CFC.sqrt F)`. -/
def compressedNorm (J F : Mat n) := traceNorm (CFC.sqrt F * J * CFC.sqrt F)

omit [Nonempty n] in
omit [DecidableEq n] in
lemma root (F : Mat n) :
    let _ : DecidableEq n := Classical.decEq n
    (CFC.sqrt F)ᴴ = CFC.sqrt F := by
  classical
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq

omit [Nonempty n] in
theorem compressed_bound (hf : F.PosSemidef) (hg : G.PosSemidef) (J : Mat n) :
    |rp F J| + |rp G J| ≤ compressedNorm J (F+G) := by
  have h : (CFC.sqrt (F+G))ᴴ * CFC.sqrt (F+G) = F+G := by
    rw [root,CFC.sqrt_mul_sqrt_self _ (hf.add hg).nonneg]
  simpa only [compressedNorm,root] using output_bound hf hg h J

omit [Nonempty n] in
theorem compressed_attained (ht : T.PosSemidef) (hj : J.IsHermitian) :
    ∃ F G : Mat n, F.PosSemidef ∧ G.PosSemidef ∧ F+G = T ∧
      |rp F J| + |rp G J| = compressedNorm J T := by
  simpa only [compressedNorm,root,CFC.sqrt_mul_sqrt_self _ ht.nonneg] using output_attained
      (CFC.sqrt T) hj

omit [Nonempty n] in
theorem output_invariant (L : Matrix k n ℂ) (hj : J.IsHermitian) :
    traceNorm (L * J * Lᴴ) = compressedNorm J (Lᴴ * L) := by
  apply le_antisymm
  · obtain ⟨F,G,hf,hg,he,ht⟩ := output_attained L hj
    rw [← ht,← he]
    exact compressed_bound hf hg J
  · obtain ⟨F,G,hf,hg,he,ht⟩ := compressed_attained (posSemidef_conjTranspose_mul_self L) hj
    rw [← ht]
    exact output_bound hf hg he.symm J

end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
