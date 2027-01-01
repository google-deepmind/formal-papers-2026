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

public import Papers.quantum_learning_and_measurement.WordSpectralPreparation
public import Papers.quantum_learning_and_measurement.StreamTestOptimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One parallel use of each selected device
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {U V : Gates n} (P : ∀ i, Pair (U i) (V i))

theorem parallel_valid (hu : Valid U) :
    (Stream.tensor U)ᴴ * Stream.tensor U = 1 := by
  rw [Stream.tensor_adj,Stream.tensor_mul]
  simp only [hu _,Stream.tensor_one]

/-- `axes` is given by `Stream.tensor (fun i => (P i).basis)`. -/
def axes := Stream.tensor (fun i => (P i).basis)

lemma axes_unit : (axes P)ᴴ * axes P = 1 :=
  parallel_valid (U:=fun i => (P i).basis) (fun i => (P i).unit)

theorem diagonal_entry (x : ∀ i, n i) :
    ((axes P)ᴴ * ((Stream.tensor U)ᴴ * Stream.tensor (center P)) * axes P) x x =
      ∏ i, (P i).e (x i) := by
  simp only [axes,Stream.tensor_adj,Stream.tensor_mul,Stream.tensor_apply,center,
    Pair.diag,diagonal_apply_eq]

omit [DecidableEq ι] in
theorem center_tensor :
    Stream.tensor (center P) = (∏ i, (P i).turn) • Stream.tensor V := by
  ext i j
  simp only [Stream.tensor_apply,center,Matrix.smul_apply,smul_eq_mul,
    Finset.prod_mul_distrib]

theorem tensor_phase {d : Type} [Fintype d] (B : Matrix (∀ i, n i) d ℂ) :
    ‖⟪pureKet B (Stream.tensor U),pureKet B (Stream.tensor (center P))⟫_ℂ‖ =
      ‖⟪pureKet B (Stream.tensor U),pureKet B (Stream.tensor V)⟫_ℂ‖ := by
  rw [pureKet_inner,pureKet_inner,center_tensor,Matrix.mul_smul,trace_smul,smul_eq_mul,
    norm_mul,norm_prod]
  simp only [Pair.norm_turn,Finset.prod_const_one,one_mul]

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
