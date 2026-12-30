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

public import Papers.quantum_learning_and_measurement.WordSpectralProductBasis

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A fixed parallel probe realizes the least overlap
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

/-- Fields of `Probe` for A fixed parallel probe realizes the least overlap: `register`, `input`,
`trace`. -/
structure Probe (n : ι → Type) [∀ i, Fintype (n i)] where
  /-- `Probe.register` has type `Type`. -/
  register : Type
  [finite : Fintype register]
  /-- `Probe.input` has type `Matrix (∀ i, n i) register ℂ`. -/
  input : Matrix (∀ i, n i) register ℂ
  /-- `Probe.trace` has type `(input * inputᴴ).trace = 1`. -/
  trace : (input * inputᴴ).trace = 1

attribute [instance] Probe.finite

/-- `Probe.state` is given by `pureKet B.input (Stream.tensor U)`. -/
def Probe.state (B : Probe n) (U : Gates n) :=
  pureKet B.input (Stream.tensor U)

omit [∀ i, DecidableEq (n i)] in
lemma Probe.input_unit (B : Probe n) : ‖pureVec B.input‖ = 1 :=
  pureVec_unit rfl B.trace

lemma Probe.state_unit (B : Probe n) (hu : Valid U) : ‖B.state U‖ = 1 :=
  pureKet_unit rfl B.trace (parallel_valid hu)

theorem attain [∀ i, Nonempty (n i)] :
    ∃ B : Probe n, ‖⟪B.state U,B.state V⟫_ℂ‖ =
      cos (min (π/2) (∑ i, (P i).b)) := by
  obtain ⟨D,d,p,x,hp,ho,hx⟩ := distribution (I:=Finset.univ)
    (fun i => (P i).pos) (fun i => (P i).boundary)
  refine ⟨⟨D,preparation (axes P) p x,preparation_trace (axes_unit P) hp ho⟩,?_⟩
  dsimp only [Probe.state]
  rw [← tensor_phase P,sensor_inner hp]
  simp only [diagonal_entry,hx,Complex.norm_real,Real.norm_eq_abs]
  apply abs_of_nonneg
  apply Real.cos_nonneg_of_mem_Icc
  exact ⟨(by linarith [pi_pos] : -(π/2) ≤ (0:ℝ)).trans
    (le_min pi_div_two_pos.le (Finset.sum_nonneg fun i _ => (P i).pos)),min_le_left _ _⟩

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
