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

public import Papers.quantum_learning_and_measurement.WordSpectralChoice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rotating one product of unitaries preserves every within-label density
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
open Real

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {o : Ω → Type} [DecidableEq ι] [Fintype Ω] [∀ w, Fintype (o w)]

variable {U V : Gates n} (P : ∀ i, Pair (U i) (V i))

/-- `reduced` is given by `Matrix.of fun i j => x ⟨w,i⟩ * conj (x ⟨w,j⟩)`. -/
def reduced (x : Output o) (w : Ω) : Mat (o w) :=
  Matrix.of fun i j => x ⟨w,i⟩ * conj (x ⟨w,j⟩)

/-- `rotation` is given by `∏ i : I, (P i).turn`. -/
def rotation (I : Finset ι) := ∏ i : I, (P i).turn

omit [DecidableEq ι] in
lemma rotation_unit (I : Finset ι) : ‖rotation P I‖ = 1 := by
  rw [rotation,norm_prod]
  simp only [Pair.norm_turn,Finset.prod_const_one]

omit [DecidableEq ι] in
lemma center_input (I : Finset ι) :
    input I (center P) = rotation P I • input I V := by
  funext j
  simp only [input,rotation,center,choiKet,Matrix.smul_apply,Pi.smul_apply,
    smul_eq_mul,Finset.prod_mul_distrib]

omit [Fintype Ω] [∀ w, Fintype (o w)] in
lemma center_response (A : Blocks n slots o) (w : Ω) (i : o w) :
    response A (center P) ⟨w,i⟩ = rotation P (slots w) * response A V ⟨w,i⟩ := by
  simp only [response,WithLp.ofLp_toLp,center_input,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]

omit [Fintype Ω] [∀ w, Fintype (o w)] in
theorem center_reduced (A : Blocks n slots o) (w : Ω) :
    reduced (response A (center P)) w = reduced (response A V) w := by
  ext i j
  simp only [reduced,Matrix.of_apply,center_response,map_mul]
  rw [mul_mul_mul_comm,Complex.mul_conj',rotation_unit]
  simp

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
