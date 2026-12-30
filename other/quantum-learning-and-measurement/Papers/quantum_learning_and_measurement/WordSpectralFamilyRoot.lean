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

public import Papers.quantum_learning_and_measurement.WordSpectralFamilyOutput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reading a positive family of effects as the diagonal of a quantum output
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


variable {d q : Type} [Fintype d] [DecidableEq d] [Fintype q]

/-- `squareRoot` is given by `fun k => Matrix.of fun j i => CFC.sqrt (H j) k i`. -/
def squareRoot (H : q → Mat d) : d → Matrix q d ℂ :=
  fun k => Matrix.of fun j i => CFC.sqrt (H j) k i

omit [Fintype q] in
theorem effect_entry {H : q → Mat d} (hp : ∀ j, (H j).PosSemidef) (X : Mat d) (j : q) :
    operators (squareRoot H) X j j = (H j * X).trace := by
  let R := CFC.sqrt (H j)
  have hr : Rᴴ * R = H j := by
    rw [show Rᴴ = R from (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H j))).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hp j).nonneg
  have he : operators (squareRoot H) X j j = (R * X * Rᴴ).trace := by
    simp only [R,operators,Matrix.sum_apply,trace,diag_apply,squareRoot,Matrix.of_apply,
      Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [he,trace_mul_comm,← Matrix.mul_assoc,hr]

/-- Abbreviation for `∀ w, o w → Mat (Row n (slots w))`. -/
abbrev Effects (n : ι → Type) (slots : Ω → Finset ι) (o : Ω → Type) :=
  ∀ w, o w → Mat (Row n (slots w))

/-- Fields of `Allowed` for reading a positive family of effects as the diagonal of a quantum
output: `positive`, `normalized`. -/
structure Allowed (H : Effects n slots o) : Prop where
  /-- `Allowed.positive` has type `∀ w j, (H w j).PosSemidef`. -/
  positive : ∀ w j, (H w j).PosSemidef
  /-- `Allowed.normalized` in reading a positive family of effects as the diagonal of a quantum
  output. -/
  normalized : ∀ C : Channels n, (∀ i,Channel (C i)) →
    ∑ w, ∑ j, (H w j * inputMatrix (slots w) C).trace = 1

variable {H : Effects n slots o}

theorem Allowed.read (h : Allowed H) :
    Physical (n:=n) (slots:=slots) (o:=o) (d:=fun w => Row n (slots w))
      (fun w => squareRoot (H w)) := by
  intro C hc
  simp only [Matrix.trace,diag_apply,effect_entry (h.positive _)]
  exact h.normalized C hc

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
