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

public import Papers.quantum_learning_and_measurement.WordSpectralDistribution
public import Papers.quantum_learning_and_measurement.WordSpectralDiagonal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One relative spectrum with a common rotation chosen for both bounds
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}


lemma multiply (h : Uᴴ * U = 1) (k : Vᴴ * V = 1) : (U*V)ᴴ * (U*V) = 1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,h,Matrix.one_mul,k]

/-- Pair in one relative spectrum with a common rotation chosen for both bounds. -/
structure Pair (U V : Mat n) where
  /-- `Pair.basis` has type `Mat n`. -/
  basis : Mat n
  /-- `Pair.turn` has type `ℂ`. -/
  turn : ℂ
  /-- `Pair.e` has type `n → ℂ`. -/
  e : n → ℂ
  /-- `Pair.b` has type `ℝ`. -/
  b : ℝ
  /-- `Pair.unit` has type `basisᴴ * basis = 1`. -/
  unit : basisᴴ * basis = 1
  /-- `Pair.norm_turn` has type `‖turn‖ = 1`. -/
  norm_turn : ‖turn‖ = 1
  /-- `Pair.diag` has type `basisᴴ * (Uᴴ * (turn • V)) * basis = diagonal e`. -/
  diag : basisᴴ * (Uᴴ * (turn • V)) * basis = diagonal e
  /-- `Pair.pos` has type `0 ≤ b`. -/
  pos : 0 ≤ b
  /-- `Pair.le` has type `b ≤ π/2`. -/
  le : b ≤ π/2
  /-- `Pair.boundary` has type `boundedPair (convexHull ℝ (Set.range e)) b`. -/
  boundary : boundedPair (convexHull ℝ (Set.range e)) b
  /-- `Pair.line` has type `b < π/2 → ∃ a : n → ℝ, (∀ j, |a j| ≤ b) ∧ ∀ j, e j = phase (a j)`.
  -/
  line : b < π/2 → ∃ a : n → ℝ, (∀ j, |a j| ≤ b) ∧ ∀ j, e j = phase (a j)

theorem choosePair [Nonempty n] (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    Nonempty (Pair U V) := by
  have hl : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  obtain ⟨Q,e,hq,hd,he⟩ := diagonalize
    (multiply (show Uᴴᴴ * Uᴴ = 1 by rw [conjTranspose_conjTranspose,hl]) hv)
  by_cases h : (0:ℂ) ∈ convexHull ℝ (Set.range e)
  · refine ⟨⟨Q,1,e,π/2,hq,norm_one,?_,pi_div_two_pos.le,le_rfl,?_,?_⟩⟩
    · rwa [one_smul]
    · simpa only [boundedPair,lt_self_iff_false,ite_false] using h
    · exact fun hh => False.elim (lt_irrefl _ hh)
  obtain ⟨b,hb,⟨r⟩⟩ := short_arc he h
  refine ⟨⟨Q,r.turn,fun j => r.turn * e j,b,hq,r.unit,?_,hb.1,hb.2.le,?_,
    fun _ => ⟨r.angle,r.bound,r.point⟩⟩⟩
  · rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,hd]
    ext i j
    by_cases hij : i = j
    · simp [hij]
    simp [hij]
  rw [boundedPair,ite_eq_left hb.2]
  obtain ⟨l,hl'⟩ := r.low
  obtain ⟨j,hj⟩ := r.high
  exact ⟨subset_convexHull ℝ _ ⟨j,(r.point j).trans (congrArg phase hj)⟩,
    subset_convexHull ℝ _ ⟨l,(r.point l).trans (congrArg phase hl')⟩⟩

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
