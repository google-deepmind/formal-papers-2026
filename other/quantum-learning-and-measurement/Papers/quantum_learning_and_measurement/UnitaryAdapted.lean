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

public import Papers.quantum_learning_and_measurement.UnitaryGate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The compressed unitary and all of its target coordinates
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open scoped Kronecker
open QuantumLearning.CombFactor

variable {n q : Type} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
  {m p r h : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
  {ρ : Mat n} {G : Matrix (Fin r) (Fin p) ℝ} {L : Matrix (Fin r) (Option (Fin p)) ℂ}
  {W : Matrix (n × q) (Option (Fin r)) ℂ}

/-- Abbreviation for `Option (Fin r)`. -/
abbrev Direction (r : ℕ) := Option (Fin r)
/-- Abbreviation for `(Fin p → ℝ) → Mat (Direction r)`. -/
abbrev MatrixPath (r p : ℕ) := (Fin p → ℝ) → Mat (Direction r)

/-- An actual contracted unitary, described by the real parts of the
first derivatives in the occupied column. -/
structure Adapted (K : MatrixPath r p) (D : Matrix (Fin r) (Fin p) ℝ) : Prop where
  /-- `Adapted.nominal` has type `K 0 = 1`. -/
  nominal : K 0 = 1
  /-- `Adapted.contraction` has type `∀ θ, (1 - (K θ)ᴴ * K θ).PosSemidef`. -/
  contraction : ∀ θ, (1 - (K θ)ᴴ * K θ).PosSemidef
  /-- `Adapted.slopes` in the compressed unitary and all of its target coordinates. -/
  slopes : ∀ i, ∃ E : Mat (Direction r),
    (∀ a b, HasDerivAt (fun t : ℝ => K (Pi.single i t) a b) (E a b) 0) ∧
    (E none none).re = 0 ∧ ∀ a, (E (some a) none).re = D a i

/-- `controlledGate` is given by `fun θ => gate W (F 0) (F θ)`. -/
def controlledGate (W : Matrix (n × q) (Direction r) ℂ)
    (F : (Fin p → ℝ) → Mat n) : MatrixPath r p :=
  fun θ => gate W (F 0) (F θ)

/-- Every feasible covariance induces an orthogonal coordinate sensor with
r active directions, even if the estimator has more than r outputs. -/
theorem Feasible.adapted {V : Matrix (Fin h) (Fin h) ℝ}
    {G : Matrix (Fin h) (Fin p) ℝ} {L : Matrix (Fin h) (Option (Fin p)) ℂ}
    (hf : Feasible m A G V ρ L) (hu : Sensor f A) (hr : G.rank = r) :
    ∃ (B : Matrix (Fin h) (Fin r) ℝ)
      (W : Matrix (n × PureAux n r p) (Direction r) ℂ)
      (D : Matrix (Fin r) (Fin p) ℝ),
      Wᴴ * W = 1 ∧ Adapted (controlledGate W f) D ∧
      B * (((2:ℝ)*m) • D) = G ∧ (V - B * Bᵀ).PosSemidef := by
  obtain ⟨J,B,Z,hz,hj,hv⟩ := hf.whiten hr
  obtain ⟨C,W,_,hw,h0,hs⟩ := hz.pure_coords hu.nominal_unitary
  let D := Matrix.of fun a i => (Z a (some i)).re
  refine ⟨B,W,D,hw,⟨gate_unit hw (hu.unitary 0),
    fun θ => gate_short hw (hu.unitary 0) (hu.unitary θ),?_⟩,?_,hv⟩
  · intro i
    refine ⟨gate W (f 0) (A (some i)),fun a b => gate_diff hu W a b i,gate_phase hu hw i,?_⟩
    intro a
    have he := gate_column hu.nominal_unitary h0 (A (some i))
    rw [hu.nominal]
    exact congrArg Complex.re ((congrFun he (some a)).trans (hs a (some i)))
  · have hj' : ((2:ℝ)*m) • D = J := by
      ext a i
      exact hz.gain a i
    rwa [hj']

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
