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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorPad

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {q : Coordinates (Half B × P) κ} {p : Source B P → Set W → ℝ}
  {u : W → I} {h M : ℝ} {t : W → κ → ℝ}
open QuantumLearning.CombFactor QuantumLearning.Reset.FinitePorts
variable {p' : List Port} {S : Mat (B × P) → Sq p' ℂ}
variable {H : Mat (Half B × P)} {x : κ → ℝ}
omit [Nonempty B] [Nonempty P]

/-- `traceFamily` is given by `_root_.Papers.quantum_learning_and_measurement.Phase.copies n (S
((split P (halves B)).base (coord q x)))`. -/
def traceFamily (n : ℕ) (S : Mat (B × P) → Sq p' ℂ) (q : Coordinates (Half B × P) κ)
    (x : κ → ℝ) : Mat (Fin n → history p') :=
  _root_.Papers.quantum_learning_and_measurement.Phase.copies n (S ((split P (halves B)).base
      (coord q x)))

/-- `traceLikelihood` is given by `_root_.Papers.quantum_learning_and_measurement.Phase.rp E
(traceFamily n S q x)`. -/
def traceLikelihood (S : Mat (B × P) → Sq p' ℂ) (q : Coordinates (Half B × P) κ)
    (E : Mat (Fin n → history p')) (x : κ → ℝ) :=
  _root_.Papers.quantum_learning_and_measurement.Phase.rp E (traceFamily n S q x)

theorem trace_bound (g : Packing n S) (hu : S 1 = 1) (ha : Admissible (coord q x))
    {E : Mat (Fin n → history p')} (hp : E.PosSemidef) :
    ((1:ℝ)/2)^n * E.trace.re ≤ traceLikelihood S q E x := by
  have hb := _root_.Papers.quantum_learning_and_measurement.Phase.rp_nonneg hp (Matrix.le_iff.mp
      (prior_copies ha g hu))
  have he : _root_.Papers.quantum_learning_and_measurement.Phase.rp E (traceFamily n S q x -
      ((1:ℝ)/2)^n • 1) =
      traceLikelihood S q E x - _root_.Papers.quantum_learning_and_measurement.Phase.rp E
          (((1:ℝ)/2)^n • 1) := by
    rw [traceLikelihood,_root_.Papers.quantum_learning_and_measurement.Phase.rp,
        _root_.Papers.quantum_learning_and_measurement.Phase.rp,
        _root_.Papers.quantum_learning_and_measurement.Phase.rp,
      Matrix.mul_sub,trace_sub,Complex.sub_re]
  rw [_root_.Papers.quantum_learning_and_measurement.Phase.rp_smul,
      _root_.Papers.quantum_learning_and_measurement.Phase.rp_one] at he
  exact sub_nonneg.mp (he ▸ hb : 0 ≤ traceLikelihood S q E x - ((1:ℝ)/2)^n * E.trace.re)

theorem trace_pos (g : Packing n S) (hu : S 1 = 1) (ha : Admissible (coord q x))
    {E : Mat (Fin n → history p')} (hp : E.PosSemidef) (he : E ≠ 0) :
    0 < traceLikelihood S q E x := by
  have ht : 0 < E.trace.re := lt_of_le_of_ne (Complex.nonneg_iff.mp hp.trace_nonneg).1
    fun h => he (_root_.Papers.quantum_learning_and_measurement.Phase.trace_re_zero hp h.symm)
  exact lt_of_lt_of_le (by positivity) (trace_bound g hu ha hp)

theorem trace_reference (J : JointMeasure p' n W) (g : Packing n S) (hu : S 1 = 1)
    (q : Coordinates (Half B × P) κ) :
    ∀ᵐ y ∂J.traced.reference, ∀ x, Admissible (coord q x) →
      ((1:ℝ)/2)^n ≤ traceLikelihood S q (J.traced.density y) x := by
  filter_upwards [J.traced.trace_ae] with y hy
  intro x ha
  have ht := trace_bound g hu ha (J.traced.psd y)
  rw [hy] at ht
  change _ * (J.op Set.univ).trace.re ≤ _ at ht
  rwa [J.total.trace,Complex.one_re,mul_one] at ht

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
