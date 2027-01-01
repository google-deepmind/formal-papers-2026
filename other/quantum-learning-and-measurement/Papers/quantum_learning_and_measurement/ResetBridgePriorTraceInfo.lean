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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorTraceLine
public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteJointIntegral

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

/-- `traceInformation` is given by `traceLikelihood S q E x * ∑ i, (part (fun z => Real.log
(traceLikelihood S q E z)) x i)^2`. -/
def traceInformation (S : Mat (B × P) → Sq p' ℂ) (q : Coordinates (Half B × P) κ)
    (E : Mat (Fin n → history p')) (x : κ → ℝ) :=
  traceLikelihood S q E x * ∑ i, (part (fun z => Real.log (traceLikelihood S q E z)) x i)^2

theorem traceInformation_bound (J : JointMeasure p' n W)
    (g : Packing n S) (hu : S 1 = 1)
    (hs : ∀ X, Block.Last.Device X → FinitePorts.Physical p' (S X))
    (ha : Admissible (coord q x)) :
    Integrable (fun y => traceInformation S q (J.traced.density y) x) J.traced.reference ∧
      (∫ y, traceInformation S q (J.traced.density y) x ∂J.traced.reference) ≤
        4 * n * Fintype.card (B × P) := by
  have he : (fun y => traceInformation S q (J.traced.density y) x) =ᵐ[J.traced.reference]
      J.fisherDensity S (coord q x) q := by
    filter_upwards [trace_reference J g hu q] with y hy
    have hy' := (lt_of_lt_of_le (by positivity) (hy _ ha)).ne'
    have hf : DifferentiableAt ℝ (traceLikelihood S q (J.traced.density y)) x :=
      (_root_.Papers.quantum_learning_and_measurement.Phase.pairMap
          _).toContinuousLinearMap.differentiableAt.comp x
        ((trace_smooth g q).differentiable one_ne_zero x)
    rw [traceInformation,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trace_path_deriv g,← log_deriv hf hy' i]
    change _ = _ / traceLikelihood S q (J.traced.density y) x
    rw [mul_pow,eq_div_iff hy']
    ring
  have hb := J.unrestricted g hs ha q
  exact ⟨hb.1.congr he.symm,(integral_congr_ae he).trans_le hb.2⟩

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
