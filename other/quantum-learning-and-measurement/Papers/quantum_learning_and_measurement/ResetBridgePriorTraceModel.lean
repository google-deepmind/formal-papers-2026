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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorFaithful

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

/-- `traceState` is given by `density (split P (halves B)) q h x • traceFamily n S q x`. -/
def traceState (n : ℕ) (S : Mat (B × P) → Sq p' ℂ) (q : Coordinates (Half B × P) κ)
    (h : ℝ) (x : κ → ℝ) :=
  density (split P (halves B)) q h x • traceFamily n S q x

theorem trace_smooth (g : Packing n S) (q : Coordinates (Half B × P) κ) :
    ContDiff ℝ 1 (traceFamily n S q) := by
  let w := Registers.wires (Fin n) (B × P)
  let L := (g.apply.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have he : traceFamily n S q = L ∘ w.power ∘ (split P (halves B)).base ∘ (coord q) := by
    funext x
    change _ = g.apply (w.power ((split P (halves B)).base (coord q x)))
    rw [Wires.power,show w = _ from rfl,Registers.packed]
    exact (g.tensor (fun _ => (split P (halves B)).base (coord q x))).symm
  rw [he]
  exact L.contDiff.comp (w.power_smooth.comp ((split P (halves B)).base_smooth.comp
    (coord q).contDiff))

theorem trace_log (g : Packing n S) (hu : S 1 = 1) (ha : Admissible (coord q x))
    {E : Mat (Fin n → history p')} (hp : E.PosSemidef) (he : E ≠ 0) :
    ContDiffAt ℝ 1 (fun u => Real.log (traceLikelihood S q E u)) x := by
  have hf : ContDiff ℝ 1 (traceLikelihood S q E) :=
    (_root_.Papers.quantum_learning_and_measurement.Phase.pairMap
        E).toContinuousLinearMap.contDiff.comp (trace_smooth g q)
  exact hf.contDiffAt.log (trace_pos g hu ha hp he).ne'

theorem traceState_deriv (g : Packing n S)
    (hc : DifferentiableAt ℝ (cut (split P (halves B)) q h) x) :
    DifferentiableAt ℝ (traceState n S q h) x := by
  have hd : DifferentiableAt ℝ (amp (split P (halves B)) q h) x := (root_smooth h x).mul hc
  have hy : DifferentiableAt ℝ (density (split P (halves B)) q h) x := by
    unfold density
    simp only [div_eq_mul_inv]
    exact (hd.pow 2).mul_const _
  exact hy.smul ((trace_smooth g q).differentiable one_ne_zero x)

/-- `traceTangent` is given by `fderiv ℝ (traceState n S q h) x (Pi.single i 1)`. -/
def traceTangent (n : ℕ) (S : Mat (B × P) → Sq p' ℂ) (q : Coordinates (Half B × P) κ)
    (h : ℝ) (x : κ → ℝ) (i : κ) :=
  fderiv ℝ (traceState n S q h) x (Pi.single i 1)

theorem trace_part (g : Packing n S)
    (hc : DifferentiableAt ℝ (cut (split P (halves B)) q h) x)
    (E : Mat (Fin n → history p')) (i : κ) :
    part (jointDensity (split P (halves B)) q h (traceLikelihood S q E)) x i =
      _root_.Papers.quantum_learning_and_measurement.Phase.rp (traceTangent n S q h x i) E := by
  let L := (_root_.Papers.quantum_learning_and_measurement.Phase.pairMap E).toContinuousLinearMap
  have he : jointDensity (split P (halves B)) q h (traceLikelihood S q E) =
      L ∘ traceState n S q h := by
    funext z
    exact (_root_.Papers.quantum_learning_and_measurement.Phase.rp_smul E (traceFamily n S q z)
        (density _ _ _ z)).symm
  rw [part,he,(L.hasFDerivAt.comp x (traceState_deriv g hc).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,_root_.Papers.quantum_learning_and_measurement.Phase.rp_comm]
  rfl

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
