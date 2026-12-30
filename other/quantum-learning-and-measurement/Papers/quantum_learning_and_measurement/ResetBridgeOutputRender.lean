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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputRaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}
open Reuse.Records

/-- `render` in the companion construction. -/
def render (V : Mat n) : Mat (Branch n a b) →ₗ[ℂ] Mat (b × a) where
  toFun C := Matrix.of fun i j =>
    forward (input V (Matrix.single i.2 j.2 1)) C i.1 j.1
  map_add' C G := by
    ext i j
    simp only [of_apply,map_add,Matrix.add_apply]
  map_smul' c C := by
    ext i j
    simp only [of_apply,map_smul,Matrix.smul_apply,RingHom.id_apply]

theorem render_factor {C : Mat (Branch n a b)} (hc : C.PosSemidef) (V : Mat n) :
    render V C = terminal (action (factor C).op) V := by
  rw [terminal,← picture_apply]
  ext i j
  change forward (input V (Matrix.single i.2 j.2 1)) C i.1 j.1 =
    channelMap (fun i => action (factor C).op i V) (Matrix.single i.2 j.2 1) i.1 j.1
  rw [action_map,factor_forward hc]

namespace Raw
variable [Nonempty n] [Nonempty a] (M : Raw W n a b)

theorem row_terminal (y : W) (V : Mat n) :
    terminal (M.row y) V = render V (M.law.density y) :=
  (render_factor (M.law.psd y) V).symm

theorem terminal_mass (V : Mat n) :
    Integrable (fun y => terminal (M.row y) V) M.law.reference := by
  simp only [M.row_terminal]
  exact (render (a := a) (b := b) V).toContinuousLinearMap.integrable_comp M.law.integrable

theorem recover {s : Set W} (hs : MeasurableSet s) (V : Mat n) :
    (∫ y in s, terminal (M.row y) V ∂M.law.reference) = render V (M.op s) := by
  let L := (render (a := a) (b := b) V).toContinuousLinearMap
  simp only [M.row_terminal]
  have ht := L.integral_comp_comm (M.law.integrable.integrableOn (s := s))
  rw [M.law.recover hs] at ht
  exact ht

theorem finish (cap : ℕ → ℕ) :
    Broad n b cap (m := 1) (a := a) (fun Q => render (Q 0) (M.op Set.univ)) := by
  refine .finish M.density M.terminal_mass fun Q => ?_
  simpa only [setIntegral_univ] using (M.recover MeasurableSet.univ (Q 0)).symm

end Raw

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
