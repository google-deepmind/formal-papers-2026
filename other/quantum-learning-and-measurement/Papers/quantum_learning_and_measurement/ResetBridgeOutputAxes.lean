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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputRank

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
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}

/-- `axes` is given by `fun z => z.elim 1 (fun j => ∑ i, if u i = j then kick (H i) else 0)`. -/
def axes (u : ι ↪ Fin p) (H : ι → Mat n) : Axis p → Mat n :=
  fun z => z.elim 1 (fun j => ∑ i, if u i = j then kick (H i) else 0)

theorem axes_sensor (u : ι ↪ Fin p) (hh : ∀ i, (H i).IsHermitian) :
    Sensor (sensor u H) (axes u H) := by
  classical
  refine ⟨sensor_zero u H,sensor_unitary u hh,?_⟩
  intro j
  by_cases hj : ∃ i, u i = j
  · obtain ⟨i,rfl⟩ := hj
    simpa [axes,u.injective.eq_iff] using sensor_derivative u H i
  push Not at hj
  have hz (v : ℝ) : sensor u H (Pi.single j v) = 1 := by
    simp [sensor,hj,NormedSpace.exp_zero]
  simp only [hz]
  simpa [axes,hj] using hasDerivAt_const (0:ℝ) (1 : Mat n)

theorem desired_differentiable [DecidableEq ι] (a : Type) [Finite a] [DecidableEq a]
    (hs : Suitable C H) (m : ℕ) (u : ι ↪ Fin p) (j : Fin p) :
    DifferentiableAt ℝ (fun z => desired a m C u H (Pi.single j z)) 0 := by
  let _ := Fintype.ofFinite a
  have hv : sensor u H (Pi.single j (0:ℝ)) = 1 := by rw [Pi.single_zero,sensor_zero]
  have hd := (axes_sensor u hs.hermitian).diff j
  exact (outer_derivative (target_derivative (a := a) hv hd m C)).differentiableAt

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
