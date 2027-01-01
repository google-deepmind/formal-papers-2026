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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputEnergy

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

/-- `power` is given by `∏ j, energy (Q j)`. -/
def power (Q : Fin m → Mat n) : ℝ := ∏ j, energy (Q j)

theorem power_nonneg (Q : Fin m → Mat n) : 0 ≤ power Q :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

omit [DecidableEq b] in
theorem path_energy (hr : Runs n b budget R) (Q : Fin m → Mat n) :
    (∑ i, (R Q i)ᴴ * R Q i) ≤ power Q • (1:Mat a) := by
  induction hr with
  | @finish a ω _ _ _ L hL =>
    rw [power,Fintype.prod_unique]
    exact stage_energy hL (Q 0)
  | @step a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    let c := power (Fin.tail Q)
    have hc : 0 ≤ c := power_nonneg _
    rw [Fintype.sum_sigma,show power Q = c * energy (Q 0) by
      rw [power,Fin.prod_univ_succ,mul_comm]; rfl,← smul_smul]
    refine le_trans (b := ∑ x, c • ((L x (Q 0))ᴴ * L x (Q 0))) ?_ ?_
    · exact Finset.sum_le_sum fun x _ =>
        energy_through (L x (Q 0)) (R x (Fin.tail Q)) (ih x (Fin.tail Q))
    rw [← Finset.smul_sum]
    exact smul_le_smul_of_nonneg_left (stage_energy hL (Q 0)) hc

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
