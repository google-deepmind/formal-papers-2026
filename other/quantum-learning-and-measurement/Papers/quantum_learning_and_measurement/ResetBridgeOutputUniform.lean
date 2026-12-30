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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputExact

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

open scoped ENNReal

theorem uniform (ι : Type) [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] :
    ∃ μ : Measure ι, IsProbabilityMeasure μ ∧ ∀ i, μ.real {i} = (Fintype.card ι : ℝ)⁻¹ := by
  let μ := (Fintype.card ι : ENNReal)⁻¹ • (Measure.count : Measure ι)
  refine ⟨μ, ⟨?_⟩, ?_⟩
  · rw [show (Set.univ : Set ι) = ↑(univ : Finset ι) by simp, show μ = _ from rfl,
      _root_.smul_apply, smul_eq_mul, Measure.count_apply_finset, card_univ]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  intro y
  simp [Measure.real_def, μ]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]
  {ν : Measure ι} [IsProbabilityMeasure ν]

omit [DecidableEq b] in
theorem uniform_stage (hl : Stage L)
    (hu : ∀ i, ν.real {i} = (Fintype.card ι : ℝ)⁻¹) :
    Density ν (fun i => scale (Fintype.card ι : ℝ) (fun _ : Unit => L i)) := by
  refine ⟨Integrable.of_finite,?_⟩
  suffices h : (∫ i, key (scale (Fintype.card ι : ℝ) (fun _ : Unit => L i)) ∂ν) = key L by
    rw [h]
    intro ζ _ Z c hz
    simp only [read_key]
    exact hl Z c hz
  rw [integral_fintype Integrable.of_finite]
  unfold key
  refine Finset.sum_congr rfl fun i _ => ?_
  change ν.real {i} • key (scale (Fintype.card ι : ℝ) (fun _ : Unit => L i)) = _
  rw [hu,key_scale (by positivity),inv_smul_smul₀ (by positivity : (Fintype.card ι : ℝ) ≠ 0),
    key,Fintype.sum_unique]
  rfl

omit [Fintype n] [DecidableEq n] in
theorem uniform_end (L : Action n a b ι)
    (hu : ∀ i, ν.real {i} = (Fintype.card ι : ℝ)⁻¹) (V : Mat n) :
    terminal L V =
      ∫ i, terminal (scale (Fintype.card ι : ℝ) (fun _ : Unit => L i)) V ∂ν := by
  rw [integral_fintype Integrable.of_finite,terminal,output]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : terminal (scale (Fintype.card ι : ℝ) (fun _ : Unit => L i)) V =
      (Fintype.card ι : ℝ) • outer (L i V) (L i V) := by
    refine (output_scale (by positivity : (0:ℝ) ≤ Fintype.card ι)
      (fun _ : Unit => L i V)).trans ?_
    rw [output,Fintype.sum_unique]
  rw [hu,he,inv_smul_smul₀ (by positivity : (Fintype.card ι : ℝ) ≠ 0)]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
