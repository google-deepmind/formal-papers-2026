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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqRadon
public import Papers.quantum_learning_and_measurement.BlockNormBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite families of norming matrices and measurable selection
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open QuantumLearning.Block.Lower (trace_dual trace_dual_bound traceNorm_continuous traceNorm_nonneg
  traceNorm_le_op)
variable {ε : ℝ} {f : Ω → Mat I}

omit [Fintype J] in
theorem choose_cells [Finite J] [Nonempty J] (R : J → Ω → Prop)
    (hm : ∀ i, MeasurableSet {ω | R i ω}) (hc : ∀ ω, ∃ i, R i ω) :
    ∃ B : Split Ω J, ∀ i ω, ω ∈ B.cell i → R i ω := by
  let _ := Fintype.ofFinite J
  classical
  let : MeasurableSpace J := ⊤
  have : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  obtain ⟨u,hu⟩ := exists_surjective_nat J
  have hx (ω : Ω) : ∃ n, R (u n) ω := by
    obtain ⟨j,hj⟩ := hc ω
    obtain ⟨n,rfl⟩ := hu j
    exact ⟨_,hj⟩
  let b (ω) := u (Nat.find (hx ω))
  have hb : Measurable b :=
    Measurable.find (f := fun n _ => u n) (p := fun n => R (u n))
      (fun _ => measurable_const) (fun n => hm (u n)) hx
  refine ⟨⟨b,fun j => measurableSet_eq_fun hb measurable_const⟩,fun j ω hj => ?_⟩
  change b ω = j at hj
  rw [← hj]
  exact Nat.find_spec (hx ω)

theorem scaled {A X : Mat I} (hε : 0 < ε) (ha : ‖A‖ ≤ ε) :
    Block.Lower.pair A X ≤ ε * traceNorm X := by
  have h : ‖ε⁻¹ • A‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hε,mul_one]
    exact ha
  have he := trace_dual_bound X h
  rw [Block.Lower.pair,smul_mul_assoc,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,
    inv_mul_le_iff₀ hε] at he
  exact he

theorem norming (I : Type) [Fintype I] [DecidableEq I] (hε : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (K : J → Mat I),
      (∀ i, ‖K i‖ ≤ 1) ∧ ∀ X, ∃ i, (1-ε) * traceNorm X ≤ pairL (K i) X := by
  let D := Metric.closedBall (0:Mat I) 1
  have hb (X : Mat I) : X ∈ D ↔ ‖X‖ ≤ 1 := by simp [D,Metric.mem_closedBall]
  obtain ⟨S,hS,hf,hc⟩ := (isCompact_closedBall (0:Mat I) 1).finite_cover_balls hε
  have hn : Nonempty S := by
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hc ((hb 0).mpr (by simp)))
    exact ⟨x,(Set.mem_iUnion.mp hx).choose⟩
  refine ⟨S,hf.fintype,hn,Subtype.val,fun i => (hb _).mp (hS i.property),fun X => ?_⟩
  obtain ⟨A,ha,h⟩ := trace_dual X
  obtain ⟨C,hC⟩ := Set.mem_iUnion.mp (hc ((hb A).mpr ha))
  obtain ⟨hs,hc⟩ := Set.mem_iUnion.mp hC
  rw [Metric.mem_ball,dist_eq_norm] at hc
  have he := scaled (X := X) hε hc.le
  rw [pair_sub_left,h] at he
  refine ⟨⟨C,hs⟩,?_⟩
  change _ ≤ Block.Lower.pair C X
  linarith only [he]


end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
