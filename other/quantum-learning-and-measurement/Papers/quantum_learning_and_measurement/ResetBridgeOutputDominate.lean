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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputCost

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

theorem composite_trace (B : ι → Matrix d a ℂ) (T : ω → Matrix b d ℂ) {c : ℝ}
    (ht : (∑ j, (T j)ᴴ * T j) ≤ c • (1 : Mat d)) :
    ‖output (fun x : ι × ω => T x.2 * B x.1)‖ ≤ c * (∑ i, (B i)ᴴ * B i).trace.re := by
  refine (Block.Learn.norm_le_trace (output_positive _).nonneg).trans ?_
  rw [output_trace,Fintype.sum_prod_type]
  have hu := trace_real (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    energy_through (B i) T ht)
  rw [← Finset.smul_sum,trace_smul,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hu
  exact hu

theorem link_bound (L : Action n a d ι) (V : Mat n)
    {S : Schedule n d b m} (hs : Broad n b cap S) (Q : Fin m → Mat n) :
    ‖link L V (S Q)‖ ≤ power Q * (read V (key L)).trace.re := by
  obtain ⟨ω,_,R,hr,rfl⟩ := hs.finite
  rw [result,link_paths,read_key]
  exact composite_trace (fun i => L i V) (R Q) (path_energy (hr.runs (bounded _ _)) Q)

/-- `cost` in the companion construction. -/
def cost (V : Mat n) : Mat (Entry n a) →ₗ[ℝ] ℝ where
  toFun G := (read V G).trace.re
  map_add' G H := by
    simp only [read,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re]
  map_smul' c G := by
    simp only [read,Matrix.mul_smul,Matrix.smul_mul,trace_smul,Complex.real_smul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      RingHom.id_apply,smul_eq_mul]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
