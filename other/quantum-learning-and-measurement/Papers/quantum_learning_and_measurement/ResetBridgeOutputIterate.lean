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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputClosure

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

omit [DecidableEq b] in
theorem iterate {L : Action n d d ι} (hl : Stage L)
    {P : κ → Matrix b d ℂ} (hp : ∑ j, (P j)ᴴ * P j = 1)
    (hb : Fintype.card d ≤ budget) {U : Matrix d a ℂ} (hu : Uᴴ * U = 1) (hm : 0 < m) :
    PerformsMap budget m (fun V X =>
      channelMap P ((channelMap (fun i => L i V))^[m] (U * X * Uᴴ))) := by
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      convert finish budget (collect_stage (launch_stage hl hu) hp) using 1
      funext V X
      rw [Function.iterate_one,← launch_map]
      exact (Radius.map_compose P (fun i => launch L U i V) X).symm
    have ht := ih (U := (1:Mat d)) (by simp) (by omega)
    convert ht.before hb (launch_stage hl hu) using 1
    funext V X
    rw [Function.iterate_succ_apply,launch_map,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
