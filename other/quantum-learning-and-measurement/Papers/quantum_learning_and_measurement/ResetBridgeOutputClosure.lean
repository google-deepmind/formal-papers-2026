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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputCommand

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

/-- `launch` in the companion construction. -/
def launch (L : Action n d b ι) (U : Matrix d a ℂ) : Action n a b ι :=
  fun i => {
    toFun V := L i V * U
    map_add' X Y := by rw [map_add,Matrix.add_mul]
    map_smul' c X := by rw [map_smul,Matrix.smul_mul]; rfl }

/-- `collect` in the companion construction. -/
def collect (L : Action n a d ι) (P : κ → Matrix b d ℂ) : Action n a b (ι × κ) :=
  fun i => {
    toFun V := P i.2 * L i.1 V
    map_add' X Y := by rw [map_add,Matrix.mul_add]
    map_smul' c X := by rw [map_smul,Matrix.mul_smul]; rfl }

omit [DecidableEq b] in
omit [Fintype a] in
theorem launch_stage [Finite a] {L : Action n d b ι} (hl : Stage L)
    {U : Matrix d a ℂ} (hu : Uᴴ * U = 1) :
    Stage (launch L U) := by
  let _ := Fintype.ofFinite a
  intro ζ _ Z c hz
  have he := sum_through U (fun i : ζ × ι => L i.2 (Z i.1))
    (c := c) (by rw [Fintype.sum_prod_type]; exact hl _ _ hz)
  rwa [Fintype.sum_prod_type,hu] at he

omit [DecidableEq b] in
omit [Fintype a] in
theorem collect_stage [Finite a] {L : Action n a d ι} (hl : Stage L)
    {P : κ → Matrix b d ℂ} (hp : ∑ j, (P j)ᴴ * P j = 1) :
    Stage (collect L P) := by
  let _ := Fintype.ofFinite a
  intro ζ _ Z c hz
  refine Eq.trans ?_ (hl Z c hz)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (sum_through (L j (Z i)) P (c := 1) (by rw [one_smul,hp])).trans (one_smul _ _)

omit [Fintype n] [DecidableEq n] [DecidableEq a] [Fintype b] [DecidableEq b]
  [DecidableEq d] in
theorem launch_map (L : Action n d b ι) (U : Matrix d a ℂ) (V : Mat n) (X : Mat a) :
    channelMap (fun i => launch L U i V) X =
      channelMap (fun i => L i V) (U * X * Uᴴ) := by
  simp only [channelMap,launch,LinearMap.coe_mk,AddHom.coe_mk,conjTranspose_mul,
    Matrix.mul_assoc]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
