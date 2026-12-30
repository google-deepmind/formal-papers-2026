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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityCriterion

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
/-- `link` is given by `Matrix.of fun b j => ∑ r, T b (j.1.1,r) * V (j.1.2,r) j.2`. -/
def link (V : Matrix (D × R) A ℂ) (T : Matrix B (D × R) ℂ) :
    Matrix B (Entry D A) ℂ :=
  Matrix.of fun b j => ∑ r, T b (j.1.1,r) * V (j.1.2,r) j.2

omit [DecidableEq B] [Fintype A] [Fintype B] [DecidableEq A]
  [DecidableEq D] in
theorem link_plug (V : Matrix (D × R) A ℂ) (T : Matrix B (D × R) ℂ)
    (U : Mat D) :
    plug (link V T) U = T * (channelTail U * V) := by
  ext i j
  simp only [plug, link, of_apply, choiKet, sum_mul, Fintype.sum_prod_type, channelTail,
    Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem link_normal {V : Matrix (D × R) A ℂ} {T : ι → Matrix B (D × R) ℂ}
    (hv : Vᴴ * V = 1) (ht : ∑ i, (T i)ᴴ * T i = 1) :
    Normalized (fun i => one (link V (T i))) :=
  circuit_valid ⟨R,ι,V,T,hv,ht⟩

omit [DecidableEq A] [DecidableEq B] [Fintype B] [DecidableEq D] in
theorem linked_state (V : Matrix (D × R) A ℂ) (T : Matrix B (D × R) ℂ) (U : Mat D)
    (x : Ket A) :
    (one (link V T)).push (source U (state x)) =
      state (WithLp.toLp 2 ((T * (channelTail U * V)) *ᵥ x.ofLp)) := by
  rw [direct,plug_state,link_plug]

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
