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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityRecycling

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
variable {H : Type} [Fintype H] {m r h : ℕ}
  {f : Params r → Mat D} {W : Matrix (D × R) (Direction p) ℂ}
  {M : Matrix (Fin h) (Direction p) ℝ}
/-- `vacuum` is given by `state (liftKet (basis (none : Direction p)))`. -/
def vacuum (p : ℕ) : Mat (Direction p) :=
  state (liftKet (basis (none : Direction p)))

theorem vacuum_psd (p : ℕ) : (vacuum p).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem vacuum_trace (p : ℕ) : (vacuum p).trace = 1 := by
  rw [vacuum,state,trace_vecMulVec,← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K,norm_liftKet_basis,RCLike.ofReal_one,one_pow]

theorem cycle (hu : ∀ θ, (f θ)ᴴ * f θ = 1) (hw : Wᴴ * W = 1) (m : ℕ)
    (θ : Params r) :
    ∃ (H : Type) (_ : Fintype H) (V : H → Direction p → ℂ),
      Senses (controlledGate W f) θ m V ∧
      loop f (recycling (f 0) W) (fun _ => vacuum p) m θ =
        ∑ j, state (WithLp.toLp 2 (V j)) := by
  induction m with
  | zero =>
    refine ⟨Unit,inferInstance,_,Senses.start _ _,?_⟩
    rw [Fintype.sum_unique]
    rfl
  | succ m ih =>
    obtain ⟨H,hH,V,hs,hv⟩ := ih
    refine ⟨H × Option (D × R),inferInstance,
      fun a => rebound none W a.2 *ᵥ outgoing (f 0) (f θ) W *ᵥ V a.1,?_,?_⟩
    · intro T Z i
      exact Senses.step hs hw (outgoing_isometry (hu 0) (hu θ) hw)
        (inside (f 0) (f θ) W) Z i
    unfold loop at hv ⊢
    rw [Function.iterate_succ_apply',evaluated,hv]
    exact recycling_push _ _ _

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
