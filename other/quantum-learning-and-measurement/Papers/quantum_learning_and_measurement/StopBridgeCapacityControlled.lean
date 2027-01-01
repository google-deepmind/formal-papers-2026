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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacitySuccess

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
variable {H : Type} [Fintype H] {r t s : ℕ}
  {f : Params r → Mat D} {W : Matrix (D × R) (Direction p) ℂ}
  {X : H → Params r → Direction t → ℂ}
omit [DecidableEq D] [DecidableEq R] in
theorem workspace_nonempty (hw : Wᴴ * W = 1) : Nonempty D := by
  by_contra he
  let _ := not_nonempty_iff.mp he
  have h := Matrix.ext_iff.mpr hw none none
  simp [Matrix.mul_apply] at h

theorem controlled_history (hw : Wᴴ * W = 1) (hu : ∀ θ, (f θ)ᴴ * f θ = 1)
    (h : Controlled (controlledGate W f) ks X) :
    History f ks (fun j θ => state (WithLp.toLp 2 (X j θ))) := by
  let _ := workspace_nonempty hw
  induction h with
  | start a hn =>
    exact History.start f (fun j => liftKet (a j • basis (none : Direction 0)))
      (by simp only [nominal_mass,hn])
  | @add ks k t s H B _ _ X _ Q P hs hq hc ih =>
    let N (j : H) := recoverProgram W (f 0) (Q j) (P j)
    have hk : Fintype.card (Direction s) ≤ k+1 := by simpa [Direction] using hs
    have hm (j) : Normalized (N j) := recover_normal hw (hu 0) (hq j) (hc j)
    have he : (fun w : Branch H B => evaluated f
        (fun θ => state (WithLp.toLp 2 (X w.1 θ))) (N w.1 (none,w.2))) =
        (fun w θ => state (WithLp.toLp 2 (advance (controlledGate W f) Q P X w θ))) := by
      funext w θ
      exact recover_transfer (f 0) (f θ) (Q w.1) (P w.1) w.2 (X w.1 θ)
    rw [← he]
    exact @History.step (Direction t) (Direction s) D (D × R) B (Params r)
      _ _ _ _ _ _ _ _ k f H _ ks (fun j θ => state (WithLp.toLp 2 (X j θ))) _
      (@ih) N hm hk ⟨none⟩

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
