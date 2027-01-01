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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityMaximum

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
/-- `Compatible` has type `Prop` in the companion construction. -/
def Compatible (ks : List ℕ) (μ : Params p) (c : ℝ) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (P : Params p → H → ℝ) (T : Fin p → H → ℝ),
    Physical (Star.U p) ks (fun a θ => P θ a) ∧ reportedMean P T 0 = μ ∧
    reportedGain P T = 1 ∧
    (c • Star.benchmark p (ks.length+1) - reportedCov P T).PosSemidef

theorem least (hp : 0 < p) (ks : List ℕ) (μ : Params p) :
    IsLeast {c | Compatible ks μ c} (multiplier p ks) := by
  constructor
  · obtain ⟨C,⟨H,hH,J,T,_,ho,ha,hg,hv,_⟩,hc⟩ :=
      emulate (Star.sensor p) ks hp (by simp) (Star.joint hp ks.length μ)
    exact ⟨H,hH,outputLaw J (Star.U p),T,ho,ha,hg,by rw [hv]; exact hc⟩
  rintro c ⟨H,hH,P,T,ho,ha,hg,hv⟩
  exact (Star.least hp ks μ).2 ⟨H,hH,P,T,ho.observed,ha,hg,hv⟩

theorem sharp (hp : 0 < p) (ks : List ℕ) (μ : Params p) :
    JointReports (ks.length+1) (Star.U p) μ 1 (Star.benchmark p (ks.length+1)) ∧
    (1 : Matrix (Fin p) (Fin p) ℝ).rank = p ∧
    ∀ c, c < multiplier p ks → ¬Compatible ks μ c := by
  refine ⟨Star.joint hp _ _,by simp,fun c hc he => ?_⟩
  exact hc.not_ge ((least hp ks μ).2 he)

theorem necessary_cut (hp : 0 < p) {μ : Params p}
    (he : Compatible ks μ 1) : ∀ k ∈ ks, p ≤ k := by
  have h := (least hp ks μ).2 he
  rw [multiplier,div_le_iff₀ (precision_pos hp ks),one_mul,Nat.cast_add,Nat.cast_one] at h
  exact (lossless_iff p ks).mp ((precision_upper p ks).antisymm h)

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
