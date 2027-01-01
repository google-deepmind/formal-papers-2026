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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityLast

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
variable {H : Type} [Fintype H] {I : H → Type} [∀ h, Fintype (I h)]
  {X : H → Params p → Ket A}
variable {u : List ℕ} {P : H → Ω → Params p → ℝ}
theorem observe (hx : Scheduled p u X)
    (hp : ∀ h, Plan (Star.U p) Ω ks (state ∘ X h) (P h)) :
    Observed (u ++ ks) (marginal P) := by
  induction ks generalizing u H A with
  | nil => rw [List.append_nil]; exact observe_last hx hp
  | cons k ks ih =>
    obtain ⟨K,hK,Y,Q,hy,hq,he⟩ := observe_step hx hp
    rw [he]
    simpa only [List.append_assoc,List.singleton_append] using ih hy hq

omit [DecidableEq A] in
theorem mixed {ρ : Mat A} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ x : A → Ket A, ρ = ∑ i, state (x i) ∧ ∑ i, ‖x i‖^2 = 1 := by
  classical
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hρ.nonneg
  rw [Matrix.star_eq_conjTranspose] at hM
  let x (i : A) : Ket A := WithLp.toLp 2 (fun a => M a i)
  have he : ρ = ∑ i, state (x i) := by
    ext i j
    rw [hM,Matrix.mul_apply,Matrix.sum_apply]
    rfl
  refine ⟨x,he,?_⟩
  simp only [← state_trace,← Complex.re_sum,← Matrix.trace_sum,← he,ht,Complex.one_re]

/-- `Feasible` is given by `∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (ρ : Mat A),
ρ.PosSemidef ∧ ρ.trace = 1 ∧ Plan f Ω ks (fun _ => ρ) P`. -/
def Feasible (f : Θ → Mat D) (ks : List ℕ) (P : Ω → Θ → ℝ) :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (ρ : Mat A),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ Plan f Ω ks (fun _ => ρ) P

theorem Feasible.observed {P : Ω → Params p → ℝ} (h : Feasible (Star.U p) ks P) :
    Observed ks P := by
  obtain ⟨A,_,_,ρ,hρ,ht,hp⟩ := h
  obtain ⟨x,he,hm⟩ := mixed hρ ht
  obtain ⟨Q,hq,rfl⟩ := hp.split (fun i _ => state (x i)) (fun _ => he)
  exact observe (Scheduled.start x hm) hq

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
