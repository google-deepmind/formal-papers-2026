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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityRefine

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
/-- `finalLaw` is given by `(evaluated f X (C y) θ).trace.re`. -/
def finalLaw (f : Θ → Mat D) (X : Θ → Mat A)
    (C : Ω → Operation (Entry D A) Unit) (y : Ω) (θ : Θ) :=
  (evaluated f X (C y) θ).trace.re

/-- The list contains the internal cuts in chronological order. A CP
map on the slot Choi matrix and the current register can depend on
the entire history. The last call includes its final measurement. -/
inductive Plan (f : Θ → Mat D) (Ω : Type) [Fintype Ω] :
    List ℕ → {A : Type} → [Fintype A] → [DecidableEq A] →
      (Θ → Mat A) → (Ω → Θ → ℝ) → Prop
  | last {A : Type} [Fintype A] [DecidableEq A] {X : Θ → Mat A}
      {C : Ω → Operation (Entry D A) Unit} (hc : Normalized C) :
      Plan f Ω [] X (finalLaw f X C)
  | step {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
      {k : ℕ} {ks : List ℕ} {X : Θ → Mat A}
      {C : I → Operation (Entry D A) (Direction k)} {Q : I → Ω → Θ → ℝ}
      (hc : Normalized C) (next : ∀ i, Plan f Ω ks (evaluated f X (C i)) (Q i)) :
      Plan f Ω (k :: ks) X (marginal Q)

omit [DecidableEq A] [DecidableEq B] [DecidableEq D] [Fintype B] in
theorem evaluated_psd (T : Operation (Entry D A) B) (hx : ∀ θ, (X θ).PosSemidef)
    (θ : Θ) : (evaluated f X T θ).PosSemidef :=
  T.push_psd ((posSemidef_vecMulVec_self_star _).kronecker (hx θ))

omit [DecidableEq A] in
theorem Normalized.total (h : Normalized C) (hu : ∀ θ, (f θ)ᴴ * f θ = 1)
    (X : Θ → Mat A) (θ : Θ) :
    ∑ i, (evaluated f X (C i) θ).trace.re = (X θ).trace.re := by
  rw [← Complex.re_sum]
  simp only [evaluated,Operation.trace_push,← Matrix.trace_sum,← Matrix.sum_mul]
  exact congrArg Complex.re (h _ (unitary_channel _ (hu θ)) _)

theorem Plan.distribution (h : Plan f Ω ks X P)
    (hu : ∀ θ, (f θ)ᴴ * f θ = 1) (hx : ∀ θ, (X θ).PosSemidef) :
    MeasurablePolicy.Distribution X P := by
  induction h with
  | @last A _ _ X C hc =>
    exact ⟨fun y θ => (Complex.nonneg_iff.mp ((evaluated_psd (f:=f) (C y) hx θ).trace_nonneg)).1,
      hc.total hu X⟩
  | step hc _ ih =>
    exact MeasurablePolicy.Distribution.combine (hc.total hu _)
      (fun i => ih i (evaluated_psd _ hx))

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
