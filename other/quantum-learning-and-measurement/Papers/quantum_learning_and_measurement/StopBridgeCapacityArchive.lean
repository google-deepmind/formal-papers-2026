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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityComplete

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
variable {F : ι → Type} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  {N : ∀ i, Operation A (F i)} {J : ι → Type} [∀ i, Fintype (J i)]
theorem Plan.process {Q : ι → Ω → Θ → ℝ} (hn : Complete N)
    (h : ∀ i, Plan f Ω ks ((N i).push ∘ X) (Q i)) :
    Plan f Ω ks X (marginal Q) := by
  cases ks with
  | nil =>
    choose T ht he using fun i => (h i).terminal
    convert Plan.last (X:=X) (normalized_merge hn ht) using 1
    funext y θ
    simp only [marginal,he,finalLaw,evaluated,source,merge_apply,pre_apply,Function.comp_apply,
      Matrix.trace_sum,Complex.re_sum]
  | cons k ks =>
    choose J hJ T R ht hr he using fun i => (h i).peel
    rw [congrArg marginal (funext he),flatten R]
    exact .step (normalized_pre hn ht) (fun z => by rw [evaluated_pre]; exact hr _ _)

theorem Plan.preset (N : Operation A B) (hn : N.pull 1 = 1)
    (h : Plan f Ω ks (N.push ∘ X) P) : Plan f Ω ks X P := by
  have hc : Complete (fun _ : Unit => N) := by simpa [Complete] using hn
  simpa only [show marginal (fun _ : Unit => P) = P by
    funext y θ; simp [marginal]] using Plan.process hc (fun _ => h)

theorem closed (f : Θ → Mat D) (ks : List ℕ) :
    MeasurablePolicy.Closed (@Plan D Θ _ _ f Ω _ ks) :=
  fun hn h => Plan.process hn h

theorem scalable (f : Θ → Mat D) (ks : List ℕ) :
    MeasurablePolicy.Scalable (@Plan D Θ _ _ f Ω _ ks) :=
  fun h r _ => h.scale r

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
