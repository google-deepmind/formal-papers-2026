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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacitySuffix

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
variable {Q : ι → Ω → Θ → ℝ}
theorem Suffix.last (hc : Normalized C)
    (h : ∀ i, Suffix f Ω [] (evaluated f X (C i)) (Q i)) :
    Plan f Ω [] X (marginal Q) := by
  choose H hh he using fun i => (h i).stop
  let K (y : Ω) := ∑ i, (C i).pull (H i y)
  have hk (y) : (K y).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => (C i).pull_psd ((hh i).positive y)
  have ht : Admissible (∑ y, K y) := by
    unfold K
    rw [sum_comm]
    simp only [Operation.pull_sum,(hh _).total]
    exact hc
  convert final_effects (f:=f) (X:=X) hk ht using 1
  funext y θ
  simp only [statistics,K,marginal,he,rp,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum,
    Operation.pairing,evaluated]

theorem Suffix.advance (hc : Normalized C)
    (hk : Fintype.card B ≤ k + 1) (hn : Nonempty B)
    (h : ∀ i, Suffix f Ω ks (evaluated f X (C i)) (Q i)) :
    Suffix f Ω (k :: ks) X (marginal Q) := by
  apply suffix_call
  cases ks with
  | nil => exact Suffix.last hc h
  | cons j ks =>
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    exact Plan.step_width (T:=C) hc (fun _ => hk) (fun _ => hn)
      (fun i => (h i).plan (by simp))

theorem Suffix.preprocess {N : ι → Operation A B} (hn : Complete N)
    (h : ∀ i, Suffix f Ω ks ((N i).push ∘ X) (Q i)) :
    Suffix f Ω ks X (marginal Q) := by
  cases ks with
  | nil =>
    choose H hh he using fun i => (h i).stop
    let K (y : Ω) := ∑ i, (N i).pull (H i y)
    have hk : POVM K := by
      refine ⟨fun y => Matrix.posSemidef_sum _ fun i _ =>
        (N i).pull_psd ((hh i).positive y),?_⟩
      unfold K
      rw [sum_comm]
      simp only [Operation.pull_sum,(hh _).total]
      exact hn
    rw [Suffix,ite_eq_left rfl]
    refine ⟨K,hk,?_⟩
    funext y θ
    simp only [K,marginal,he,rp,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum,
      Operation.pairing,Function.comp_apply]
  | cons j ks =>
    exact suffix_call (Plan.process hn fun i => (h i).plan (by simp))

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
