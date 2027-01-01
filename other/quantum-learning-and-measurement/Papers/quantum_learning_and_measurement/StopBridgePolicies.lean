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

public import Papers.quantum_learning_and_measurement.StopBridgeSequenceInfo
public import Papers.quantum_learning_and_measurement.StopBridgeUniformTree

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

variable {σ : Type}

/-- Fields of `Policy` for the companion construction: `rule`, `next`. -/
structure Policy (σ : Type) where
  /-- `Policy.rule` has type `σ → Choices → ℕ → ℝ`. -/
  rule : σ → Choices → ℕ → ℝ
  /-- `Policy.next` has type `σ → ℕ → σ`. -/
  next : σ → ℕ → σ

namespace Policy

variable (π : Policy σ)

/-- `valid` in the companion construction. -/
def valid : Tree → σ → Prop
  | .endRun, _ => True
  | .node d c, s => Weights d.set (π.rule s d) ∧ ∀ i ∈ d.set, valid (c i) (π.next s i)

/-- `value` in the companion construction. -/
def value : Tree → σ → ℝ
  | .endRun, _ => 0
  | .node d c, s => reward d.last d.set (π.rule s d) +
      ∑ i ∈ d.set, π.rule s d i * value (c i) (π.next s i)

/-- Runs in the companion construction. -/
inductive Runs : Tree → σ → {Ω : Type} → [Fintype Ω] → (Ω → ℝ → ℝ) → Prop
  | done (s : σ) : Runs .endRun s (fun _ : Unit => fun _ => 1)
  | node {d : Choices} {c : ℕ → Tree} {s : σ}
      (u : d.block.Controls) {a : ℕ} (h : StopFilter.Last d.count (d.load (π.rule s d)) a)
      (hu : d.block.gain u (d.load (π.rule s d)) 1 =
        response d.count (d.block.total 1) (d.load (π.rule s d)))
      {Ω : Fin d.block.count → Type} [∀ i, Fintype (Ω i)] {P : ∀ i, Ω i → ℝ → ℝ}
      (hp : ∀ i : Fin d.block.count, Runs (c (d.atIndex i)) (π.next s (d.atIndex i)) (P i)) :
      Runs (.node d c) s (d.block.combine u (d.load (π.rule s d)) a P)

variable {π} {s : σ} {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ}

lemma Runs.qubit (h : π.Runs t s P) : QubitTree t.layout P := by
  induction h with
  | done => exact .done
  | node u hl _ _ ih => exact .next u hl ih

lemma Runs.information (h : π.Runs t s P) :
    StopFilter.information (observe 1 P) = π.value t s := by
  induction h with
  | done =>
    have hz : deriv (line (1:ℝ) (fun _ : ℝ => (1:ℝ))) 0 = 0 := (hasDerivAt_const 0 1).deriv
    simp [StopFilter.information,StopFilter.contribution,observe,hz,value]
  | @node d c s u a hl hu Ω f P hp ih =>
    rw [d.block.combine_info u hl (fun i => (hp i).qubit.law),hu,value]
    have he (i : Fin d.count) : d.load (π.rule s d) i = π.rule s d (d.atIndex i) := by
      rw [Choices.load,Choices.point_at]
    rw [Choices.group_response he le_rfl,← d.sum_eq]
    simp only [ih]
    apply congrArg (_ + ·)
    exact sum_congr rfl fun i _ => congrArg (· * _) (he i)

theorem realizes (h : π.valid t s) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ), π.Runs t s P := by
  induction t generalizing s with
  | endRun => exact ⟨Unit,inferInstance,_,.done s⟩
  | node d c ih =>
    rw [valid] at h
    obtain ⟨a,hl⟩ := StopFilter.exists_last (d.load_law h.1)
    obtain ⟨u,hu⟩ := d.block.extremes (d.load (π.rule s d)) 1
    choose Ω f P hp using fun i : Fin d.block.count => ih _ (h.2 _ (d.mem i))
    exact ⟨Block.Labels Ω,inferInstance,_,.node (d:=d) (c:=c) u hl hu hp⟩

theorem lower (h : π.valid t s) : π.value t s ≤ t.stopped := by
  obtain ⟨Ω,f,P,hp⟩ := realizes h
  rw [← hp.information]
  exact (hp.qubit.physical.upper 1).2.2

end Policy

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
