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

public import Papers.quantum_learning_and_measurement.StopBridgeSamplingFilter

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Policy

variable {σ : Type} (π : Policy σ)

/-- `evaluate` in the companion construction. -/
def evaluate : Tree → σ → (List ℕ → ℝ) → ℝ
  | .endRun, _, f => f []
  | .node d c, s, f => ∑ i ∈ d.set, π.rule s d i *
      evaluate (c i) (π.next s i) (fun l => f (i :: l))

variable {π} {s : σ} {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ}

theorem Runs.decode (h : π.Runs t s P) :
    ∃ record : Ω → List ℕ, (∀ z, record z ∈ t.allowed) ∧
      ∀ f : List ℕ → ℝ, ∑ z, P z 0 * f (record z) = π.evaluate t s f := by
  induction h with
  | done => exact ⟨fun _ => [],fun _ => by simp [Tree.allowed],fun f => by simp [evaluate]⟩
  | @node d c s u a hl hu Ω k R hp ih =>
    choose record hr he using ih
    let read (z : Block.Labels Ω) := d.atIndex z.1 :: record z.1 z.2.2
    refine ⟨read,fun z => (Tree.cons_allowed _).mpr ⟨d.mem z.1,hr z.1 z.2.2⟩,fun f => ?_⟩
    rw [evaluate,← d.sum_eq,Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_sigma]
    let g (l : List ℕ) := f (d.atIndex i :: l)
    have hs (y : Bool) :
        ∑ r, d.block.combine u (d.load (π.rule s d)) a R ⟨i,y,r⟩ 0 * f (read ⟨i,y,r⟩) =
          d.block.prob u (d.load (π.rule s d)) a i y 0 *
          π.evaluate (c (d.atIndex i)) (π.next s (d.atIndex i)) g := by
      rw [← he i g,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [sum_congr rfl (fun y _ => hs y),← sum_mul,d.block.prob_duration u hl]
    have hh : d.load (π.rule s d) i = π.rule s d (d.atIndex i) := by
      exact congrArg (π.rule s d) (d.point_at i)
    rw [hh]

lemma evaluate_zero {f : List ℕ → ℝ} (h : ∀ l ∈ t.allowed, f l = 0) :
    π.evaluate t s f = 0 := by
  induction t generalizing s f with
  | endRun => exact h [] (by simp [Tree.allowed])
  | node d c ih =>
    rw [evaluate]
    exact sum_eq_zero fun i hi => mul_eq_zero_of_right _
      (ih i (fun l hl => h _ ((Tree.cons_allowed _).mpr ⟨hi,hl⟩)))

end Policy
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
