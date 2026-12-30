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

public import Papers.quantum_learning_and_measurement.BlockStoppingBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive bounded-block lower-bound input

A protocol resets the laboratory between blocks and carries the entire
classical outcome forward. Both the next circuit and its set of potential
labels may depend on that outcome. Even within the block, its stopping
decision may depend on instrument outputs. The trace information bound is
proved for expected total charge as well as a pathwise sample budget.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Experiment

variable {κ Ω : Type*} [Fintype Ω]

/-- `mean` is given by `∑ y, e.p y * c y`. -/
def mean (e : Experiment κ Ω) (c : Ω → ℕ) : ℝ :=
  ∑ y, e.p y * c y

theorem mean_le (e : Experiment κ Ω) {c : Ω → ℕ} {N : ℕ} (hc : ∀ y, c y ≤ N) :
    e.mean c ≤ N := by
  calc
    _ ≤ ∑ y, e.p y * (N : ℝ) := sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast hc y) (e.nonneg y)
    _ = _ := by rw [← Finset.sum_mul, e.total, one_mul]

theorem mean_chain {Γ : Ω → Type*} [∀ y, Fintype (Γ y)] (e : Experiment κ Ω)
    (f : ∀ y, Experiment κ (Γ y)) (p : Ω → ℕ) (g : ∀ y, Γ y → ℕ) :
    (e.thenRun f).mean (fun z => p z.1 + g z.1 z.2) =
      e.mean p + ∑ y, e.p y * (f y).mean (g y) := by
  simp only [mean, thenRun, Fintype.sum_sigma, Nat.cast_add]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_add, sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [(f y).total, one_mul]

/-- `empty` in adaptive bounded-block lower-bound input. -/
def empty (κ : Type*) : Experiment κ PUnit.{v+1} where
  p _ := 1
  path _ _ _ := 1
  increment _ _ := 0
  nonneg _ := zero_le_one
  total := by simp
  base _ _ := rfl
  gradient _ _ := by simp only [mul_zero]; exact hasDerivAt_const _ _
  centered _ := by simp

end Experiment

namespace Last

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty B] [Nonempty P] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Each leaf records a complete classical transcript and its actual charge.
The type of the continuation can vary with the preceding record. -/
inductive Protocol (H : Mat (Half B × P)) (ha : Admissible H)
    (q : Coordinates (Half B × P) κ) (R : ℕ) :
    {Ω : Type v} → [Fintype Ω] → Experiment κ Ω → (Ω → ℕ) → Prop
  | stop : Protocol H ha q R (Experiment.empty κ) (fun _ => 0)
  | step {Ω I : Type v} [Fintype Ω] [Fintype I] [DecidableEq I]
      {M : Type u} [Fintype M] [DecidableEq M] (r : BlockRun Ω I B P M)
      (cap : Fintype.card I ≤ R)
      {Γ : Ω → Type v} [∀ y, Fintype (Γ y)]
      (f : ∀ y, Experiment κ (Γ y)) (g : ∀ y, Γ y → ℕ)
      (next : ∀ y, Protocol H ha q R (f y) (g y)) :
      Protocol H ha q R ((r.experiment H ha q).thenRun f)
        (fun z => (r.live z.1).card + g z.1 z.2)

namespace Protocol

variable {H : Mat (Half B × P)} {ha : Admissible H}
  {q : Coordinates (Half B × P) κ} {R : ℕ}
  {Ω : Type v} [Fintype Ω] {e : Experiment κ Ω} {c : Ω → ℕ}

/-- The sharper expected-budget version. -/
theorem expected (h : Protocol H ha q R e c) :
    e.info ≤ 12 * Real.sqrt R * e.mean c := by
  induction h with
  | stop => simp [Experiment.info_eq, Experiment.mean, Experiment.empty]
  | @step Ω I _ _ _ M _ _ r cap Γ _ f g next ih =>
    let b := r.experiment H ha q
    have hb : b.info ≤ 12 * Real.sqrt R * b.mean (fun y => (r.live y).card) := by
      apply (r.info_expected H ha q).trans
      have hn : 0 ≤ Active.cost b.p r.live := Active.cost_nonneg _ b.nonneg _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast cap))
          (by norm_num)) hn
    rw [Experiment.chain_rule, Experiment.mean_chain b f (fun y => (r.live y).card) g, mul_add]
    apply add_le_add hb
    rw [Finset.mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih y) (b.nonneg y)

/-- The N√R estimate for a fixed maximum number of specimens. -/
theorem sample_bound (h : Protocol H ha q R e c) {N : ℕ} (hN : ∀ y, c y ≤ N) :
    e.info ≤ 12 * (N : ℝ) * Real.sqrt R := by
  apply h.expected.trans
  rw [mul_right_comm (12 : ℝ) N (Real.sqrt R)]
  exact mul_le_mul_of_nonneg_left (e.mean_le hN) (by positivity)

end Protocol
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
