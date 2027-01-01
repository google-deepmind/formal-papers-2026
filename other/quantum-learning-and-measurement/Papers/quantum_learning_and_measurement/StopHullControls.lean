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

public import Papers.quantum_learning_and_measurement.StopHullRuns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rational filter controls

The last positive endpoint can be found by comparisons of rational
masses. The amplitude transmission itself is rational. The amplitude
of the other branch is the square root of one minus its square.
-/

namespace QuantumLearning.StopHull
open StopTail

variable {n i t : ℕ} {q : ℕ → ℚ} {r : Solution ℚ} {A B : ℕ → ℝ}

/-- `lastIndex` in rational filter controls. -/
def lastIndex (q : ℕ → ℚ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if 0 < q n then n else lastIndex q n

/-- `transmission` is given by `r.roots (i + 1) / r.roots i`. -/
def transmission (r : Solution ℚ) (i : ℕ) := r.roots (i + 1) / r.roots i

theorem lastIndex_eq (ht : t < n) (hp : 0 < q t) (hz : ∀ j, t < j → j < n → q j = 0) :
    lastIndex q n = t := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ ht).elim
  | succ n ih =>
    rw [lastIndex]
    rcases (Nat.le_of_lt_succ ht).eq_or_lt with he | h
    · subst t
      exact ite_eq_left hp
    rw [hz n h (Nat.lt_succ_self n),ite_eq_right (lt_irrefl _)]
    exact ih h (fun j hj hj' => hz j hj (hj'.trans (Nat.lt_succ_self n)))

theorem lastIndex_spec (hq : IsLaw n (embed q)) :
    StopFilter.Last n (embed q) (lastIndex q n) := by
  obtain ⟨t,ht⟩ := StopFilter.exists_last hq
  have hp : 0 < q t := Rat.cast_pos.mp (ht.final_mass.symm ▸ ht.pos)
  have hz (j) (hj : t < j) (hn : j < n) : q j = 0 := by
    have h := ht.zero_mass hj hn
    rwa [embed,Rat.cast_eq_zero] at h
  rw [lastIndex_eq ht.lt hp hz]
  exact ht

theorem transmission_exact (h : Correct n A B r.real) (i : ℕ) :
    √(tail n (embed r.mass) (i + 1) / tail n (embed r.mass) i) =
      (transmission r i : ℝ) := by
  have hp : IsLaw n (embed r.mass) := h.feasible
  rw [Real.sqrt_div (hp.tail_nonneg (i+1))]
  exact ((congrArg₂ (· / ·) (h.square_roots (i+1)) (h.square_roots i))).trans
    (Rat.cast_div _ _).symm

theorem transmission_pos (h : Correct n A B r.real)
    (hi : i < lastIndex r.mass n) : 0 < transmission r i := by
  have ht := lastIndex_spec (q := r.mass) h.feasible
  apply (Rat.cast_pos (K := ℝ)).mp
  rw [← transmission_exact h]
  exact Real.sqrt_pos.mpr (div_pos (ht.reached hi) (ht.reached hi.le))

theorem control_exact (h : Correct n A B r.real) (i : ℕ) (v : StopFilter.State) :
    let p := tail n (embed r.mass)
    let a := (transmission r i : ℝ)
    StopFilter.keep p i v = (a * v.1,v.2) ∧
      StopFilter.stop p i v = (√(1 - a ^ 2) * v.1,0) := by
  dsimp only
  have hp : IsLaw n (embed r.mass) := h.feasible
  rw [StopFilter.keep,StopFilter.stop,← transmission_exact h,
    Real.sq_sqrt (div_nonneg (hp.tail_nonneg _) (hp.tail_nonneg _))]
  exact ⟨rfl,rfl⟩


end QuantumLearning.StopHull

end Papers.quantum_learning_and_measurement
