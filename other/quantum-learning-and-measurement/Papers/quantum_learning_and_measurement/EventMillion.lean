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

public import Papers.quantum_learning_and_measurement.EventPass

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # The best probability of at most a hundred mistakes on a million devices

Both optima use the same class of circuits and include the same events.
The quotient is defined even in a class whose supremum is not attained,
since announcing a fixed list passes with strictly positive probability.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Pooled
variable {n : ℕ} {J : Type} [Fintype J] {F : Substitution n J} {L : Labs n}

theorem Tests.positive (h : Tests F L) (b m : ℕ) : 0 < bestPass L b m := by
  obtain ⟨p,hp,he⟩ := h.free
  refine lt_of_lt_of_le ?_ (h.le_best m (Nat.zero_le b) hp)
  rw [within_eq]
  apply Finset.sum_pos'
  · intro z _
    rw [he,Circuit.val,seed_one,one_mul]
    apply mul_nonneg (by positivity)
    unfold scoreAt
    split <;> norm_num
  · let g : Answers n := fun _ => 0
    refine ⟨g,Finset.mem_univ _,?_⟩
    rw [he,Circuit.val,seed_one,one_mul]
    have hh : scoreAt m g g = 1 := by simp [scoreAt,errors]
    change 0 < (1/4:ℝ)^n * scoreAt m g g
    rw [hh,mul_one]
    positivity

theorem Tests.low (h : Tests F L) (hn : n = 1000000) :
    bestPass L 2000000 100 ≤ (0.9101:ℝ)^100 := by
  apply h.best_le
  intro q hq p hp
  have hb := accuracy hp (by omega)
  rwa [show n/10000 = 100 by omega] at hb

theorem Tests.middle (h : Tests F L) (hn : n = 1000000) :
    bestPass L 2001000 100 ≤ 1/75 := by
  apply h.best_le
  intro q hq p hp
  exact ((Pooled.finite (from_lab hp) hn.ge).2 (by omega)).le

theorem Tests.high (h : Tests F L) (hn : n = 1000000) :
    49999/50000 < bestPass L 2010000 100 := by
  obtain ⟨p,hp,he⟩ := h.reads
  refine lt_of_lt_of_le ?_ (h.le_best 100 (by omega) hp)
  rw [within_eq,← prior_total n (49999/50000)]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro z _
  rw [he]
  exact mul_lt_mul_of_pos_left (million_program F z hn) (pow_pos (by norm_num) _)

private lemma round_low : (0.9101:ℝ)^100 < 810796/10000000000 := by norm_num

/-- All figures describe the probability of passing the list as a whole.
Increasing a budget by 0.5 percent multiplies the optimal probability
by more than 12,333 and reduces the optimal failure probability by a
factor greater than 49,995 when the latter quotient is defined. -/
theorem Tests.million (h : Tests F L) (hn : n = 1000000) :
    0 < bestPass L 2000000 100 ∧
    bestPass L 2000000 100 < 1/10000 ∧
    49999/50000 < bestPass L 2010000 100 ∧
    12333 < bestPass L 2010000 100 / bestPass L 2000000 100 ∧
    9998989/10000000 < bestPass L 2010000 100 - bestPass L 2000000 100 ∧
    98664/100000 < bestPass L 2010000 100 - bestPass L 2001000 100 ∧
    49995*(1-bestPass L 2010000 100) < 1-bestPass L 2000000 100 := by
  have hp := h.positive 2000000 100
  have hl := lt_of_le_of_lt (h.low hn) round_low
  have hm := h.middle hn
  have hu := h.high hn
  refine ⟨hp,by linarith only [hl],hu,(lt_div_iff₀ hp).2 ?_,?_,?_,?_⟩
  all_goals linarith only [hl,hm,hu]

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
