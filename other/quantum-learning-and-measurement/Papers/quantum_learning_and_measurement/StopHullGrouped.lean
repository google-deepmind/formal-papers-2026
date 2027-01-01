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

public import Papers.quantum_learning_and_measurement.StopHullMenu

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The original call-by-call Bellman objective

The probability of reaching call k is constant on each interval between
two permitted endpoints. Grouping those calls is an equality for every
distribution, including distributions with trailing zeros.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopHull
open StopTail

variable {n i k : ℕ}

/-- `callTail` is given by `∑ j ∈ range n, if k < g.b (j + 1) then q j else 0`. -/
def callTail (g : Grid n) (q : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ range n, if k < g.b (j + 1) then q j else 0

/-- `callValue` is given by `(∑ k ∈ range (g.b n), w k * √(callTail g q k)) ^ 2 + ∑ i ∈ range n, q
i * B (i + 1)`. -/
def callValue (g : Grid n) (w B q : ℕ → ℝ) :=
  (∑ k ∈ range (g.b n), w k * √(callTail g q k)) ^ 2 +
    ∑ i ∈ range n, q i * B (i + 1)

theorem interval_tail (g : Grid n) (q : ℕ → ℝ) (hi : i < n)
    (hk : k ∈ Ico (g.b i) (g.b (i + 1))) : callTail g q k = tail n q i := by
  obtain ⟨h₀,h₁⟩ := mem_Ico.mp hk
  have he : (range n).filter (fun j => k < g.b (j+1)) = Ico i n := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    constructor
    · rintro ⟨hj,h⟩
      exact ⟨le_of_not_gt fun hji => h.not_ge ((duration_mono g hji hi.le).trans h₀),hj⟩
    · rintro ⟨h,hj⟩
      exact ⟨hj,h₁.trans_le (duration_mono g (Nat.succ_le_succ h) hj)⟩
  rw [callTail,← sum_filter,he,tail]

theorem grouped_response (g : Grid n) (w q : ℕ → ℝ) :
    response n (cumulative g w) q =
      ∑ k ∈ range (g.b n), w k * √(callTail g q k) := by
  let f (j) := ∑ k ∈ range (g.b j), w k * √(callTail g q k)
  have hz : f 0 = 0 := by simp [f,g.origin]
  change response n (cumulative g w) q = f n
  rw [← sub_zero (f n),← hz,← sum_range_sub]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  unfold f
  rw [grouped_width g w hi',Finset.sum_mul,← sum_Ico_eq_sub _ (g.step i hi').le]
  exact sum_congr rfl fun k hk => by rw [interval_tail g q hi' hk]

theorem grouped_objective (g : Grid n) (w B q : ℕ → ℝ) :
    objective n (cumulative g w) B q = callValue g w B q := by
  rw [objective,grouped_response,callValue]

theorem cumulative_embed (g : Grid n) (w : ℕ → ℚ) :
    embed (cumulative g w) = cumulative g (embed w) := by
  funext j
  exact map_sum (Rat.castHom ℝ) w (range (g.b (min j n)))

theorem rational_calls (g : Grid n) (hn : 0 < n) (w B : ℕ → ℚ)
    (hw : ∀ k < g.b n, 0 ≤ w k) :
    let r := solve (cumulative g w) B n
    IsLaw n (embed r.mass) ∧
      callValue g (embed w) (embed B) (embed r.mass) = (r.value : ℝ) ∧
      ∀ q, IsLaw n q → callValue g (embed w) (embed B) q ≤ (r.value : ℝ) := by
  have hc := rational_correct (cumulative_zero g w) (cumulative_mono g w hw) B hn
  have hv := hc.exact_value
  have hu := hc.upper
  rw [cumulative_embed, grouped_objective] at hv
  refine ⟨hc.feasible,hv,?_⟩
  intro q hq
  rw [← grouped_objective,← cumulative_embed]
  exact hu q hq


end QuantumLearning.StopHull
end

end Papers.quantum_learning_and_measurement
