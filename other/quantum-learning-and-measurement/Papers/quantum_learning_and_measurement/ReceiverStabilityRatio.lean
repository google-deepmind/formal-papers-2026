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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityGroups

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Transmission ratios and the panels outside a given block
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

/-- `limit` is given by `991/990`. -/
def limit : ℝ := 991/990
/-- `penalty` is given by `limit^167`. -/
def penalty : ℝ := limit^167

theorem limit_ge : 1 ≤ limit := by norm_num [limit]

theorem penalty_pos : 0 < penalty := pow_pos (zero_lt_one.trans_le limit_ge) _

theorem base_pos (n : ℕ) : 0 < visibility n := pow_pos (by norm_num) _

theorem transmission_pos (h : permitted ε ps) : 0 < transmission ps := by
  apply List.prod_pos
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  exact (h p hp).2.2.2.1

theorem ratio_pos (h : permitted ε ps) : 0 < ratio ps :=
  div_pos (transmission_pos h) (base_pos _)

theorem ratio_append (a b : List Sample) :
    ratio (a++b) = ratio a * ratio b := by
  simp only [ratio,transmission,List.map_append,List.prod_append,List.length_append,
    visibility,pow_add,div_mul_div_comm]

theorem transmit (ps : List Sample) : transmission ps = ratio ps * visibility ps.length :=
  (div_mul_cancel₀ _ (base_pos _).ne').symm

theorem ratio_ceiling (h : permitted ε ps) : ratio ps ≤ limit^ps.length := by
  rw [ratio,div_le_iff₀ (base_pos _),visibility,← mul_pow,
    show limit*(99/100) = 991/1000 by norm_num [limit]]
  induction ps with
  | nil => simp [transmission]
  | cons p ps ih =>
    have ht := permitted_tail h
    rw [List.length_cons,pow_succ']
    exact mul_le_mul (h p List.mem_cons_self).2.2.2.2 (ih ht)
      (transmission_pos ht).le (by norm_num)

theorem outside (h : permitted ε gs.flatten) (hp : ps ∈ gs) :
    ∃ xs, permitted ε xs ∧ xs.length + ps.length = gs.flatten.length ∧
      ratio gs.flatten = ratio xs * ratio ps := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hp
  simp only [List.flatten_append,List.flatten_cons] at h ⊢
  refine ⟨a.flatten ++ b.flatten,?_,?_,?_⟩
  · intro p ht
    exact h p (by
      rcases List.mem_append.mp ht with hf|hf
      · exact List.mem_append_left _ hf
      · exact List.mem_append_right _ (List.mem_append_right _ hf))
  · simp only [List.length_append]; omega
  · simp only [ratio_append]
    ring

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
