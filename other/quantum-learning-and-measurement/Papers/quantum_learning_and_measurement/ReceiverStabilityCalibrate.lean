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

public import Papers.quantum_learning_and_measurement.ReceiverStabilitySignal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalizing the weighted experiment at the changed signal
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

theorem noise_nonneg (w : Fit) (gs : List (List Sample)) : 0 ≤ noise w gs :=
  charge_nonneg (coeff w) gs

theorem zero_noise (w : Fit) (h : permitted ε gs.flatten) (hn : noise w gs = 0) :
    planValue w (grouped gs) = 0 := by
  induction gs with
  | nil => rfl
  | cons ps gs ih =>
    have ht : permitted ε gs.flatten := fun p hp => h p (List.mem_append_right _ hp)
    have hv := ratio_pos (permissible_block h List.mem_cons_self)
    have he : noise w (ps::gs) = coeff w ps ^ 2 + noise w gs := rfl
    rw [he] at hn
    have hg : noise w gs = 0 := by
      linarith only [hn,sq_nonneg (coeff w ps),noise_nonneg w gs]
    have hh : coeff w ps = 0 := by
      rw [hg,add_zero,sq_eq_zero_iff] at hn
      exact hn
    have hz : original w ps = 0 :=
      (div_eq_zero_iff.mp hh).resolve_right hv.ne'
    have hi : planValue w (grouped (ps::gs)) = original w ps ^ 2 + planValue w (grouped gs) := by
      simp only [planValue,grouped,original,List.map_cons,List.sum_cons,old_length]
    rw [hi,hz,ih ht hg]
    norm_num

theorem noise_pos (w : Fit) (hg : grouped gs = selected) (h : permitted ε gs.flatten) :
    0 < noise w gs := by
  refine (noise_nonneg w gs).lt_of_ne fun he => ?_
  have hh := zero_noise w h he.symm
  rw [hg] at hh
  exact (selected_pos w).ne' hh

theorem calibrated {w : Fit} (hw : Window storeFit.center storedRadius w)
    (hm : ∀ v, planValue w selected ≤ planValue v selected)
    (hg : grouped gs = selected) (h : permitted ε gs.flatten)
    (ht : 0 < total w gs) (q : Fit) :
    ∃ f, Survey (prescribed w) q gs f (noise w gs / total w gs ^ 2) ∧
      Selective f 1 ∧ ∀ d, f d 0 = 0 := by
  have hp : Proper (grouped gs) := hg.symm ▸ selected_proper
  obtain ⟨f,hf,hd⟩ := matched w q hp h (1/total w gs) 0
  have he : (1/total w gs)^2*noise w gs+(0:ℝ)^2 = noise w gs / total w gs^2 := by
    field_simp
    ring
  rw [he] at hf
  refine ⟨f,hf,fun d => ?_,fun d => (hd d).1⟩
  have hy := (hd d).2
  rw [offset_only hw hm hg,← total] at hy
  convert hy using 1
  field_simp

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
