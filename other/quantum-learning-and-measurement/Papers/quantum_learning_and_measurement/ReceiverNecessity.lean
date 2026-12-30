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

public import Papers.quantum_learning_and_measurement.ReceiverPenalty

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every optimal report uses the specified five durations almost surely
-/

noncomputable section
namespace QuantumLearning.Receiver

theorem positive_plan {w : Fit} {gs : List (List Panel)} (hn : gs ≠ [])
    (hg : Proper gs) (hs : ∀ p ∈ gs.flatten, Separated w p) : 0 < planValue w gs := by
  cases gs with
  | nil => contradiction
  | cons b bs =>
    have hb := hg b List.mem_cons_self
    have hv : 0 < visibility b.length := by unfold visibility; positivity
    have hx : 0 < blockSpeed w b := by
      cases b with
      | nil => contradiction
      | cons p ps =>
        have hp := hs p (by simp)
        have ht : 0 < panelSpeed w p := by
          unfold panelSpeed
          obtain ⟨ha,hb',hc⟩ := hp
          positivity
        rw [blockSpeed,List.map_cons,List.sum_cons]
        exact add_pos_of_pos_of_nonneg ht (speed_nonneg w ps)
    rw [planValue,List.map_cons,List.sum_cons]
    exact add_pos_of_pos_of_nonneg (by positivity) (plan_nonneg w bs)

theorem selected_caps {w : Fit} (hw : Window storeFit.center storedRadius w) :
    Caps w template (planValue w selected) := by
  intro gs hg he
  by_cases hn : gs = selected
  · exact hn ▸ le_rfl
  · exact (refined_exclusion hw hg he hn).le

theorem strict_departure {w : Fit} {gs : List (List Panel)}
    (hw : Window storeFit.center storedRadius w) (hn : gs ≠ selected)
    {f : Direction → ℝ → ℝ} {s : ℝ} (h : Visits template f s gs) :
    planValue w gs < planValue w selected := by
  obtain ⟨us,hg,he⟩ := h.extend
  have hs : planValue w (gs++us) = planValue w gs + planValue w us := by simp [planValue]
  by_cases hx : gs ++ us = selected
  · have hu : us ≠ [] := by intro h0; rw [h0,List.append_nil] at hx; contradiction
    have hp : Proper us := fun b hb => hg b (List.mem_append_right gs hb)
    have hz : ∀ p ∈ us.flatten, Separated w p := by
      intro p hmem
      apply stored_separation hw p
      rw [← he,List.flatten_append]
      exact List.mem_append_right _ hmem
    rw [← hx,hs]
    exact lt_add_of_pos_right _ (positive_plan hu hp hz)
  · exact (le_of_le_of_eq (le_add_of_nonneg_right (plan_nonneg w us)) hs.symm).trans_lt
      (refined_exclusion hw hg he hx)

theorem strict_report {q u s : ℝ} {f : Direction → ℝ → ℝ} {w : Fit} (fit : Point)
    (hm : f (probe w) 0 = f (residual fit) 0)
    (hc : Certified q (f (probe w)) s) (hd : Selective f 1) (hu : q < u) :
    1 / (s - f (residual fit) 0^2) < u := by
  obtain ⟨hv,a,ha,hb⟩ := hc
  have he : a = 1 := by simpa [probe] using ha.unique (hd (probe w))
  rw [he,one_pow,hm] at hb
  rw [hm] at hv
  have hp : 0 < s - f (residual fit) 0^2 := by
    rcases hv.eq_or_lt with hx|hx
    · rw [← hx,zero_mul] at hb; linarith
    · exact hx
  rw [div_lt_iff₀ hp,mul_comm]
  exact hb.trans_lt (mul_lt_mul_of_pos_left hu hp)

theorem only_five {gs : List (List Panel)} {f : Direction → ℝ → ℝ} {s : ℝ}
    (h : Visits template f s gs) (hn : gs ≠ selected) (hd : Selective f 1) :
    1 / (s - f (residual location) 0^2) < best Stored location := by
  obtain ⟨w,hw,_,_,_,_,_,he⟩ := stored_exact
  obtain ⟨_,_,hlt,hc⟩ := h.penalty (selected_caps hw.closed) (strict_departure hw.closed hn h)
  rw [he]
  exact strict_report location (h.report.nominal _ _) hc hd hlt

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
