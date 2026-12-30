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

public import Papers.quantum_learning_and_measurement.EchoTwoSeparate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Three-point separation for every budget of at least two calls
-/

noncomputable section
namespace Phase.UnitaryMemory

private lemma echo_two_disk_upper {x r e a b : ℝ} (he : 0 ≤ e)
    (ha : a ≤ 1 + 3 / 2 * e) (hb : b ≤ 1 + 2 * r ^ 4) :
    Real.cos x ^ 2 * a + Real.sin x ^ 2 * b ≤ 1 + 2*r^4*x^2 + 3/2*e := by
  have hc : b ≤ 1 + 3/2*e + 2*r^4 := by linarith
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hc (sq_nonneg _))).trans ?_
  have h := congrArg (fun u => u*(1+3/2*e)) (Real.cos_sq_add_sin_sq x)
  linarith only [h, mul_le_mul_of_nonneg_left (echoSin_sq_upper x)
    (show 0 ≤ r^4 by positivity)]

theorem echoTwoSingle {m : ℕ} (hm : 2 ≤ m) {t : ℝ}
    (ht : |(m : ℝ) * t| ≤ 1 / 2) (f : Mat (Fin 2 × Fin 2) →ₗ[ℂ] ℂ)
    (hstar : ‖f (echoChoi echoPauliZ)‖ ≤ 1) {e : ℝ}
    (he : ∀ s : ℝ, s = 0 ∨ s = t ∨ s = -t →
      ‖f (echoChoi (echoZ s ^ m)) - echoStateObs (echoTwo m (echoZ s))‖ ≤ e) :
    echoTwoRatio m ^ 4 * ((m : ℝ)*t)^2 / 3 ≤ e := by
  let r := echoTwoRatio m
  let z := fun s : ℝ => f (echoChoi (echoZ s ^ m))
  obtain ⟨hl,hu⟩ := echoTwoRatio_bounds hm
  have hr : r^2 ≤ 1/4 := by unfold r; nlinarith
  have hx : ((m : ℝ)*t)^2 ≤ 1/4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at this
    linarith
  have hz : echoStateObs (echoTwo m (echoZ 0)) = 1 := by
    rw [echoTwo_observable]
    apply Complex.ext <;> simp [echoC]
  have ha : ‖z 0 - 1‖ ≤ e := by
    simpa only [hz] using he 0 (Or.inl rfl)
  have h0 : echoSlope (echoTwoWeight r) (z 0) ≤ 1 + 3/2*e := by
    simpa [echoSlope] using echoTwoSlope_error hr ha
  have h1 : echoSlope (echoTwoWeight r) (f (echoChoi echoPauliZ)) ≤ 1 + 2*r^4 :=
    (echoTwoSlope_bound r _).trans (mul_le_of_le_one_right (by positivity) hstar)
  have hub := echo_two_disk_upper (x := (m : ℝ)*t) ((norm_nonneg _).trans ha) h0 h1
  unfold z at hub
  rw [← echoSlope_disk f m t (echoTwoWeight r)] at hub
  have hlow (s : ℝ) (hs : s = t ∨ s = -t) :
      1 + 3*r^4*((m : ℝ)*t)^2 ≤ echoSlope (echoTwoWeight r) (z s) + 3/2*e := by
    have hs2 : ((m : ℝ)*s)^2 = ((m : ℝ)*t)^2 := by
      rcases hs with rfl | rfl <;> simp
    have hp := echoTwo_separation hr (hs2.trans_le hx)
    rw [hs2, show r * ((m : ℝ)*s) = ((m/2 : ℕ) : ℝ)*s from echoTwoRatio_mul hm s,
      ← echoTwo_observable] at hp
    exact hp.trans (echoTwoSlope_error hr ((norm_sub_rev _ _).trans_le (he s (Or.inr hs))))
  change r^4 * ((m : ℝ)*t)^2 / 3 ≤ e
  linarith only [hub, hlow t (Or.inl rfl), hlow (-t) (Or.inr rfl)]

theorem echoTwoThreePoint {m : ℕ} (hm : 2 ≤ m) {t : ℝ}
    (ht : |(m : ℝ) * t| ≤ 1 / 2) (f : Mat (Fin 2 × Fin 2) →ₗ[ℂ] ℂ)
    (hstar : ‖f (echoChoi echoPauliZ)‖ ≤ 1) :
    ∃ s : ℝ, (s = 0 ∨ s = t ∨ s = -t) ∧
      ((m : ℝ)*t)^2 / 243 ≤
        ‖f (echoChoi (echoZ s ^ m)) - echoStateObs (echoTwo m (echoZ s))‖ := by
  let d := fun s : ℝ =>
    ‖f (echoChoi (echoZ s ^ m)) - echoStateObs (echoTwo m (echoZ s))‖
  have hh : ((m : ℝ)*t)^2 / 243 ≤ max (d 0) (max (d t) (d (-t))) := by
    have hl := pow_le_pow_left₀ (by norm_num) (echoTwoRatio_bounds hm).1 4
    apply le_trans _ (echoTwoSingle hm ht f hstar ?_)
    · linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg ((m : ℝ)*t))]
    intro s hs
    change d s ≤ _
    rcases hs with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    exact le_max_of_le_right (le_max_right _ _)
  rw [le_max_iff, le_max_iff] at hh
  rcases hh with h | h | h
  · exact ⟨0, Or.inl rfl, h⟩
  · exact ⟨t, Or.inr (Or.inl rfl), h⟩
  exact ⟨-t, Or.inr (Or.inr rfl), h⟩

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
