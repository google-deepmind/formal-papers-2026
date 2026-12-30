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

public import Papers.quantum_learning_and_measurement.EchoObstructSeparate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Three-point obstruction

The center error is charged just as the errors at +t and -t are charged.
No choice of replacement matching the center is assumed.
-/

noncomputable section
namespace Phase.UnitaryMemory

private lemma echo_disk_upper {x r e a b : ℝ} (he : 0 ≤ e)
    (ha : a ≤ 1 + 2 * e) (hb : b ≤ 1 + 8 * r ^ 4) :
    Real.cos x ^ 2 * a + Real.sin x ^ 2 * b ≤ 1 + 8*r^4*x^2 + 2*e := by
  have hc : b ≤ 1 + 2*e + 8*r^4 := by linarith
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hc (sq_nonneg _))).trans ?_
  have h := congrArg (fun u => u*(1+2*e)) (Real.cos_sq_add_sin_sq x)
  linarith only [h, mul_le_mul_of_nonneg_left (echoSin_sq_upper x)
    (show 0 ≤ r^4 by positivity)]

theorem echoSingle (state : Bool) {m : ℕ} (hm : 4 ≤ m) {t : ℝ}
    (ht : |(m : ℝ) * t| ≤ 1 / 2) (f : Mat (Fin 2 × Fin 2) →ₗ[ℂ] ℂ)
    (hstar : ‖f (echoChoi echoPauliZ)‖ ≤ 1) {e : ℝ}
    (he : ∀ s : ℝ, s = 0 ∨ s = t ∨ s = -t →
      ‖f (echoChoi (echoZ s ^ m)) - echoTarget state (((m / 4 : ℕ) : ℝ) * s)‖ ≤ e) :
    echoRatio m ^ 4 * ((m : ℝ)*t)^2 ≤ e := by
  let r := echoRatio m
  let z := fun s : ℝ => f (echoChoi (echoZ s ^ m))
  obtain ⟨hl,hu⟩ := echoRatio_bounds hm
  have hr : r^2 ≤ 1/16 := by unfold r; nlinarith
  have hx : ((m : ℝ)*t)^2 ≤ 1/4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at this
    linarith
  have ha : ‖z 0 - 1‖ ≤ e := by
    simpa only [mul_zero, echoTarget_zero] using he 0 (Or.inl rfl)
  have h0 : echoSlope r (z 0) ≤ 1 + 2*e := by
    simpa [echoSlope] using echoSlope_error hr ha
  have h1 : echoSlope r (f (echoChoi echoPauliZ)) ≤ 1 + 8*r^4 :=
    (echoSlope_bound r _).trans
      ((mul_le_of_le_one_right (Real.sqrt_nonneg _) hstar).trans (echoSlope_coeff r))
  have hub := echo_disk_upper (x := (m : ℝ)*t) ((norm_nonneg _).trans ha) h0 h1
  unfold z at hub
  rw [← echoSlope_disk f m t r] at hub
  have hlow (s : ℝ) (hs : s = t ∨ s = -t) :
      1 + 12*r^4*((m : ℝ)*t)^2 ≤ echoSlope r (z s) + 2*e := by
    have hs2 : ((m : ℝ)*s)^2 = ((m : ℝ)*t)^2 := by
      rcases hs with rfl | rfl <;> simp
    have hp := echoSlope_separation state hr (hs2.trans_le hx)
    rw [hs2, show r * ((m : ℝ)*s) = ((m/4 : ℕ) : ℝ)*s from echoRatio_mul hm s] at hp
    exact hp.trans (echoSlope_error hr ((norm_sub_rev _ _).trans_le (he s (Or.inr hs))))
  change r^4 * ((m : ℝ)*t)^2 ≤ e
  linarith only [hub, hlow t (Or.inl rfl), hlow (-t) (Or.inr rfl)]

theorem echoThreePoint (state : Bool) {m : ℕ} (hm : 4 ≤ m) {t : ℝ}
    (ht : |(m : ℝ) * t| ≤ 1 / 2) (f : Mat (Fin 2 × Fin 2) →ₗ[ℂ] ℂ)
    (hstar : ‖f (echoChoi echoPauliZ)‖ ≤ 1) :
    ∃ s : ℝ, (s = 0 ∨ s = t ∨ s = -t) ∧
      echoRatio m ^ 4 * ((m : ℝ)*t)^2 ≤
        ‖f (echoChoi (echoZ s ^ m)) - echoTarget state (((m / 4 : ℕ) : ℝ) * s)‖ := by
  let d := fun s : ℝ =>
    ‖f (echoChoi (echoZ s ^ m)) - echoTarget state (((m / 4 : ℕ) : ℝ) * s)‖
  have hh : echoRatio m ^ 4 * ((m : ℝ)*t)^2 ≤ max (d 0) (max (d t) (d (-t))) := by
    apply echoSingle state hm ht f hstar
    intro s hs
    change d s ≤ _
    rcases hs with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  rw [le_max_iff, le_max_iff] at hh
  rcases hh with h | h | h
  · exact ⟨0, Or.inl rfl, h⟩
  · exact ⟨t, Or.inr (Or.inl rfl), h⟩
  exact ⟨-t, Or.inr (Or.inr rfl), h⟩

theorem echoStateThreePoint {m : ℕ} (hm : 4 ≤ m) {t : ℝ}
    (ht : |(m : ℝ) * t| ≤ 1 / 2) (f : Mat (Fin 2 × Fin 2) →ₗ[ℂ] ℂ)
    (hstar : ‖f (echoChoi echoPauliZ)‖ ≤ 1) :
    ∃ s : ℝ, (s = 0 ∨ s = t ∨ s = -t) ∧
      (1/7 : ℝ)^4 * ((m : ℝ)*t)^2 ≤
        ‖f (echoChoi (echoZ s ^ m)) - echoStateObs (echoComm (((m / 4 : ℕ) : ℝ) * s))‖ := by
  obtain ⟨s, hs, he⟩ := echoThreePoint true hm ht f hstar
  exact ⟨s,hs,(mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (echoRatio_bounds hm).1 4) (sq_nonneg _)).trans he⟩


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
