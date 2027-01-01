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

public import Papers.quantum_learning_and_measurement.GuardedPhaseDisk
public import Papers.quantum_learning_and_measurement.GuardedPhaseIndependent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A local strength controlling every readout quadrature

The two extremal label values are points of the unit disk. A sum of
squares proves the resulting variance bound without any division by
the distance to the boundary. The same local strength works for every
quadrature and hence for every outcome of the final measurement.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase

theorem lens_gap (x y u w : ℝ) :
    let A := 1-(x^2+y^2)
    (A*(u^2+w^2)+(x*u+y*w)^2)*(1-x^2) - A*u^2 =
      ((1-x^2)*w + x*y*u)^2 := by
  dsimp
  ring

theorem lens_bound {x y u w : ℝ}
    (hp : (x + u) ^ 2 + (y + w) ^ 2 ≤ 1) (hm : (x - u) ^ 2 + (y - w) ^ 2 ≤ 1) :
    u^2 ≤ (1-(x^2+y^2))*(1-x^2) := by
  let A := 1-(x^2+y^2)
  let B := A-(u^2+w^2)
  have h1 : 0 ≤ B - 2*(x*u+y*w) := by unfold B A; linarith only [hp]
  have h2 : 0 ≤ B + 2*(x*u+y*w) := by unfold B A; linarith only [hm]
  have hB : 0 ≤ B := by linarith only [h1,h2]
  have hBA : B ≤ A := sub_le_self _ (by positivity)
  have hd : (x*u+y*w)^2 ≤ A*B := by
    have ht := mul_le_mul_of_nonneg_right hBA hB
    linarith only [ht,mul_nonneg h1 h2,sq_nonneg (x*u+y*w)]
  have hu : A*(u^2+w^2)+(x*u+y*w)^2 ≤ A^2 := by
    unfold B at hd
    linarith only [hd]
  rcases (hB.trans hBA).eq_or_lt with h0|h0
  · change u^2 ≤ A*(1-x^2)
    rw [← h0,zero_mul]
    unfold B at hB
    linarith only [hB,h0,sq_nonneg w]
  have hx : 0 ≤ 1-x^2 := by unfold A at h0; linarith only [h0,sq_nonneg y]
  apply le_of_mul_le_mul_left _ h0
  have hl : A*u^2 ≤ (A*(u^2+w^2)+(x*u+y*w)^2)*(1-x^2) :=
    sub_nonneg.mp ((lens_gap x y u w).symm ▸ sq_nonneg _)
  change A*u^2 ≤ A*(A*(1-x^2))
  rw [← mul_assoc,← sq]
  exact hl.trans (mul_le_mul_of_nonneg_right hu hx)

variable {v b : ℝ} {w : ℂ} {Z : Mat Wire}

theorem local_labels (hv : Valid v) (hZ : cross channelSpace Z) (hw : ‖w‖ = 1) :
    (1-v^2)*(w * unitSlope Z).re^2 ≤
      (1-‖multiplier v Z‖^2)*(1-(w * multiplier v Z).re^2) := by
  obtain ⟨hp,hm⟩ := disk_labels hv hZ hw
  have h (z : ℂ) (hz : ‖z‖ ≤ 1) : z.re^2 + z.im^2 ≤ 1 := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow,← sq,← sq] at hs
    exact hs
  have hp' := h _ hp
  have hm' := h _ hm
  rw [Complex.add_re,Complex.add_im] at hp'
  rw [Complex.sub_re,Complex.sub_im] at hm'
  have hl := lens_bound hp' hm'
  have he : (w*multiplier v Z).re^2 + (w*multiplier v Z).im^2 = ‖multiplier v Z‖^2 := by
    rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,norm_mul,hw,one_mul]
  rw [he,Complex.re_ofReal_mul,mul_pow,Real.sq_sqrt (by nlinarith only [hv.1,hv.2])] at hl
  exact hl

theorem retained_pos (hv : Valid v) (b : ℝ) : 0 < retained v b := by
  have := noise_pos hv
  unfold retained
  positivity

theorem retained_le_one (hv : Valid v) (b : ℝ) : retained v b ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
    (le_add_of_nonneg_right (mul_nonneg (noise_pos hv).le (sq_nonneg _))))

theorem strength_of_radius (hv : Valid v) {r : ℝ} (hr : v ≤ r) (hr' : r ≤ 1) :
    ∃ b ∈ Set.Icc (0 : ℝ) 1, retained v b = r ∧ noise v * (b*r)^2 = 1-r^2 := by
  have hpos := hv.1.trans_le hr
  have hc := noise_pos hv
  have hu : 0 ≤ 1-r^2 := by nlinarith only [hpos,hr']
  have hl : 1-r^2 ≤ noise v*r^2 := by
    have he : noise v * v^2 = 1-v^2 := div_mul_cancel₀ _ (sq_pos_of_pos hv.1).ne'
    have hm := pow_le_pow_left₀ hv.1.le hr 2
    linarith only [hm,he,mul_le_mul_of_nonneg_left hm hc.le]
  let b := √((1-r^2)/(noise v*r^2))
  have hb : b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr hl)⟩
  have hb' : noise v * (b*r)^2 = 1-r^2 := by
    rw [mul_pow, mul_left_comm, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have he : (1+noise v*b^2)*r^2 = 1 := by linarith only [hb']
  have hd : (retained v b)^2 = r^2 := mul_left_cancel₀
    (show (1+noise v*b^2) ≠ 0 by positivity) ((retained_identity hv b).trans he.symm)
  exact ⟨b,hb,by nlinarith only [hd,retained_pos hv b,hpos],hb'⟩

theorem local_strength (hv : Valid v) (hZ : cross channelSpace Z) :
    ∃ b ∈ Set.Icc (0 : ℝ) 1, ‖multiplier v Z‖ ≤ retained v b ∧
      ∀ w : ℂ, ‖w‖ = 1 → v^2*(w * unitSlope Z).re^2 ≤
        (b * retained v b)^2 * (1-(w * multiplier v Z).re^2) := by
  rcases le_total ‖multiplier v Z‖ v with hr|hr
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,hr.trans_eq (retained_one hv).symm,fun w hw => ?_⟩
    rw [retained_one hv,one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [local_circle hv hZ hw]) (sq_nonneg _)
  obtain ⟨b,hb,he,hq⟩ := strength_of_radius hv hr (multiplier_le hv hZ)
  refine ⟨b,hb,he.ge,fun w hw => ?_⟩
  apply le_of_mul_le_mul_left _ (noise_pos hv)
  have hvq : noise v * v^2 = 1-v^2 := div_mul_cancel₀ _ (sq_pos_of_pos hv.1).ne'
  rw [← mul_assoc,hvq,← mul_assoc (noise v),he,hq]
  exact local_labels hv hZ hw

theorem arbitrary_quadrature {z u : ℂ} {L v : ℝ}
    (h : ∀ w : ℂ, ‖w‖ = 1 → v^2*(w * u).re^2 ≤ L^2 * (1-(w*z).re^2)) (w : ℂ) :
    v^2*(w*u).re^2 ≤ L^2 * (‖w‖^2-(w*z).re^2) := by
  by_cases hw : w = 0
  · simp [hw]
  let a := w / (‖w‖ : ℂ)
  have ha : ‖a‖ = 1 := by
    rw [show a = _ from rfl,norm_div,Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hw)]
  have he (b : ℂ) : (w*b).re = ‖w‖ * (a*b).re := by
    rw [← Complex.re_ofReal_mul, ← mul_assoc,
      show (‖w‖ : ℂ)*a = w from mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]
  rw [he u,he z,mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (h a ha) (sq_nonneg ‖w‖)]

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
