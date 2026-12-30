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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineEnergy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform difference-quotient comparison at distinct line powers
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

namespace Setting
variable (D : Setting H G) (g : Seed)

variable [FiniteDimensional ℂ H] {A : ℝ}

/-- `slope` in A uniform difference-quotient comparison at distinct line powers. -/
def slope (n : ℤ) (A : ℝ) :=
  let R := ‖phase g‖ * G
  ‖D.lin g n 1‖ + R * (2*A + A^2 * R) * D.exposure g n

omit [FiniteDimensional ℂ H] in
theorem exposure_nonneg (n : ℤ) : 0 ≤ D.exposure g n := integral_nonneg fun _ => norm_nonneg _

omit [FiniteDimensional ℂ H] in
theorem slope_nonneg (n : ℤ) (ha : 0 ≤ A) : 0 ≤ D.slope g n A := by
  unfold slope
  have h := D.nonneg
  have hh := D.exposure_nonneg g n
  positivity

theorem one_shift (n : ℤ) (hx : 0 ≤ x) (ha : x ≤ A) (ht : t ∈ time) :
    ‖D.displacement g n x t‖ ≤ A * ‖D.lin g n t‖ +
      A^2 * (‖phase g‖ * G) * D.exposure g n := by
  have hp := D.nonneg
  refine ((D.driven g n).shift_bound (D.skew g n) hx ht.1 D.input).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx ha 2) (by positivity))
    (D.lin_integral_le g n ht.2.le) (integral_nonneg fun _ => norm_nonneg _) (by positivity)

theorem difference (n : ℤ) (hx : 0 ≤ x) (hy : x ≤ y) (ha : y ≤ A) :
    ‖D.out g n y 1 - D.out g n x 1‖ ≤ (y-x) * D.slope g n A := by
  let R := ‖phase g‖ * G
  have hr : 0 ≤ R := mul_nonneg (norm_nonneg _) D.nonneg
  let E := D.exposure g n
  refine ((D.driven g n).difference (D.skew g n) (hx.trans hy) hy zero_le_one D.input).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sub_nonneg.mpr hy)
  have hi : IntegrableOn (fun t => ‖D.lin g n t‖) time :=
    (term_continuous (D.driven g n).lead_continuous.continuousOn D.input).integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  have hi' : IntegrableOn (fun _ => A^2*R*E) time :=
    integrableOn_const (by simp [time,Real.volume_Ico])
  refine le_trans (b := ∫ t in time, R * (2*A*‖D.lin g n t‖ + A^2*R*E)) ?_ ?_
  · refine integral_mono_of_nonneg
      (Eventually.of_forall (fun _ => mul_nonneg hr
        (add_nonneg (norm_nonneg _) (mul_nonneg (hx.trans hy) (norm_nonneg _)))))
      (((hi.const_mul (2*A)).add hi').const_mul R) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet time from measurableSet_Ico)] with t ht
    refine mul_le_mul_of_nonneg_left ?_ hr
    change ‖D.displacement g n x t‖ + y*‖D.lin g n t‖ ≤ 2*A*‖D.lin g n t‖ + A^2*R*E
    exact (add_le_add (D.one_shift g n hx (hy.trans ha) ht)
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))).trans_eq (by unfold R E; ring)
  rw [integral_const_mul,integral_add (hi.const_mul (2*A)) hi',integral_const_mul,
    setIntegral_const,smul_eq_mul,show volume.real time = 1 by simp [time,Measure.real,
        Real.volume_Ico]]
  change R * (2*A*E + 1 * (A^2*R*E)) ≤ R * (2*A + A^2*R)*E
  exact le_of_eq (by ring)

omit [FiniteDimensional ℂ H] in
theorem slopes (hu : Located u) (ha : 0 ≤ A) :
    let R := ‖phase g‖ * G
    ∑ i, (D.slope g (u i) A)^2 ≤
      R^2 + (4/9)*R^4 * (2*A + A^2*R)^2 := by
  intro R
  have hh (i) : D.slope g (u i) A ≤ ‖D.lin g (u i) 1‖ +
      R * (2*A + A^2 * R) * D.exposure g (u i) := le_rfl
  refine (normSum_two (fun _ => D.slope_nonneg _ _ ha) hh).trans ?_
  simp only [mul_pow,← mul_sum]
  have h₁ := D.linear_bessel g hu (Set.right_mem_Icc.mpr zero_le_one)
  rw [mul_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (D.exposure_mass g hu)
    (sq_nonneg (R * (2*A + A^2 * R)))
  rw [mul_pow R (2*A + A^2*R)] at h₂
  unfold R at *
  linarith only [h₁,h₂]


end Setting
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
