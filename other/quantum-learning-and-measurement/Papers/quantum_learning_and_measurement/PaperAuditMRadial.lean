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

public import Papers.quantum_learning_and_measurement.PaperAuditMGaussian

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! D233. On each layer the squared radius has the gamma transform of
shape Dℓ+t and rate one on every measurable event in the observed direction. -/
open Matrix MeasureTheory Metric QuantumLearning.Block QuantumLearning.Block.Learn
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

noncomputable section
namespace QuantumLearning.PaperAudit.Middle.Gaussian

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {i t : ℕ} {s : ℝ}

omit [Nonempty D] in
private lemma radius (x : Grid D (i + 1)) :
    mass (1 : Mat D) (gram x) = ‖x‖^2 := by
  rw [mass,Matrix.one_mul,gram_trace,← Complex.ofReal_pow,Complex.ofReal_re]

omit [Nonempty D] in
private lemma tilt_integrable (t i : ℕ) (ρ : Mat D) (hs : s ≤ 1 / 4) :
    Integrable (fun x => Real.exp (s * ‖x‖^2) * likelihood t i ρ x)
      (ginibre D (i+1)) := by
  have hi := (Lower.pairL (copies t ρ)).integrable_comp
    (density_moment_int t i (Q := (1:Mat D)) (by simp) hs)
  refine hi.congr (ae_of_all _ fun x => ?_)
  change mass (copies t ρ) (Real.exp (s * mass (1:Mat D) (gram x)) • density t i x) = _
  rw [mass_comm,mass_smul,radius]
  rfl

theorem radial_transform (t i : ℕ) (ρ : Mat D) (hs : s ≤ 1 / 4)
    {A : Set (Grid D (i + 1))} (ha : MeasurableSet A) :
    (∫ x in unitDirection ⁻¹' A, Real.exp (s * ‖x‖^2) * likelihood t i ρ x
      ∂ginibre D (i+1)) =
      (1 - s)⁻¹ ^ (area D i+t) *
        ∫ u : CircleGrid D i in {u | u.val ∈ A}, angularWeight t i ρ u ∂surface D i := by
  have hdir : Measurable (unitDirection (D := D) (i := i)) :=
    measurable_norm.inv.smul measurable_id
  have hw := hdir ha
  have hu : MeasurableSet {u : CircleGrid D i | u.val ∈ A} := measurable_subtypeVal ha
  have hc (u : CircleGrid D i) (r : ℝ) :
      Real.exp (-r^2) * (Real.exp (s * ‖r • u.val‖^2) * likelihood t i ρ (r • u.val)) =
      (r ^ (2*t) * Real.exp (-(1 - s) * r ^ 2)) * likelihood t i ρ u.val := by
    have hh := congrArg (fun B => mass B (copies t ρ)) (scaled_tilt t i 1 s u r)
    simp only [mass_smul,radius,norm_eq_of_mem_sphere,one_pow,mul_one] at hh
    exact hh
  rw [← integral_indicator hw]
  have he := integrate_directions (t := t)
    (g := {u : CircleGrid D i | u.val ∈ A}.indicator (fun u => likelihood t i ρ u.val))
    (z := fun _ => 1-s) ((tilt_integrable t i ρ hs).indicator hw)
    (fun _ => by linarith) (by
      intro u r hr
      have hd : unitDirection (r • u.val) = u.val := by
        rw [unitDirection,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
          norm_eq_of_mem_sphere u,mul_one,inv_smul_smul₀ hr.ne']
      by_cases hua : u.val ∈ A
      · have hrA : r • u.val ∈ unitDirection ⁻¹' A := by rw [Set.mem_preimage,hd]; exact hua
        rw [Set.indicator_of_mem hrA,Set.indicator_of_mem (show u ∈ {u | u.val ∈ A} from hua)]
        exact hc u r
      · have hrA : r • u.val ∉ unitDirection ⁻¹' A := by rw [Set.mem_preimage,hd]; exact hua
        rw [Set.indicator_of_notMem hrA,
          Set.indicator_of_notMem (show u ∉ {u | u.val ∈ A} from hua), smul_zero, smul_zero])
  rw [he,integral_smul,integral_indicator hu,smul_comm]
  congr 1
  rw [← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  rw [angularWeight,directionDensity,mass_smul]
  rfl



private def gammaInt (b : ℕ) (R : Set ℝ) : ℝ :=
  ∫ y in Set.Ioi (0:ℝ), R.indicator (fun r => Real.exp (-r) * r^(b-1)) y

open scoped Classical in
private theorem gamma_total {b : ℕ} (hb : 0 < b) :
    gammaInt b Set.univ = Real.Gamma b := by
  rw [Real.Gamma_eq_integral (by positivity)]
  simp only [gammaInt,Set.indicator_univ,←Real.rpow_natCast _ (b-1),
    Nat.cast_sub hb,Nat.cast_one]

open scoped Classical in
private theorem radial_integral {b : ℕ} (hb : 0 < b) (R : Set ℝ) :
    (∫ r in Set.Ioi (0:ℝ), if r^2 ∈ R then
      r ^ (2*b - 1) * Real.exp (-r^2) else 0) =
      (1/2) * gammaInt b R := by
  classical
  conv_rhs => rw [gammaInt,←integral_comp_rpow_Ioi_of_pos (show (0:ℝ)<2 by norm_num),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [Real.rpow_two,show (2:ℝ) - 1 = 1 by norm_num,Real.rpow_one,smul_eq_mul]
  by_cases h : r^2 ∈ R
  · rw [ite_eq_left h,Set.indicator_of_mem h,show 2*b-1 = 2*(b-1)+1 by omega,
      pow_add,pow_mul]
    ring
  · rw [ite_eq_right h,Set.indicator_of_notMem h,mul_zero,mul_zero]

omit [DecidableEq D] in
open scoped Classical in
private theorem radial_slice {f : Grid D (i + 1) → ℝ}
    (hf : Integrable f (ginibre D (i + 1)))
    (h : ∀ (u : CircleGrid D i) (r : ℝ), 0 < r → f (r • u.val) = r ^ (2 * t) * f u.val)
    {R : Set ℝ} (hr : MeasurableSet R) :
    (∫ x in (fun x : Grid D (i+1) => ‖x‖^2) ⁻¹' R, f x ∂ginibre D (i+1)) =
    (∫ x : Grid D (i+1), Real.exp (-‖x‖^2))⁻¹ *
      ((1/2) * gammaInt (area D i + t) R *
        ∫ u : CircleGrid D i, f u.val ∂(volume : Measure (Grid D (i+1))).toSphere) := by
  have hb := area_pos D i
  have hs := (show Measurable (fun x : Grid D (i+1) => ‖x‖^2) from measurable_norm.pow_const (2:ℕ))
      hr
  have hi := hf.indicator hs
  rw [ginibre,integrable_tilted_iff (f := fun x : Grid D (i+1) => -‖x‖^2)
    radial_unit] at hi
  rw [←integral_indicator hs,ginibre,integral_tilted]
  conv_lhs => simp only [div_eq_inv_mul,mul_smul]
  rw [integral_smul,polar_integral hi,smul_eq_mul]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only
  rw [←radial_integral (show 0 < area D i + t by omega),←integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hpos => ?_
  have hp : 0 < r := hpos
  have he : ‖r • u.val‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hp.le,norm_eq_of_mem_sphere u,mul_one]
  rw [grid_dimension, he,smul_eq_mul,smul_eq_mul]
  by_cases hR : r^2 ∈ R
  · have hx : r • u.val ∈ (fun x : Grid D (i+1) => ‖x‖^2) ⁻¹' R := by
      rw [Set.mem_preimage,he]
      exact hR
    rw [Set.indicator_of_mem hx,h u r hp,ite_eq_left hR,
      show 2*(area D i+t)-1 = (2*area D i-1)+2*t by omega,pow_add]
    ring
  · have hx : r • u.val ∉ (fun x : Grid D (i+1) => ‖x‖^2) ⁻¹' R := by
      rw [Set.mem_preimage,he]
      exact hR
    rw [Set.indicator_of_notMem hx,ite_eq_right hR,mul_zero,mul_zero,zero_mul]

open scoped Classical in
/-- The joint law on each layer factors into the angular measure and the
unit-rate gamma probability. The formula applies to arbitrary measurable
events, including events with zero angular mass. -/
theorem conditional_radius (t i : ℕ) (ρ : Mat D)
    {A : Set (Grid D (i + 1))} (ha : MeasurableSet A) {R : Set ℝ} (hr : MeasurableSet R) :
    (∫ x in ((fun x : Grid D (i+1) => ‖x‖^2) ⁻¹' R) ∩ (unitDirection ⁻¹' A),
      likelihood t i ρ x ∂ginibre D (i+1)) =
    ((∫ y in Set.Ioi (0:ℝ), R.indicator (fun r =>
      Real.exp (-r) * r^(area D i+t-1)) y) / Real.Gamma (↑(area D i+t:ℕ))) *
        ∫ u : CircleGrid D i in {u | u.val ∈ A}, angularWeight t i ρ u ∂surface D i := by
  have hdir : Measurable (unitDirection (D := D) (i := i)) :=
    measurable_norm.inv.smul measurable_id
  have hw := hdir ha
  have hs := (show Measurable (fun x : Grid D (i+1) => ‖x‖^2) from measurable_norm.pow_const (2:ℕ))
      hr
  let f := (unitDirection ⁻¹' A).indicator (likelihood t i ρ)
  have hi' : Integrable (likelihood t i ρ) (ginibre D (i+1)) := by
    simpa using tilt_integrable t i ρ (s := 0) (by norm_num)
  have hi : Integrable f (ginibre D (i+1)) := hi'.indicator hw
  have h (u : CircleGrid D i) (r : ℝ) (hp : 0 < r) :
      f (r • u.val) = r^(2*t) * f u.val := by
    have hd : unitDirection (r • u.val) = u.val := by
      rw [unitDirection,norm_smul,Real.norm_eq_abs,abs_of_pos hp,
        norm_eq_of_mem_sphere u,mul_one,inv_smul_smul₀ hp.ne']
    have hu : unitDirection u.val = u.val := by
      rw [unitDirection,norm_eq_of_mem_sphere u,inv_one,one_smul]
    unfold f
    simp only [Set.indicator,Set.mem_preimage,hd,hu]
    split
    · rw [likelihood,likelihood,density_scale,mass_smul]
    · rw [mul_zero]
  have hb : 0 < area D i + t := Nat.add_pos_left (area_pos D i) t
  have h0 := radial_slice hi h MeasurableSet.univ
  rw [Set.preimage_univ,setIntegral_univ,gamma_total hb] at h0
  rw [←directional_mass t i ρ ha,←integral_indicator (hs.inter hw),← Set.indicator_indicator,
    integral_indicator hs,←integral_indicator hw]
  change (∫ x in _, f x ∂ginibre D (i+1)) = gammaInt (area D i+t) R /
    Real.Gamma (↑(area D i+t:ℕ)) * ∫ x, f x ∂ginibre D (i+1)
  rw [radial_slice hi h hr,h0]
  have hg := (Real.Gamma_pos_of_pos (show 0 < (↑(area D i+t:ℕ):ℝ) by positivity)).ne'
  field_simp



end QuantumLearning.PaperAudit.Middle.Gaussian
end

end Papers.quantum_learning_and_measurement
