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

public import Papers.quantum_learning_and_measurement.StopBridgeVectorLocal

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset InnerProductSpace
namespace Average
open Local

variable {X Y : Type} [MeasurableSpace X] [Fintype Y]
    {μ : Measure X} {A : Y → ℂ} {B : X → Y → ℂ → ℂ} {K α : ℝ}

variable {G : X → ℂ → ℝ≥0∞} {R : ℝ≥0∞} [SFinite μ]

omit [SFinite μ] in
theorem curve_measurable (hg : Measurable (Function.uncurry G)) {p : ℝ → ℂ}
    (hp : Measurable p) :
    Measurable (Function.uncurry (fun x t => G x (p t))) :=
  hg.comp (measurable_fst.prodMk (hp.comp measurable_snd))

omit [SFinite μ] in
theorem section_measurable (hg : Measurable (Function.uncurry G)) {p : ℝ → ℂ}
    (hp : Measurable p) (a b : ℝ) :
    Measurable (fun x => ∫⁻ t in Set.Icc a b, G x (p t)) :=
  (curve_measurable hg hp).lintegral_prod_right

theorem curve_average (hg : Measurable (Function.uncurry G)) {p : ℝ → ℂ}
    (hp : Measurable p) (hi : ∀ t ∈ Set.Icc a b, ∫⁻ x, G x (p t) ∂μ ≤ R) :
    (∫⁻ x, ∫⁻ t in Set.Icc a b, G x (p t) ∂volume ∂μ) ≤ ENNReal.ofReal (b-a) * R := by
  rw [lintegral_lintegral_swap (curve_measurable hg hp).aemeasurable]
  refine (setLIntegral_mono' measurableSet_Icc (g:=fun _ => R) hi).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Icc,mul_comm]

theorem boundary_average (hg : Measurable (Function.uncurry G))
    (hi : ∀ z ∈ halfDisk, ∫⁻ x, G x z ∂μ ≤ R) :
    (∫⁻ x, boundaryIntegral (G x) ∂μ) ≤ ENNReal.ofReal (16+8*π) * R := by
  have hl := curve_average (μ:=μ) hg Complex.measurable_ofReal
    (a:=-8) (b:=8) (R:=R) (fun _ ht => hi _ (real_mem ht))
  have ha := curve_average (μ:=μ) hg rim_continuous.measurable
    (a:=0) (b:=π) (R:=R) (fun _ ht => hi _ (rim_mem ht))
  rw [show (8:ℝ)-(-8)=16 by norm_num] at hl
  rw [sub_zero] at ha
  unfold boundaryIntegral
  rw [lintegral_add_left (section_measurable hg Complex.measurable_ofReal _ _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add hl (mul_le_mul' le_rfl ha)).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    add_mul,mul_assoc]

end Average
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
