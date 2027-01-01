module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SymmetricComparison

/-!
# Countable laws embedded as symmetric Borel measures
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {L : Law} {f : ℝ → ℝ}

/-- Sum the weights of histories giving the same real field value. -/
@[expose] def atoms (L : Law) : Measure ℝ :=
  Measure.sum (fun i ↦ ENNReal.ofReal (L.mass i) • Measure.dirac (L.value i))

theorem integral_atoms (hl : Regular L) (hi : Integrable f (atoms L)) :
    (∫ x, f x ∂atoms L) = L.pair f := by
  rw [atoms, integral_sum_measure hi]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (hl.nonneg _), Law.pair]

theorem atoms_finite (hl : Regular L) : IsFiniteMeasure (atoms L) := by
  apply finite
  rw [atoms, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  simpa only [norm_one, mul_one, ENNReal.toReal_ofReal (hl.nonneg _)] using hl.finite

theorem atoms_admissible (hl : Regular L) : Admissible (atoms L) := by
  constructor
  · obtain ⟨e, he, hv⟩ := hl.symm
    rw [mirror, atoms, Measure.map_sum measurable_neg.aemeasurable]
    ext s hs
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    refine Eq.trans ?_ (e.tsum_eq _)
    exact tsum_congr fun i ↦ by
      rw [Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_dirac, he, hv]
  rw [atoms, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp only [norm_of_nonneg (cosh_pos _).le, ENNReal.toReal_ofReal (hl.nonneg _)]
  exact hl.cosh

theorem atoms_mass (hl : Regular L) : mass (atoms L) = L.total := by
  have := atoms_finite hl
  rw [mass, integral_atoms hl (integrable_const _)]
  simp only [Law.pair, mul_one, Law.total]

theorem atoms_h (hl : Regular L) : h (atoms L) = L.h := by
  have := atoms_finite hl
  exact integral_atoms hl (ratio_integrable _)

theorem atoms_u (hl : Regular L) : u (atoms L) = L.u :=
  integral_atoms hl (atoms_admissible hl).moment

theorem atoms_jump (hl : Regular L) (hf : Measurable f)
    (hi : Integrable f (intensity (atoms L))) :
    (∫ x, f x ∂intensity (atoms L)) = ∑' i, L.intensity i * f (L.jump i) := by
  rw [intensity_integral _ hf, integral_atoms hl ((intensity_integrable _ hf).mp hi)]
  simp only [Law.pair, Law.intensity, Law.jump, mul_assoc]

theorem atoms_rate (hl : Regular L) :
    mass (intensity (atoms L)) = ∑' i, L.intensity i := by
  have := (atoms_admissible hl).finite_intensity
  rw [mass, atoms_jump hl measurable_const (integrable_const _)]
  simp only [mul_one]

theorem bounded_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Measurable f)
    (hp : Probe f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hp.bound
  refine (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [norm_of_nonneg (hp.nonneg _)]
  exact hC _

theorem shift_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Measurable f)
    (hp : Probe f) (t : ℝ) : Integrable (fun z ↦ f (t + z)) μ := by
  obtain ⟨C, hC⟩ := hp.bound
  exact bounded_integrable (hf.comp (measurable_const.add measurable_id))
    ⟨fun _ ↦ hp.nonneg _, ⟨C, fun _ ↦ hC _⟩⟩

theorem integral_conv_shift {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Measurable f) (hp : Probe f) (t : ℝ) :
    Measurable (fun x ↦ ∫ y, f (t + (x + y)) ∂ν) ∧
    Integrable (fun x ↦ ∫ y, f (t + (x + y)) ∂ν) μ := by
  have hi := shift_integrable (μ := μ ∗ ν) hf hp t
  have hg : Measurable (fun x : ℝ × ℝ ↦ f (t + (x.1 + x.2))) :=
    hf.comp (measurable_const.add (measurable_fst.add measurable_snd))
  have hg' : Integrable (fun x : ℝ × ℝ ↦ f (t + (x.1 + x.2))) (μ.prod ν) :=
    (integrable_map_measure hi.1 (measurable_fst.add measurable_snd).aemeasurable).mp hi
  exact ⟨hg.stronglyMeasurable.integral_prod_right'.measurable, hg'.integral_prod_left⟩

end

end

end Papers.arxiv_2611_05981.Symmetric
