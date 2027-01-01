/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Forcing.RoundLaw

/-!
# The integer law of rounded slopes
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open MeasureTheory Filter _root_.Set
open scoped ENNReal Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {l : ℝ}

/-- Distribution of the integer part of X+r. -/
def latticeLaw (μ : Measure ℝ) (r : ℝ) : Measure ℤ := μ.map fun x => ⌊x + r⌋

theorem floor_measurable (r : ℝ) : Measurable (fun x : ℝ => ⌊x + r⌋) :=
  by fun_prop

theorem lattice_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) :
    IsProbabilityMeasure (latticeLaw μ r) :=
  (Measure.isProbabilityMeasure_map_iff (floor_measurable r).aemeasurable).mpr inferInstance

theorem discrete_integral {α : Type} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : Measure α} {f : α → ℝ} (hf : Integrable f ν) :
    HasSum (fun i => ν.real {i} * f i) (∫ i, f i ∂ν) := by
  rw [← Measure.sum_smul_dirac ν] at hf
  have h := hasSum_integral_measure hf
  simp only [Measure.sum_smul_dirac, integral_smul_measure, integral_dirac, smul_eq_mul] at h
  exact h

/-- The probability of a given rounded slope. -/
def mass (μ : Measure ℝ) (r : ℝ) (j : ℤ) := (latticeLaw μ r).real {j}

theorem discrete_value (hμ : Integrable (fun x => x) μ) (l r : ℝ) :
    IntegerValue l (mass μ r) (roundedValue μ l r / 2) := by
  let ν := latticeLaw μ r
  let : IsProbabilityMeasure ν := lattice_probability μ r
  refine ⟨fun _ => measureReal_nonneg, ?_, ?_⟩
  · have h := discrete_integral (integrable_const (1 : ℝ) (μ := ν))
    unfold mass
    simpa [ν] using h
  have he : ν.prod ν = (μ.prod μ).map
      (Prod.map (fun x => ⌊x + r⌋) (fun y => ⌊y + r⌋)) :=
    Measure.map_prod_map μ μ (floor_measurable r) (floor_measurable r)
  have hm := (measurable_of_countable (latticeCost l))
  have hs := (floor_measurable r).prodMap (floor_measurable r)
  have hf : Integrable (latticeCost l) (ν.prod ν) := by
    rw [he, integrable_map_measure hm.aestronglyMeasurable hs.aemeasurable]
    exact roundedCost_integrable hμ l r
  have hv : roundedValue μ l r = ∫ p, latticeCost l p ∂ν.prod ν := by
    rw [he, integral_map hs.aemeasurable hm.aestronglyMeasurable]
    rfl
  rw [hv]
  apply ((discrete_integral hf).div_const 2).congr_fun
  intro p
  have hp : ({p} : Set (ℤ × ℤ)) = {p.1} ×ˢ {p.2} := by simp
  rw [hp, measureReal_prod_prod, latticeCost, integerTerm, pairCost, tent_int]
  rfl

end Papers.HeineShephard.Arithmetic.Forcing
