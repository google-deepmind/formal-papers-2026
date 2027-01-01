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

public import Mathlib.MeasureTheory.Function.Floor
public import Papers.HeineShephard.Sections.Horizontal

/-!
# Rounding an arbitrary slope distribution

The same real shift is used for both samples. This preserves the expected
tent and distance costs, even if the slope distribution is not discrete.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open MeasureTheory Filter _root_.Set
open scoped ENNReal Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {l : ℝ}

/-- The expected cost at a fixed shift r, before averaging over the shift. -/
def roundedCost (l r : ℝ) (x : ℝ × ℝ) : ℝ :=
  pairCost l (rounded x.1 r, rounded x.2 r)

/-- Integral of the shifted cost. -/
def roundedValue (μ : Measure ℝ) (l r : ℝ) : ℝ :=
  ∫ x, roundedCost l r x ∂μ.prod μ

/-- A bound independent of the shift. -/
def majorant (l : ℝ) (x : ℝ × ℝ) : ℝ := 1 + |l| * (|x.1 - x.2| + 1)

theorem majorant_integrable (hμ : Integrable (fun x => x) μ) (l : ℝ) :
    Integrable (majorant l) (μ.prod μ) :=
  (integrable_const 1).add
    ((((hμ.comp_fst μ).sub (hμ.comp_snd μ)).abs.add (integrable_const 1)).const_mul |l|)

theorem roundedCost_bound (l r : ℝ) (x : ℝ × ℝ) : ‖roundedCost l r x‖ ≤ majorant l x := by
  let d := rounded x.1 r - rounded x.2 r
  have hd : |d| ≤ |x.1 - x.2| + 1 := by
    unfold d rounded
    rcases abs_le.mp (le_refl |x.1 - x.2|) with ⟨hl, hu⟩
    exact abs_le.mpr ⟨by linarith [Int.floor_le (x.2 + r), Int.lt_floor_add_one (x.1 + r)],
      by linarith [Int.floor_le (x.1 + r), Int.lt_floor_add_one (x.2 + r)]⟩
  have ht : |tent d| ≤ 1 := by
    rw [tent, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
  rw [Real.norm_eq_abs]
  exact (abs_add_le (tent d) (l * |d|)).trans
    (add_le_add ht (by rw [abs_mul, abs_abs]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)))

/-- Cost of a pair of integers. -/
def latticeCost (l : ℝ) (p : ℤ × ℤ) : ℝ := pairCost l (p.1, p.2)

theorem shifted_measurable (l : ℝ) :
    Measurable (fun z : ℝ × (ℝ × ℝ) => roundedCost l z.1 z.2) := by
     let f := fun z : ℝ × (ℝ × ℝ) => (⌊z.2.1 + z.1⌋, ⌊z.2.2 + z.1⌋)
     have hf : Measurable f := by unfold f; fun_prop
     change Measurable (latticeCost l ∘ f)
     exact (measurable_of_countable _).comp hf

theorem roundedCost_measurable (l r : ℝ) : Measurable (roundedCost l r) :=
  by
    let f := fun z : ℝ × ℝ => (⌊z.1 + r⌋, ⌊z.2 + r⌋)
    have hf : Measurable f := by unfold f; fun_prop
    change Measurable (latticeCost l ∘ f)
    exact (measurable_of_countable _).comp hf

theorem roundedCost_integrable (hμ : Integrable (fun x => x) μ) (l r : ℝ) :
    Integrable (roundedCost l r) (μ.prod μ) :=
  (majorant_integrable hμ l).mono' (roundedCost_measurable l r).aestronglyMeasurable
    (Eventually.of_forall (roundedCost_bound l r))

end Papers.HeineShephard.Arithmetic.Forcing
