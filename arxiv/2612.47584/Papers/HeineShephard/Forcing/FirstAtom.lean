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

public import Papers.HeineShephard.Forcing.RoundEquality

/-!
# Locating the first occupied bin

The minimum of the support fixes the integer translation of each rounded
minimizer. Considering all shifts then recovers the original measure.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open MeasureTheory Filter _root_.Set
open scoped ENNReal Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {l : ℝ}

theorem mass_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) (j : ℤ) :
    mass μ r j = 0 ↔ μ {x | ⌊x + r⌋ = j} = 0 := by
  let : IsProbabilityMeasure (latticeLaw μ r) := lattice_probability μ r
  unfold mass
  rw [measureReal_eq_zero_iff, latticeLaw, Measure.map_apply (floor_measurable r)
    (measurableSet_singleton _)]
  rfl

theorem support_bound {r : ℝ} {a : ℤ} (ha : ∀ j < a, mass μ r j = 0) :
    μ.support ⊆ Ici ((a : ℝ) - r) := by
  apply Measure.support_subset_of_isClosed isClosed_Ici
  have he : ∀ᵐ x ∂μ, ∀ j : ℤ, j < a → ⌊x + r⌋ ≠ j := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : j < a
    · have h : ∀ᵐ x ∂μ, ⌊x + r⌋ ≠ j := by
        rw [ae_iff]
        simpa using (mass_eq_zero μ r j).mp (ha j hj)
      exact h.mono (fun _ hx _ => hx)
    simp [hj]
  change ∀ᵐ x ∂μ, x ∈ Ici ((a : ℝ) - r)
  filter_upwards [he] with x hx
  rw [mem_Ici, sub_le_iff_le_add, ← Int.le_floor]
  exact le_of_not_gt fun h => hx _ h rfl

theorem first_occupied {r t : ℝ} {a : ℤ} (ht : IsLeast μ.support t)
    (ha : ∀ j < a, mass μ r j = 0) (hp : 0 < mass μ r a) : ⌊t + r⌋ = a := by
  have hl := support_bound ha ht.1
  have hu : μ {x | ⌊x + r⌋ = a} ≠ 0 := mt (mass_eq_zero μ r a).mpr hp.ne'
  obtain ⟨x, hx, hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hu
    (ae_restrict_of_ae (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae))
  exact le_antisymm ((Int.floor_mono (add_le_add_left (ht.2 hs) r)).trans_eq hx)
    (Int.le_floor.mpr (sub_le_iff_le_add.mp hl))

/-- Slope locations on the translated integer lattice. -/
def locations (n : ℕ) (t : ℝ) : Fin n → ℝ := fun i => t + i.val

theorem atoms_mass {n : ℕ} {w : Fin n → ℝ} (hw : Law w) (t r : ℝ) (j : ℤ) :
    mass (atomic w (locations n t)) r j =
      ∑ i, if ⌊t + r⌋ + (i.val : ℤ) = j then w i else 0 := by
  let f := fun x : ℝ => ⌊x + r⌋
  have hm : MeasurableSet (f ⁻¹' {j}) := floor_measurable r (measurableSet_singleton _)
  rw [mass, measureReal_def, latticeLaw, Measure.map_apply (floor_measurable r)
    (measurableSet_singleton _)]
  change (atomic w (locations n t)).real (f ⁻¹' {j}) = _
  rw [← integral_indicator_one hm, hw.atomic_integral]
  apply Finset.sum_congr rfl
  intro i _
  have he : f (locations n t i) = ⌊t + r⌋ + (i.val : ℤ) := by
    simp [f, locations, add_right_comm t (i.val : ℝ) r, Int.floor_add_natCast]
  simp [indicator, he]

theorem same_law {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (he : ∀ r j, mass μ r j = mass ν r j) : μ = ν := by
  apply Measure.ext_of_Ici
  intro a
  let : IsProbabilityMeasure (latticeLaw μ (-a)) := lattice_probability μ _
  let : IsProbabilityMeasure (latticeLaw ν (-a)) := lattice_probability ν _
  have h : latticeLaw μ (-a) = latticeLaw ν (-a) :=
    ext_iff_measureReal_singleton.mpr (he _)
  have he' := congrArg (fun m : Measure ℤ => m (Ici 0)) h
  have hp : (fun x : ℝ => ⌊x + -a⌋) ⁻¹' Ici 0 = Ici a := by
    ext x
    simp only [mem_preimage, mem_Ici, Int.le_floor, Int.cast_zero]
    constructor <;> intro hx <;> linarith
  simpa only [latticeLaw, Measure.map_apply (floor_measurable _) measurableSet_Ici, hp] using he'

end Papers.HeineShephard.Arithmetic.Forcing
