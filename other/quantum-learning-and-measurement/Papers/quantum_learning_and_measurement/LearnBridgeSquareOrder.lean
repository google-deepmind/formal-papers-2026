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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpectralPair

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Splitting a two-time integral into ordered pieces
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

open QuantumLearning.Stationary.Dual

theorem diagonal_null : ∀ᵐ z : ℝ × ℝ, z.2 ≠ z.1 := by
  change ∀ᵐ z : ℝ × ℝ ∂volume.prod volume, z.2 ≠ z.1
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => z.2 ≠ z.1)
    ((measurableSet_eq_fun measurable_snd measurable_fst).compl)).mpr
  exact Eventually.of_forall fun x => by
    change ∀ᵐ y : ℝ, y ≠ x
    simp only [ae_iff,not_not]
    exact measure_singleton _

theorem ordered_split (f : ℝ × ℝ → ℂ) (hi : IntegrableOn f (time ×ˢ time)) :
    (∫ z in time ×ˢ time, f z) =
      (∫ z in triangle 0 1, f z) + (∫ z in triangle 0 1, f z.swap) := by
  let D := triangle 0 1
  let R := Prod.swap ⁻¹' D
  have hm : MeasurableSet D := triangle_measurable _ _
  have hr : MeasurableSet R := hm.preimage measurable_swap
  have he : (time ×ˢ time) =ᵐ[volume] D ∪ R := by
    filter_upwards [diagonal_null] with z hz
    simp only [Set.mem_union,Set.mem_preimage,D,R,triangle,time,Set.mem_inter_iff,
      Set.mem_prod,Set.mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap]
    grind
  have hd : Disjoint D R := by
    rw [Set.disjoint_left]
    exact fun z hz hh => lt_asymm (show z.2 < z.1 from hz.2) hh.2
  have h₁ : D ⊆ time ×ˢ time := Set.inter_subset_left
  have h₂ : R ⊆ time ×ˢ time := fun _ hz => ⟨hz.1.2,hz.1.1⟩
  rw [setIntegral_congr_set he,setIntegral_union hd hr (hi.mono_set h₁) (hi.mono_set h₂)]
  congr 1
  rw [← integral_indicator hr,← integral_indicator hm]
  change (∫ z, R.indicator f z ∂volume.prod volume) = _
  rw [← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ D
  · rw [Set.indicator_of_mem (show z.swap ∈ R from hz),Set.indicator_of_mem hz]
  rw [Set.indicator_of_notMem (show z.swap ∉ R from hz),Set.indicator_of_notMem hz]


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
