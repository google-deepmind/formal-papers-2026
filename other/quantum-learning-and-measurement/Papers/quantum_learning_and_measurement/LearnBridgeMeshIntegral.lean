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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshPartition

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact integration of a measurable quantity by cell assignments
-/

open MeasureTheory Finset Filter
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Control.Mesh

variable {T a δ : ℝ} {n m k : ℕ}
  {r s : Cells n m} {x y : Times n}

theorem cube_measurable (T : ℝ) (n : ℕ) : MeasurableSet (timeCube T n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem cube_finite (T : ℝ) (n : ℕ) : volume (timeCube T n) ≠ ∞ := by
  rw [first_box, box_volume]
  finiteness

theorem cube_real (hT : 0 < T) (n : ℕ) : volume.real (timeCube T n) = T^n := by
  rw [first_box, box_real hT zero_lt_one]
  simp [step]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Times n → V}

theorem cube_integral (hT : 0 < T) (hm : 0 < m) (hi : IntegrableOn F (timeCube T n)) :
    (∫ x in timeCube T n, F x) = ∑ r : Cells n m, ∫ x in box T r, F x := by
  classical
  let f := fun r : Cells n m => (box T r).indicator F
  have he (r : Cells n m) : (∫ x in box T r, F x) = ∫ x, f r x :=
    (integral_indicator (box_measurable _ _)).symm
  have hb (r : Cells n m) : Integrable (f r) volume :=
    (integrable_indicator_iff (box_measurable _ _)).mpr (hi.mono_set (box_subset hT _))
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hb i), ← integral_indicator (cube_measurable T n)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change _ = ∑ i, f i x
  by_cases h : x ∈ timeCube T n
  · obtain ⟨r,hr⟩ := box_exists hT hm h
    rw [Set.indicator_of_mem h, sum_eq_single_of_mem r (mem_univ _)]
    · exact (Set.indicator_of_mem hr _).symm
    intro s _ hs
    exact Set.indicator_of_notMem (fun h' => hs (unique_box hT h' hr)) _
  rw [Set.indicator_of_notMem h]
  exact (sum_eq_zero fun s _ => Set.indicator_of_notMem
    (fun hx => h (box_subset hT s hx)) F).symm

omit [NormedSpace ℝ V] in
theorem integrable_cube {B : ℝ} (T : ℝ) (hf : StronglyMeasurable F)
    (hb : ∀ t, ‖F t‖ ≤ B) : IntegrableOn F (timeCube T n) := by
  have hc : IntegrableOn (fun _ => B) (timeCube T n) := integrableOn_const (cube_finite _ _)
  exact hc.mono' hf.aestronglyMeasurable (Eventually.of_forall hb)


end QuantumLearning.Control.Mesh
end

end Papers.quantum_learning_and_measurement
