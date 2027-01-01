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

public import Papers.quantum_learning_and_measurement.LearnBridgeBranches

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrals on a pair of ordered time simplexes
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}

/-- `simplex` is given by `Set.univ.pi (fun _ => Set.Icc 0 T) ∩ {x | StrictMono x}`. -/
def simplex (T : ℝ) (n : ℕ) : Set (Times n) :=
  Set.univ.pi (fun _ => Set.Icc 0 T) ∩ {x | StrictMono x}

theorem simplex_measurable (T : ℝ) (n : ℕ) : MeasurableSet (simplex T n) := by
  apply MeasurableSet.inter (MeasurableSet.univ_pi (fun _ => measurableSet_Icc))
  exact allowed_measurable (fun i j : Fin n => i < j)

theorem domain_measurable (T : ℝ) (R : Relations n) :
    MeasurableSet (timeCube T n ∩ allowed R) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).inter (allowed_measurable R)

theorem off_endpoint (T : ℝ) (n : ℕ) : ∀ᵐ x : Times n, ∀ i, x i ≠ T := by
  rw [volume_pi, ae_all_iff]
  exact fun i => Measure.ae_eval_ne (α := fun _ : Fin n => ℝ) (fun _ => volume) i T

theorem endpoint_iff {x : Times n} (hx : ∀ i, x i ≠ T) :
    x ∈ simplex T n ↔ x ∈ timeCube T n ∧ StrictMono x := by
  simp only [simplex, timeCube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi,
    Set.mem_univ, forall_const, Set.mem_Icc, Set.mem_Ico]
  exact and_congr_left' (forall_congr' (fun i => and_congr_right' ((hx i).le_iff_lt)))

theorem domains_iff {x : Times (q + p)} (hx : ∀ i, x i ≠ T) :
    splitTimes q p x ∈ simplex T q ×ˢ simplex T p ↔
      x ∈ timeCube T (q+p) ∩ allowed (branchOrder q p) := by
  have hl (i : Fin q) : (splitTimes q p x).1 i ≠ T := by rw [split_left]; exact hx _
  have hr (i : Fin p) : (splitTimes q p x).2 i ≠ T := by rw [split_right]; exact hx _
  rw [Set.mem_prod, endpoint_iff hl, endpoint_iff hr, Set.mem_inter_iff, cube_iff, branch_iff]
  tauto

theorem on_simplexes (T : ℝ) (H : Times q × Times p → ℂ) :
    ∫ x in simplex T q ×ˢ simplex T p, ‖H x‖ =
      overTime T (branchOrder q p) (fun t => H (splitTimes q p t)) := by
  rw [overTime_eq, ← integral_indicator
    ((simplex_measurable T q).prod (simplex_measurable T p)),
    ← integral_indicator (domain_measurable _ _), ← (split_preserving q p).integral_comp']
  apply integral_congr_ae
  filter_upwards [off_endpoint T (q+p)] with x hx
  have hh := domains_iff (p := p) (q := q) hx
  by_cases he : x ∈ timeCube T (q+p) ∩ allowed (branchOrder q p)
  · rw [Set.indicator_of_mem (hh.mpr he), Set.indicator_of_mem he]
  rw [Set.indicator_of_notMem (mt hh.mp he), Set.indicator_of_notMem he]


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
