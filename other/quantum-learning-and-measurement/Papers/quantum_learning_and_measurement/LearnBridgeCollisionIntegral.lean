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

public import Papers.quantum_learning_and_measurement.LearnBridgeAverageStability

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The unresolved integral is supported on repeated cells
-/

open MeasureTheory Finset Filter
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Control.Mesh

variable {T a δ : ℝ} {n m k : ℕ}
  {r s : Cells n m} {x y : Times n}

/-- `collision` is given by `⋃ r ∈ repeated n m, box T r`. -/
def collision (T : ℝ) (n m : ℕ) := ⋃ r ∈ repeated n m, box T r

theorem collision_measurable (T : ℝ) (n m : ℕ) : MeasurableSet (collision T n m) :=
  (repeated n m).measurableSet_biUnion fun _ _ => box_measurable _ _

theorem collision_subset (hT : 0 < T) (n m : ℕ) :
    collision T n m ⊆ timeCube T n := by
  intro x hx
  obtain ⟨r,_,hr⟩ := Set.mem_iUnion₂.mp hx
  exact box_subset hT r hr

theorem collision_box (hT : 0 < T) (hx : x ∈ box T r) :
    x ∈ collision T n m ↔ r ∈ repeated n m := by
  constructor
  · intro h
    obtain ⟨s,hs,h'⟩ := Set.mem_iUnion₂.mp h
    rwa [unique_box hT hx h']
  exact fun h => Set.mem_iUnion₂.mpr ⟨r,h,hx⟩

theorem collision_integral {F : Times n → ℝ} (hT : 0 < T) (hm : 0 < m)
    (hf : IntegrableOn F (timeCube T n)) :
    residual (mass T F m) = ∫ x in collision T n m, F x := by
  have hh := cube_integral hT hm (hf.indicator (collision_measurable T n m))
  rw [setIntegral_indicator (collision_measurable T n m),
    Set.inter_eq_self_of_subset_right (collision_subset hT _ _)] at hh
  rw [hh,← sum_unresolved]
  refine sum_congr rfl fun r _ => ?_
  rw [unresolved]
  split
  next hr =>
    exact setIntegral_congr_fun (box_measurable _ _) fun _ hx =>
      (Set.indicator_of_mem ((collision_box hT hx).mpr hr) F).symm
  next hr =>
    have hz : (∫ _x in box T r, (0:ℝ)) = 0 := by simp
    rw [← hz]
    exact setIntegral_congr_fun (box_measurable _ _) fun _ hx =>
      (Set.indicator_of_notMem (mt (collision_box hT hx).mp hr) F).symm

theorem collision_volume (hn : 1 ≤ n) (hT : 0 < T) (hm : 0 < m) :
    volume.real (collision T n m) ≤ (n.choose 2 : ℝ) * T^n / m := by
  have hf : IntegrableOn (fun _ => (1:ℝ)) (timeCube T n) := integrableOn_const (cube_finite _ _)
  have hh := level_tail (F := fun _ => (1:ℝ)) hn hT (fun _ => zero_le_one) (fun _ => le_rfl) hm
  rwa [collision_integral hT hm hf,setIntegral_const,smul_eq_mul,mul_one,mul_one] at hh

theorem collision_stable (T : ℝ) (m : ℕ) (e : Perm n) :
    reorder e ⁻¹' collision T n m ⊆ collision T n m := by
  intro x hx
  obtain ⟨r,hr,h⟩ := Set.mem_iUnion₂.mp (show reorder e x ∈ collision T n m from hx)
  refine Set.mem_iUnion₂.mpr ⟨r ∘ e.symm,mem_repeated.mpr ?_,mem_box.mpr ?_⟩
  · intro hi
    exact mem_repeated.mp hr (by simpa [Function.comp_def] using hi.comp e.injective)
  intro i
  simpa [reorder_eval] using (mem_box.mp h (e.symm i))


end QuantumLearning.Control.Mesh
end

end Papers.quantum_learning_and_measurement
