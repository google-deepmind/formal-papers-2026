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

public import Papers.quantum_learning_and_measurement.LearnBridgeCoverPartitions
public import Papers.quantum_learning_and_measurement.LearnBridgeDevices

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Metric nets and compact closure in a complete target
-/

open Finset
noncomputable section
namespace QuantumLearning.Calibration

variable {X Y : Type*} [PseudoMetricSpace Y] {f : X → Y}

theorem covered_iff_totallyBounded (f : X → Y) :
    Covered (fun x y => dist (f x) (f y)) ↔ TotallyBounded (Set.range f) := by
  classical
  constructor
  · intro h
    rw [Metric.totallyBounded_iff]
    intro ε he
    obtain ⟨A,ha⟩ := h _ (half_pos he)
    refine ⟨f '' (A : Set X),A.finite_toSet.image _,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,hxy⟩ := ha x
    exact Set.mem_iUnion₂.mpr ⟨f y,⟨y,hy,rfl⟩,Metric.mem_ball.mpr (hxy.trans_lt (half_lt_self he))⟩
  intro h ε he
  obtain ⟨s,hs,hf,hc⟩ := Metric.finite_approx_of_totallyBounded h ε he
  let : Fintype s := hf.fintype
  have hx (y : s) : ∃ x, f x = y.val := hs y.property
  choose pick hp using hx
  refine ⟨univ.image pick,?_⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_range_self x))
  refine ⟨pick ⟨y,hy⟩, mem_image_of_mem _ (mem_univ _),?_⟩
  simpa only [hp] using (Metric.mem_ball.mp hxy).le

theorem covered_iff_compact [CompleteSpace Y] (f : X → Y) :
    Covered (fun x y => dist (f x) (f y)) ↔ IsCompact (closure (Set.range f)) := by
  rw [covered_iff_totallyBounded]
  exact ⟨fun h => h.closure.isCompact_of_isClosed isClosed_closure,
    fun h => h.totallyBounded.subset subset_closure⟩

theorem partitioned_of_totallyBounded (h : TotallyBounded (Set.range f)) :
    Partitioned (fun x y => dist (f x) (f y)) :=
  ((covered_iff_totallyBounded f).mpr h).partitioned
    (fun _ _ => dist_comm _ _) (fun _ _ _ => dist_triangle _ _ _)


end QuantumLearning.Calibration
end

end Papers.quantum_learning_and_measurement
