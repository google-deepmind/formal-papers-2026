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

public import Papers.quantum_learning_and_measurement.StopBridgeFirstLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compositions of the number of full registers separated by small ones
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

/-- `runs` in compositions of the number of full registers separated by small ones. -/
def runs : ℕ → ℕ → List (List ℕ)
  | 0, g => [[g]]
  | s+1, g => (List.range (g+1)).flatMap fun a =>
      (runs s (g-a)).map (a :: ·)

theorem runs_mem (s g : ℕ) (l : List ℕ) :
    l ∈ runs s g ↔ l.length = s+1 ∧ l.sum = g := by
  induction s generalizing g l with
  | zero =>
    cases l with
    | nil => simp [runs]
    | cons u us =>
      cases us <;> simp [runs]
  | succ s ih =>
    cases l with
    | nil => simp [runs]
    | cons u us =>
      simp only [runs,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        List.length_cons,List.sum_cons]
      constructor
      · rintro ⟨a,ha,v,hv,rfl,rfl⟩
        obtain ⟨hl,hs⟩ := (ih _ _).mp hv
        omega
      rintro ⟨hl,hs⟩
      exact ⟨u,by omega,us,(ih _ _).mpr ⟨by omega,by omega⟩,rfl,rfl⟩

theorem runs_nodup (s g : ℕ) : (runs s g).Nodup := by
  induction s generalizing g with
  | zero => simp [runs]
  | succ s ih =>
    rw [runs,List.nodup_flatMap]
    constructor
    · intro a _
      exact List.Nodup.map (fun _ _ h => (List.cons.inj h).2) (ih _)
    apply List.nodup_range.pairwise_of_forall_ne
    intro a _ b _ hab
    apply List.disjoint_iff_ne.mpr
    intro u hu v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
    exact fun h => hab (List.cons.inj h).1

lemma runs_nonempty {s g : ℕ} {l : List ℕ} (h : l ∈ runs s g) : l ≠ [] := by
  intro he
  subst l
  simp [runs_mem] at h

lemma calls_of_runs {s g : ℕ} {l : List ℕ} (h : l ∈ runs s g) :
    calls l = g+(s+1) := by
  obtain ⟨hl,hs⟩ := (runs_mem _ _ _).mp h
  rw [calls,hl,hs]
end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
