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

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measurable finite labels that resolve countably many events
-/

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace QuantumLearning.ProductTest

variable {X I : Type*} [MeasurableSpace X]

/-- A measurable finite encoding and a representative for each label. -/
structure Label (X : Type*) [MeasurableSpace X] where
  /-- Number of available labels. -/
  m : ℕ
  /-- Assign each point a finite label. -/
  code : X → Fin m
  /-- Choose a representative point for each label. -/
  read : Fin m → X
  /-- `Label.measurable` has type `Measurable code`. -/
  measurable : Measurable code

/-- Replace a point by the representative of its label. -/
def Label.snap (L : Label X) (x : X) := L.read (L.code x)

theorem finite_label {T : Type*} [Finite T] [MeasurableSpace T]
    [MeasurableSingletonClass T] {f : X → T} (hf : Measurable f) :
    ∃ L : Label X, ∀ x, f (L.snap x) = f x := by
  classical
  let := Fintype.ofFinite (Set.range f)
  let e := Fintype.equivFin (Set.range f)
  let s : Set.range f → X := fun y => y.property.choose
  have hs (y : Set.range f) : f (s y) = y.val := y.property.choose_spec
  let L : Label X := ⟨_, fun x => e ⟨f x, Set.mem_range_self x⟩, s ∘ e.symm,
    (measurable_of_countable e).comp hf.subtype_mk⟩
  refine ⟨L, fun x => ?_⟩
  simp [Label.snap, L, hs]

theorem resolve_finite [Finite I] (D : I → Set X) (h : ∀ i, MeasurableSet (D i)) :
    ∃ L : Label X, ∀ i x, L.snap x ∈ D i ↔ x ∈ D i := by
  classical
  let f := fun (x : X) (i : I) => decide (x ∈ D i)
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    apply measurable_to_bool
    simpa [Set.preimage, f] using h i
  obtain ⟨L, hL⟩ := finite_label hf
  refine ⟨L, fun i x => ?_⟩
  have hh := congrFun (hL x) i
  simpa [f] using hh

theorem resolve_countable [Countable I] (D : I → Set X) (h : ∀ i, MeasurableSet (D i)) :
    ∃ L : ℕ → Label X, ∀ i x, ∀ᶠ k in atTop, (L k).snap x ∈ D i ↔ x ∈ D i := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat I
  let J := fun k => {i // e i < k}
  have hJ (k : ℕ) : Finite (J k) :=
    Finite.of_injective (fun i => (⟨e i.val, i.property⟩ : Fin k)) (by
      intro i j hij
      exact Subtype.ext (he (congrArg Fin.val hij)))
  choose L hL using fun k => resolve_finite (fun i : J k => D i.val) (fun i => h _)
  refine ⟨L, fun i x => ?_⟩
  filter_upwards [eventually_gt_atTop (e i)] with k hk
  exact hL k ⟨i, hk⟩ x


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
