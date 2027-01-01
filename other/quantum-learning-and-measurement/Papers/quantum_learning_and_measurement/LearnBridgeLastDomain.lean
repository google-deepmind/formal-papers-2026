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

public import Papers.quantum_learning_and_measurement.LearnBridgeLastCoordinate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cells on which the last interaction is on a specified branch
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}
namespace LastTime

variable {x : Times q} {y : Times p} {t : ℝ}

/-- `latest` is given by `∃ i, ∀ j, y j < x i`. -/
def latest (x : Times q) (y : Times p) := ∃ i, ∀ j, y j < x i

/-- `leading` is given by `(simplex T q ×ˢ simplex T p) ∩ {z | latest z.1 z.2}`. -/
def leading (T : ℝ) (q p : ℕ) :=
  (simplex T q ×ˢ simplex T p) ∩ {z | latest z.1 z.2}

/-- `trailing` is given by `(simplex T q ×ˢ simplex T p) ∩ {z | latest z.2 z.1}`. -/
def trailing (T : ℝ) (q p : ℕ) :=
  (simplex T q ×ˢ simplex T p) ∩ {z | latest z.2 z.1}

theorem latest_measurable (q p : ℕ) :
    MeasurableSet {z : Times q × Times p | latest z.1 z.2} := by
  simp only [latest,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iInter fun j =>
    measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)

theorem leading_measurable (T : ℝ) (q p : ℕ) : MeasurableSet (leading T q p) :=
  ((simplex_measurable _ _).prod (simplex_measurable _ _)).inter (latest_measurable _ _)

theorem trailing_measurable (T : ℝ) (q p : ℕ) : MeasurableSet (trailing T q p) :=
  ((simplex_measurable _ _).prod (simplex_measurable _ _)).inter
    ((latest_measurable _ _).preimage measurable_swap)

theorem simplex_snoc :
    snoc x t ∈ simplex T (q+1) ↔ x ∈ simplex T q ∧ t ∈ Set.Icc 0 T ∧ ∀ i, x i < t := by
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro i _
      simpa [snoc] using h.1 i.castSucc (Set.mem_univ _)
    · intro i j hij
      simpa [snoc] using h.2 (show i.castSucc < j.castSucc by simpa)
    · simpa [snoc] using h.1 (Fin.last q) (Set.mem_univ _)
    intro i
    simpa [snoc] using h.2 i.castSucc_lt_last
  rintro ⟨hx,ht,hl⟩
  constructor
  · intro i _
    cases i using Fin.lastCases with
    | last => simpa [snoc] using ht
    | cast i => simpa [snoc] using hx.1 i (Set.mem_univ _)
  intro i j hij
  cases i using Fin.lastCases with
  | last => exact (hij.not_ge (Fin.le_last _)).elim
  | cast i =>
    cases j using Fin.lastCases with
    | last => simpa [snoc] using hl i
    | cast j => simpa [snoc] using hx.2 (show i < j by simpa using hij)

theorem latest_snoc (hx : snoc x t ∈ simplex T (q + 1)) :
    latest (snoc x t) y ↔ ∀ j, y j < t := by
  constructor
  · rintro ⟨i,hi⟩ j
    have h := (hi j).trans_le (hx.2.monotone (Fin.le_last _))
    simpa [snoc] using h
  intro h
  exact ⟨Fin.last _,fun j => by simpa [snoc] using h j⟩

theorem swap_latest (T : ℝ) (x : Times q) (y : Times p) (t : ℝ) :
    (snoc x t,y) ∈ leading T (q+1) p ↔ (x,snoc y t) ∈ trailing T q (p+1) := by
  constructor
  · rintro ⟨⟨hx,hy⟩,hl⟩
    obtain ⟨hx',ht,hx''⟩ := simplex_snoc.mp hx
    have hs := simplex_snoc.mpr ⟨hy,ht,(latest_snoc hx).mp hl⟩
    exact ⟨⟨hx',hs⟩,(latest_snoc hs).mpr hx''⟩
  rintro ⟨⟨hx,hy⟩,hl⟩
  obtain ⟨hy',ht,hy''⟩ := simplex_snoc.mp hy
  have hs := simplex_snoc.mpr ⟨hx,ht,(latest_snoc hy).mp hl⟩
  exact ⟨⟨hs,hy'⟩,(latest_snoc hs).mpr hy''⟩


end LastTime
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
