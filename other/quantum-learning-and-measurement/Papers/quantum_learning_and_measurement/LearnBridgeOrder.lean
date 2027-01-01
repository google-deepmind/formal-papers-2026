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

public import Papers.quantum_learning_and_measurement.LearnBridgeDyadic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Restricting the dyadic estimate to either list of ordered times
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control.Mesh

variable {n m k : ℕ} {T h : ℝ}

/-- Abbreviation for `Fin n → Fin n → Prop`. -/
abbrev Relations (n : ℕ) := Fin n → Fin n → Prop

/-- `Ordered` is given by `∀ i j, R i j → x i < x j`. -/
def Ordered (R : Relations n) {β : Type*} [LT β] (x : Fin n → β) :=
  ∀ i j, R i j → x i < x j

/-- `allowed` is given by `{x | Ordered R x}`. -/
def allowed (R : Relations n) : Set (Fin n → ℝ) := {x | Ordered R x}

theorem allowed_measurable (R : Relations n) : MeasurableSet (allowed R) := by
  unfold allowed Ordered
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem order_box (hT : 0 < T) {r : Cells n m} (hr : Function.Injective r)
    {x : Fin n → ℝ} (hx : x ∈ box T r) (R : Relations n) :
    x ∈ allowed R ↔ Ordered R r := by
  have hh := mem_box.mp hx
  constructor
  · intro h i j hij
    have hl := h i j hij
    rcases lt_trichotomy (r i) (r j) with ht | he | ht
    · exact ht
    · exact False.elim (hl.ne (congrArg x (hr he)))
    exact False.elim ((not_lt_of_ge hl.le) (cells_ordered hT ht (hh _) (hh _)))
  · exact fun h i j hij => cells_ordered hT (h i j hij) (hh i) (hh j)

/-- `restricted` is given by `(allowed R).indicator F`. -/
def restricted (R : Relations n) (F : (Fin n → ℝ) → ℝ) :=
  (allowed R).indicator F

theorem restricted_measurable (R : Relations n) {F : (Fin n → ℝ) → ℝ} (hf : Measurable F) :
    Measurable (restricted R F) := hf.indicator (allowed_measurable R)

theorem restricted_nonneg (R : Relations n) {F : (Fin n → ℝ) → ℝ} (hf : ∀ x, 0 ≤ F x)
    (x) : 0 ≤ restricted R F x := Set.indicator_nonneg (fun _ _ => hf _) x

theorem restricted_le (R : Relations n) {F : (Fin n → ℝ) → ℝ} {U : ℝ}
    (hf : ∀ x, F x ≤ U) (hu : 0 ≤ U) (x) : restricted R F x ≤ U := by
  by_cases h : x ∈ allowed R
  · rw [restricted, Set.indicator_of_mem h]
    exact hf _
  rw [restricted, Set.indicator_of_notMem h]
  exact hu

theorem restrict_mass (hT : 0 < T) {r : Cells n m} (hr : Function.Injective r)
    {R : Relations n} {F : (Fin n → ℝ) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : Ordered R r → mass T F m r ≤ c) :
    mass T (restricted R F) m r ≤ c := by
  by_cases hR : Ordered R r
  · refine le_trans (le_of_eq ?_) (h hR)
    exact setIntegral_congr_fun (box_measurable _ _)
      (fun x hx => Set.indicator_of_mem ((order_box hT hr hx R).mpr hR) F)
  have hz : mass T (restricted R F) m r = ∫ _x in box T r, (0 : ℝ) :=
    setIntegral_congr_fun (box_measurable _ _)
      (fun x hx => Set.indicator_of_notMem (mt (order_box hT hr hx R).mp hR) F)
  rw [hz, integral_zero]
  exact hc


end QuantumLearning.Control.Mesh
end

end Papers.quantum_learning_and_measurement
