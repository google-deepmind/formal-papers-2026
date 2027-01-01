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

public import Papers.quantum_learning_and_measurement.StopBridgePair
public import Papers.quantum_learning_and_measurement.StopTailBounds
public import Papers.quantum_learning_and_measurement.StopHullGrouped

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}

/-- Fields of `Choices` for the companion construction: `set`, `active`, `positive`. -/
structure Choices where
  /-- `Choices.set` has type `Finset ℕ`. -/
  set : Finset ℕ
  /-- `Choices.active` has type `set.Nonempty`. -/
  active : set.Nonempty
  /-- `Choices.positive` has type `∀ i ∈ set, 0 < i`. -/
  positive : ∀ i ∈ set, 0 < i

/-- Fields of `Weights` for the companion construction: `nonneg`, `mass`. -/
structure Weights (D : Finset ℕ) (q : ℕ → ℝ) : Prop where
  /-- `Weights.nonneg` has type `∀ i ∈ D, 0 ≤ q i`. -/
  nonneg : ∀ i ∈ D, 0 ≤ q i
  /-- `Weights.mass` has type `∑ i ∈ D, q i = 1`. -/
  mass : ∑ i ∈ D, q i = 1

/-- `reach` is given by `∑ i ∈ D, if j < i then q i else 0`. -/
def reach (D : Finset ℕ) (q : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ D, if j < i then q i else 0

/-- `spanSum` is given by `∑ j ∈ range L, Real.sqrt (x j)`. -/
def spanSum (L : ℕ) (x : ℕ → ℝ) := ∑ j ∈ range L, Real.sqrt (x j)

/-- `reward` is given by `spanSum L (reach D q) ^ 2`. -/
def reward (L : ℕ) (D : Finset ℕ) (q : ℕ → ℝ) := spanSum L (reach D q) ^ 2

lemma reach_zero {D : Finset ℕ} (h : ∀ i ∈ D, i ≤ L) (q : ℕ → ℝ) (hj : L ≤ j) :
    reach D q j = 0 := by
  exact sum_eq_zero fun i hi => ite_eq_right (not_lt.mpr ((h i hi).trans hj))

lemma reward_extend {D : Finset ℕ} (h : ∀ i ∈ D, i ≤ L) (q : ℕ → ℝ) (hn : L ≤ n) :
    reward n D q = reward L D q := by
  have he : spanSum L (reach D q) = spanSum n (reach D q) :=
    sum_subset (range_mono hn) fun i _ hi => by
      rw [reach_zero h q (le_of_not_gt (mt mem_range.mpr hi)),Real.sqrt_zero]
  rw [reward,reward,he]

namespace Choices

variable (d : Choices)

/-- Abbreviation for `d.set.card`. -/
abbrev count := d.set.card
theorem pos : 0 < d.count := card_pos.mpr d.active
/-- `last` is given by `d.set.max' d.active`. -/
def last := d.set.max' d.active
/-- `order` is given by `d.set.orderIsoOfFin rfl`. -/
def order : Fin d.count ≃o ↥d.set := d.set.orderIsoOfFin rfl
/-- `atIndex` is given by `d.order i`. -/
def atIndex (i : Fin d.count) : ℕ := d.order i

lemma mem (i : Fin d.count) : d.atIndex i ∈ d.set := (d.order i).property
lemma last_mem : d.last ∈ d.set := max'_mem _ _
lemma le_last (hi : i ∈ d.set) : i ≤ d.last := le_max' _ _ hi

/-- `point` is given by `if hj : j < d.count then d.atIndex ⟨j,hj⟩ else 0`. -/
def point (j : ℕ) := if hj : j < d.count then d.atIndex ⟨j,hj⟩ else 0

lemma point_at (i : Fin d.count) : d.point i = d.atIndex i := by
  simp [point,i.isLt]

lemma sum_eq (f : ℕ → ℝ) : (∑ i : Fin d.count, f (d.atIndex i)) = ∑ i ∈ d.set, f i :=
  (d.order.toEquiv.sum_comp (fun v => f v.val)).trans (sum_coe_sort d.set f)

lemma enumerate (f : ℕ → ℝ) :
    (∑ j ∈ range d.count, f (d.point j)) = ∑ i ∈ d.set, f i := by
  rw [← Fin.sum_univ_eq_sum_range,← d.sum_eq]
  simp only [point_at]

/-- `grid` in the companion construction. -/
def grid : Grid d.count where
  b := fun j => if j = 0 then 0 else d.point (j-1)
  origin := rfl
  step := by
    intro j hj
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,show d.point j = d.atIndex ⟨j,
        hj⟩ from d.point_at ⟨j,hj⟩]
    cases j with
    | zero => exact d.positive _ (d.mem _)
    | succ j =>
      have hk : j < d.count := by omega
      rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,point,dite_eq_left hk]
      exact d.order.strictMono (show (⟨j,hk⟩ : Fin d.count) < ⟨j+1,hj⟩ from Nat.lt_succ_self _)

lemma endpoint (j : ℕ) : d.grid.b (j+1) = d.point j := by simp [grid]

lemma grid_last : d.grid.b d.count = d.last := by
  have hp := d.pos
  simp only [grid,ite_eq_right hp.ne',point,dite_eq_left (by omega : d.count - 1 < d.count)]
  exact Finset.orderEmbOfFin_last rfl hp

/-- `load` is given by `q (d.point j)`. -/
def load (q : ℕ → ℝ) (j : ℕ) := q (d.point j)
/-- `unload` is given by `if hi : i ∈ d.set then p (d.order.symm ⟨i,hi⟩) else 0`. -/
def unload (p : ℕ → ℝ) (i : ℕ) :=
  if hi : i ∈ d.set then p (d.order.symm ⟨i,hi⟩) else 0

lemma inverse (p : ℕ → ℝ) (i : Fin d.count) : d.unload p (d.atIndex i) = p i := by
  rw [unload,dite_eq_left (d.mem i)]
  exact congrArg (fun v : Fin d.count => p v) (d.order.symm_apply_apply i)

lemma load_law {q : ℕ → ℝ} (hq : Weights d.set q) : IsLaw d.count (d.load q) := by
  refine ⟨fun j hj => ?_,(d.enumerate q).trans hq.mass⟩
  rw [load,point,dite_eq_left hj]
  exact hq.nonneg _ (d.mem _)

lemma unload_law {p : ℕ → ℝ} (hp : IsLaw d.count p) : Weights d.set (d.unload p) := by
  constructor
  · intro i hi
    rw [unload,dite_eq_left hi]
    exact hp.nonneg _ (Fin.isLt _)
  rw [← d.sum_eq]
  simp_rw [inverse]
  rw [Fin.sum_univ_eq_sum_range,hp.mass]

end Choices

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
