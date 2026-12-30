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

public import Papers.quantum_learning_and_measurement.LearnBridgeSurveyCap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform probability bound for the hard-capped protocol
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout


open Calibration ProductTest Samples Bands Tuning

variable {G σ δ C r : ℝ} {J : ℕ} [Nonempty ι]
  (T : Tuning M G) (P : Spectrum ι M)

namespace Plan
variable (U : Plan)
variable {β ε : ℝ} {N : ℕ}

open scoped Classical in
/-- `failure` is given by `if p then 0 else 1`. -/
def failure (p : Prop) : ℝ := if p then 0 else 1

open scoped Classical in
/-- `inflate` is given by `1 + c + 2*c/β`. -/
def inflate (β c : ℝ) := 1 + c + 2*c/β

open scoped Classical in
theorem inflate_pos (hb : 0 < β) (hc : 0 ≤ C) : 0 < inflate β C := by
  unfold inflate
  positivity

open scoped Classical in
theorem inflate_le (hb : 0 < β) (hc : 0 ≤ C) : C ≤ inflate β C := by
  exact le_trans (le_add_of_nonneg_left zero_le_one)
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*C/β))

open scoped Classical in
theorem tail_factor (hb : 0 < β) (hc : 0 ≤ C) (ha : 0 < x) :
    C * x / (inflate β C * x) ≤ β/2 := by
  rw [mul_div_mul_right _ _ ha.ne',div_le_iff₀ (inflate_pos hb hc)]
  refine le_trans (b := β/2 * (2*C/β)) (le_of_eq (by field_simp)) ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

open scoped Classical in
theorem markov_two {Y : Type} [Fintype Y] (L : Law Y)
    {f g : Y → ℝ} {p : Y → Prop} {A B : ℝ}
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) (ha : 0 < A) (hb : 0 < B)
    (h : ∀ y, f y ≤ A → g y ≤ B → p y) :
    L.avg (fun y => failure (p y)) ≤ L.avg f / A + L.avg g / B := by
  have hh (y : Y) : failure (p y) ≤ f y/A + g y/B := by
    have hf' := div_nonneg (hf y) ha.le
    have hg' := div_nonneg (hg y) hb.le
    unfold failure
    split
    · exact add_nonneg hf' hg'
    rename_i h'
    by_cases h₁ : f y ≤ A
    · have h₂ : B < g y := lt_of_not_ge fun h₂ => h' (h y h₁ h₂)
      exact ((one_le_div hb).mpr h₂.le).trans (le_add_of_nonneg_left hf')
    exact ((one_le_div ha).mpr (le_of_not_ge h₁)).trans (le_add_of_nonneg_right hg')
  refine (L.mono hh).trans_eq ?_
  simp only [div_eq_mul_inv,Law.add,Law.right]

open scoped Classical in
/-- `costFactor` is given by `inflate β (costConstant T ι)`. -/
def costFactor (ι : Type) [Fintype ι] (β : ℝ) := inflate β (costConstant T ι)

open scoped Classical in
/-- `lossFactor` is given by `inflate β (errorConstant T ι s)`. -/
def lossFactor (ι : Type) [Fintype ι] (s β : ℝ) :=
  inflate β (errorConstant T ι s)

open scoped Classical in
theorem enough (hM : 0 ≤ M) (hs : 0 < s) (hb : 0 < β)
    (hd : Design (order s) δ J) (hn : costFactor T ι β * price s δ ≤ N) :
    (dyadic (order s) δ J).prepaid ≤ N := by
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (prepaid_bound (ι := ι) T hM hs hd).trans
    ((mul_le_mul_of_nonneg_right (inflate_le hb (costConstant_pos T ι hM).le)
      (price_pos s hd.accuracy).le).trans hn)

open scoped Classical in
theorem reliable (hM : 0 ≤ M) (hs : 0 < s) (hb : 0 < β)
    (hd : Design (order s) δ J) (hn : costFactor T ι β * price s δ ≤ N)
    (h : Moment P s) :
    let V := dyadic (order s) δ J
    let C := lossFactor T ι s β
    (V.capped T P N).avg (fun w => failure
      (metric G P (V.read T hM s (C * δ^4) w).val ≤ Table.charge M G s C * δ)) ≤ β := by
  intro V C
  have hc := (costConstant_pos T ι hM).le
  have he := errorConstant_nonneg T ι s hM
  have hp := price_pos s hd.accuracy
  have hC : 0 < C := inflate_pos hb he
  have h₄ := pow_pos hd.accuracy 4
  rw [capped_avg]
  refine (markov_two _ (f := fun w => (V.amount w : ℝ)) (g := V.loss T P)
    (fun _ => Nat.cast_nonneg _) (V.loss_nonneg T P)
    (mul_pos (inflate_pos hb hc) hp) (mul_pos hC h₄) ?_).trans ?_
  · intro w hw hl
    rw [V.read_stop T hM s _ _ (Nat.cast_le.mp (hw.trans hn))]
    exact Table.accuracy (V.table T w) G hM h hs hd hC.le hl
  obtain ⟨h₁,h₂⟩ := means T P hs hd h
  exact (add_le_add
    ((div_le_div_of_nonneg_right h₁ (mul_pos (inflate_pos hb hc) hp).le).trans
      (tail_factor hb hc hp))
    ((div_le_div_of_nonneg_right h₂ (mul_pos hC h₄).le).trans
      (tail_factor hb he h₄))).trans_eq (add_halves _)


end Plan
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
