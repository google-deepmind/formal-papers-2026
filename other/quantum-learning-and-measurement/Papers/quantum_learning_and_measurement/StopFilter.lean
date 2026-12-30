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

public import Papers.quantum_learning_and_measurement.StopTailSharp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical ordered filter for a finite stopping law

Index j is the zero-based call index, so the corresponding duration
is j + 1.  The record remembers each possible early ending and the two
signs of the final measurement.  State coordinates are the unnormalized
real amplitudes on the continuing branch.  No conditioning or division
by its actual, parameter-dependent probability occurs in the recurrence.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopFilter

open StopTail

variable {n t j : ℕ} {q : ℕ → ℝ}

/-- The last call with positive nominal survival, before any trailing zeros. -/
structure Last (n : ℕ) (q : ℕ → ℝ) (t : ℕ) : Prop where
  /-- `Last.law` has type `IsLaw n q`. -/
  law : IsLaw n q
  /-- `Last.lt` has type `t < n`. -/
  lt : t < n
  /-- `Last.pos` has type `0 < tail n q t`. -/
  pos : 0 < tail n q t
  /-- `Last.vanish` has type `∀ j, t < j → tail n q j = 0`. -/
  vanish : ∀ j, t < j → tail n q j = 0

theorem exists_last (hq : IsLaw n q) : ∃ t, Last n q t := by
  let s := (range n).filter (fun i => 0 < tail n q i)
  have hs : s.Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr hq.pos, hq.tail_zero.symm ▸ zero_lt_one⟩⟩
  obtain ⟨ht, hp⟩ := mem_filter.mp (s.max'_mem hs)
  refine ⟨s.max' hs, hq, mem_range.mp ht, hp, ?_⟩
  intro j hj
  by_cases h : j < n
  · refine le_antisymm (le_of_not_gt ?_) (hq.tail_nonneg j)
    intro hpos
    exact hj.not_ge (s.le_max' j (mem_filter.mpr ⟨mem_range.mpr h, hpos⟩))
  · simp [tail, Ico_eq_empty_of_le (le_of_not_gt h)]

theorem tail_anti (hq : IsLaw n q) : Antitone (tail n q) :=
  fun _ _ hij => sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hij le_rfl)
    fun k hk _ => hq.nonneg k (mem_Ico.mp hk).2

theorem Last.reached (h : Last n q t) (hj : j ≤ t) : 0 < tail n q j :=
  h.pos.trans_le (tail_anti h.law hj)

theorem Last.final_mass (h : Last n q t) : q t = tail n q t := by
  rw [← tail_diff q h.lt, h.vanish _ (Nat.lt_succ_self t), sub_zero]

theorem Last.zero_mass (h : Last n q t) (hj : t < j) (hjn : j < n) : q j = 0 := by
  rw [← tail_diff q hjn, h.vanish _ hj, h.vanish _ (by omega), sub_self]

/-- Abbreviation for `ℝ × ℝ`. -/
abbrev State := ℝ × ℝ

/-- `mass` is given by `v.1 ^ 2 + v.2 ^ 2`. -/
def mass (v : State) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- A phase call in the basis of the nominal ray and its tangent. -/
def rotate (θ : ℝ) (v : State) : State :=
  (Real.cos (2⁻¹ * θ) * v.1 - Real.sin (2⁻¹ * θ) * v.2,
   Real.sin (2⁻¹ * θ) * v.1 + Real.cos (2⁻¹ * θ) * v.2)

theorem rotate_mass (θ : ℝ) (v : State) : mass (rotate θ v) = mass v := by
  calc
    _ = (Real.sin (2⁻¹ * θ) ^ 2 + Real.cos (2⁻¹ * θ) ^ 2) * mass v := by
      unfold mass rotate
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- The diagonal Kraus operators K and B act on unnormalized amplitudes. -/
def keep (p : ℕ → ℝ) (j : ℕ) (v : State) : State := (√(p (j + 1) / p j) * v.1, v.2)

/-- `stop` is given by `(√(1 - p (j + 1) / p j) * v.1, 0)`. -/
def stop (p : ℕ → ℝ) (j : ℕ) (v : State) : State := (√(1 - p (j + 1) / p j) * v.1, 0)

theorem ratio_mem (h : Last n q t) (hj : j ≤ t) :
    0 ≤ tail n q (j + 1) / tail n q j ∧ tail n q (j + 1) / tail n q j ≤ 1 :=
  ⟨div_nonneg (h.law.tail_nonneg _) (h.reached hj).le,
    (div_le_one (h.reached hj)).mpr (tail_anti h.law (Nat.le_succ j))⟩

theorem filter_mass (h : Last n q t) (hj : j ≤ t) (v : State) :
    mass (stop (tail n q) j v) + mass (keep (tail n q) j v) = mass v := by
  obtain ⟨h₀, h₁⟩ := ratio_mem h hj
  simp only [mass, stop, keep, mul_pow, Real.sq_sqrt h₀, Real.sq_sqrt (sub_nonneg.mpr h₁)]
  ring

/-- `sign` is given by `if b then 1 else -1`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Squared overlap with either normalized sign vector. -/
def readout (b : Bool) (v : State) : ℝ := 2⁻¹ * (v.1 + sign b * v.2) ^ 2

theorem readout_mass (v : State) : readout true v + readout false v = mass v := by
  simp only [readout, mass, sign, Bool.false_eq_true, ↓reduceIte]
  ring

variable {E : Type*} (p : ℕ → ℝ) (φ : ℕ → E → ℝ)

/-- Continuing state just before call j.  The filter follows its rotation. -/
def arrive : ℕ → E → State
  | 0, _ => (1, 0)
  | j + 1, x => keep p j (rotate (φ j x) (arrive j x))

/-- `outgoing` is given by `rotate (φ j x) (arrive p φ j x)`. -/
def outgoing (j : ℕ) (x : E) : State := rotate (φ j x) (arrive p φ j x)

/-- `early` is given by `mass (stop p j (outgoing p φ j x))`. -/
def early (j : ℕ) (x : E) : ℝ := mass (stop p j (outgoing p φ j x))

/-- `terminal` is given by `readout b (outgoing p φ t x)`. -/
def terminal (t : ℕ) (b : Bool) (x : E) : ℝ := readout b (outgoing p φ t x)

/-- The first summand indexes the t earlier durations. -/
abbrev Record (t : ℕ) := Fin t ⊕ Bool

/-- `index` in physical ordered filter for a finite stopping law. -/
def index : Record t → ℕ
  | .inl i => i.val
  | .inr _ => t

/-- `law` in physical ordered filter for a finite stopping law. -/
def law (t : ℕ) : Record t → E → ℝ
  | .inl i => early p φ i.val
  | .inr b => terminal p φ t b

theorem nonneg (t : ℕ) (r : Record t) (x : E) : 0 ≤ law p φ t r x := by
  cases r with
  | inl i => exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  | inr b => exact mul_nonneg (by norm_num) (sq_nonneg _)

theorem early_mass (h : Last n q t) (hj : j < t) (x : E) :
    early (tail n q) φ j x =
      mass (arrive (tail n q) φ j x) - mass (arrive (tail n q) φ (j + 1) x) := by
  apply eq_sub_iff_add_eq.mpr
  exact (filter_mass h hj.le (outgoing (tail n q) φ j x)).trans (rotate_mass _ _)

theorem prefix_mass (h : Last n q t) (hj : j ≤ t) (x : E) :
    (∑ k ∈ range j, early (tail n q) φ k x) + mass (arrive (tail n q) φ j x) = 1 := by
  have he : (∑ k ∈ range j, early (tail n q) φ k x) =
      mass (arrive (tail n q) φ 0 x) - mass (arrive (tail n q) φ j x) := by
    rw [← sum_range_sub' (fun k => mass (arrive (tail n q) φ k x)) j]
    exact sum_congr rfl fun k hk => early_mass φ h ((mem_range.mp hk).trans_le hj) x
  rw [he, sub_add_cancel]
  norm_num [arrive, mass]

/-- Normalization at every parameter, with arbitrary independent phase functions. -/
theorem normalized (h : Last n q t) (x : E) :
    ∑ r, law (tail n q) φ t r x = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  change (∑ i : Fin t, early (tail n q) φ i.val x) +
    (readout true (outgoing (tail n q) φ t x) + readout false (outgoing (tail n q) φ t x)) = 1
  rw [Fin.sum_univ_eq_sum_range (fun i => early (tail n q) φ i x), readout_mass,
    outgoing, rotate_mass]
  exact prefix_mass φ h le_rfl x


end QuantumLearning.StopFilter
end

end Papers.quantum_learning_and_measurement
