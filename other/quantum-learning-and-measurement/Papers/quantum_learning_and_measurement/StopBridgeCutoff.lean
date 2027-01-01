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

public import Papers.quantum_learning_and_measurement.StopBridgeTailRoot

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

/-- `mean` is given by `tail x j / (k-j:ℕ)`. -/
def mean (x : Profile p) (k j : ℕ) := tail x j / (k-j:ℕ)

variable {x : Profile p} {k j : ℕ}

theorem mean_mul (x : Profile p) (h : j < k) :
    ((k-j:ℕ):ℝ) * mean x k j = tail x j := by
  have : 0 < k-j := by omega
  rw [mean,mul_div_cancel₀ _ (by positivity)]

theorem mean_step (x : Profile p) (hj : j < p) (h : j + 1 < k) :
    mean x k (j+1) < mean x k j ↔ mean x k j < x ⟨j,hj⟩ := by
  have h₁ := mean_mul x h
  have h₂ := mean_mul x (show j < k by omega)
  rw [tail_cons x hj,show k-j = k-(j+1)+1 by omega,Nat.cast_add,Nat.cast_one] at h₂
  rw [← mul_lt_mul_iff_right₀ (show 0 < ((k-(j+1):ℕ):ℝ) by
      exact_mod_cast (show 0 < k-(j+1) by omega))]
  constructor <;> intro hh <;> linarith only [h₁,h₂,hh]

theorem mean_step_le (x : Profile p) (hj : j < p) (h : j + 1 < k) :
    mean x k (j+1) ≤ mean x k j ↔ mean x k j ≤ x ⟨j,hj⟩ := by
  have h₁ := mean_mul x h
  have h₂ := mean_mul x (show j < k by omega)
  rw [tail_cons x hj,show k-j = k-(j+1)+1 by omega,Nat.cast_add,Nat.cast_one] at h₂
  rw [← mul_le_mul_iff_right₀ (show 0 < ((k-(j+1):ℕ):ℝ) by
      exact_mod_cast (show 0 < k-(j+1) by omega))]
  constructor <;> intro hh <;> linarith only [h₁,h₂,hh]

theorem Supported.mass (hs : Supported x k) (hx : Sorted x)
    (hk : k ≤ p) (i : Fin p) (hi : i.val < k) :
    tail x i.val ≤ ((k-i.val:ℕ):ℝ) * x i := by
  suffices ∀ j ≤ k, i.val ≤ j → tail x j ≤ ((k-j:ℕ):ℝ) * x i from this _ hi.le le_rfl
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => simp [hs.tail_zero le_rfl]
  | of_succ j hj ih =>
    intro hl
    have hb := hx.ordered (show i ≤ ⟨j,hj.trans_le hk⟩ from hl)
    rw [tail_cons x (hj.trans_le hk),show k-j = k-(j+1)+1 by omega,
      Nat.cast_add,Nat.cast_one]
    linarith only [hb,ih (by omega)]

theorem Supported.average (hs : Supported x k) (hx : Sorted x) (hk : k ≤ p)
    {l : ℕ} (hl : l ≤ j) (hj : j < k) : mean x k j ≤ mean x k l := by
  induction j, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    have hj' : j < k := by omega
    have h₁ := hs.mass hx hk ⟨j,hj'.trans_le hk⟩ hj'
    refine le_trans ((mean_step_le x (hj'.trans_le hk) hj).mpr ?_) (ih hj')
    rw [← mul_le_mul_iff_right₀ (show 0 < ((k-j:ℕ):ℝ) by
      exact_mod_cast (show 0 < k-j by omega)),mean_mul x hj']
    exact h₁

/-- Fields of `Cutoff` for the companion construction: `index`, `inside`, `capacity`, `small`,
`first`. -/
structure Cutoff (x : Profile p) (k : ℕ) where
  /-- `Cutoff.index` has type `ℕ`. -/
  index : ℕ
  /-- `Cutoff.inside` has type `index < k`. -/
  inside : index < k
  /-- `Cutoff.capacity` has type `k ≤ p`. -/
  capacity : k ≤ p
  /-- `Cutoff.small` has type `x ⟨index,inside.trans_le capacity⟩ ≤ mean x k index`. -/
  small : x ⟨index,inside.trans_le capacity⟩ ≤ mean x k index
  /-- `Cutoff.first` has type `∀ i : Fin p, i.val < index → mean x k i.val < x i`. -/
  first : ∀ i : Fin p, i.val < index → mean x k i.val < x i

theorem cutoff_exists (hx : Sorted x) (h : 0 < k) (hk : k ≤ p) :
    Nonempty (Cutoff x k) := by
  classical
  let P := fun j : ℕ => ∃ hj : j < k, x ⟨j,hj.trans_le hk⟩ ≤ mean x k j
  have he : ∃ j, P j := by
    refine ⟨k-1,by omega,?_⟩
    rw [mean,show k-(k-1) = 1 by omega,Nat.cast_one,div_one,
      tail_cons x (show k-1 < p by omega)]
    exact le_add_of_nonneg_right (tail_nonneg hx.nonneg _)
  obtain ⟨hj,ha⟩ := Nat.find_spec he
  refine ⟨⟨Nat.find he,hj,hk,ha,?_⟩⟩
  intro i hi
  exact lt_of_not_ge (fun hb => Nat.find_min he hi ⟨hi.trans hj,hb⟩)

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
