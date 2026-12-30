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

public import Papers.quantum_learning_and_measurement.LearnBridgeBandTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The first dyadic scale meeting the requested design tolerance
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Bands

variable {j J K : ℕ} {σ B A L ε δ C : ℝ} {S : Finset ℤ}
  {P Q : Spectrum ι M}

/-- Fields of `Design` for the first dyadic scale meeting the requested design tolerance:
`positive`, `upper`, `accuracy`, `small`, `reach`, `first`. -/
structure Design (σ δ : ℝ) (J : ℕ) : Prop where
  /-- `Design.positive` has type `0 < σ`. -/
  positive : 0 < σ
  /-- `Design.upper` has type `σ ≤ 1`. -/
  upper : σ ≤ 1
  /-- `Design.accuracy` has type `0 < δ`. -/
  accuracy : 0 < δ
  /-- `Design.small` has type `δ ≤ 1`. -/
  small : δ ≤ 1
  /-- `Design.reach` has type `1 ≤ δ * dyad J σ`. -/
  reach : 1 ≤ δ * dyad J σ
  /-- `Design.first` has type `∀ j < J, δ * dyad j σ < 1`. -/
  first : ∀ j < J, δ * dyad j σ < 1

/-- `extent` is given by `δ^(-(σ⁻¹))`. -/
def extent (σ δ : ℝ) := δ^(-(σ⁻¹))

theorem extent_reach (hs : 0 < σ) (hd : 0 < δ) :
    extent σ δ ≤ size j ↔ 1 ≤ δ * dyad j σ := by
  have hh : extent σ δ = (1/δ)^(σ⁻¹) := by
    rw [extent,Real.rpow_neg hd.le,one_div,Real.inv_rpow hd.le]
  rw [hh,← Real.rpow_le_rpow_iff (by positivity) (size_pos j).le hs,
    Real.rpow_inv_rpow (by positivity) hs.ne',div_le_iff₀ hd,mul_comm]
  rfl

theorem design_exists (hs : 0 < σ) (hs' : σ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ J, Design σ δ J := by
  have he : ∃ j, 1 ≤ δ * dyad j σ := by
    obtain ⟨j,hj⟩ := exists_nat_gt (extent σ δ)
    refine ⟨j,(extent_reach hs hd).mp (hj.le.trans ?_)⟩
    unfold size
    exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  exact ⟨Nat.find he,hs,hs',hd,hd',Nat.find_spec he,
    fun _ hj => lt_of_not_ge (Nat.find_min he hj)⟩

theorem Design.extent_le (h : Design σ δ J) : extent σ δ ≤ size J :=
  (extent_reach h.positive h.accuracy).mpr h.reach

theorem Design.max_size (h : Design σ δ J) : size J ≤ 2 * extent σ δ := by
  have hs := h.positive
  have hd := h.accuracy
  cases J with
  | zero =>
    rw [size_zero]
    have h₁ : 1 ≤ extent σ δ := by
      rw [extent,Real.rpow_neg hd.le,← Real.inv_rpow hd.le]
      exact Real.one_le_rpow (one_le_inv₀ hd |>.mpr h.small) (by positivity)
    linarith
  | succ j =>
    have hh : size j < extent σ δ :=
      lt_of_not_ge (fun hu => (h.first j (Nat.lt_succ_self _)).not_ge
        ((extent_reach hs hd).mp hu))
    rw [size_succ]
    linarith

theorem Design.at_level (h : Design σ δ J) (hj : j ≤ J) :
    size j ≤ δ * size J * dyad j σ := by
  refine (le_mul_of_one_le_right (size_pos j).le h.reach).trans ?_
  have hh := mul_le_mul_of_nonneg_left (dyad_ratio hj h.upper) h.accuracy.le
  linarith

theorem Design.tail (h : Design σ δ J) : 1 / dyad J σ ≤ δ :=
  (div_le_iff₀ (dyad_pos _ _)).mpr h.reach

/-- `price` is given by `max (1/δ^2) (δ^(-(1+1/s)))`. -/
def price (s δ : ℝ) := max (1/δ^2) (δ^(-(1+1/s)))

theorem price_pos (s : ℝ) (hd : 0 < δ) : 0 < price s δ :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem extent_price (hd : 0 < δ) (s : ℝ) : extent (order s) δ / δ ≤ price s δ := by
  rcases le_total s 1 with hs | hs
  · rw [order,min_eq_left hs,extent,← Real.rpow_sub_one hd.ne',
      show -(s⁻¹)-1 = -(1+1/s) by ring]
    exact le_max_right _ _
  rw [order,min_eq_right hs,extent,inv_one,Real.rpow_neg hd.le,Real.rpow_one]
  exact le_trans (le_of_eq (by field_simp : δ⁻¹/δ = 1/δ^2)) (le_max_left _ _)

theorem Design.total_price (h : Design (order s) δ J) :
    size J / δ ≤ 2 * price s δ := by
  refine (div_le_div_of_nonneg_right h.max_size h.accuracy.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (extent_price h.accuracy s) zero_le_two


end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
