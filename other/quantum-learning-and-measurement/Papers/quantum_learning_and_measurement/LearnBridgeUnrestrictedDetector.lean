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

public import Papers.quantum_learning_and_measurement.LearnBridgeDetectorRate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Unlimited feedback and the elementary form of the detector cost
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick

open Wick.Readout
variable {i : ι} {z z' : Line}
variable {J : ℕ} {T : Tuning M G} {c : ℝ}

namespace Visible
open Packing

open scoped Classical in
/-- `freePrice` is given by `1/ε^2 + extent s ε / ε * (1 + 1 / Real.log (1+ε/ρ))`. -/
def freePrice (s ε ρ : ℝ) :=
  1/ε^2 + extent s ε / ε * (1 + 1 / Real.log (1+ε/ρ))

open scoped Classical in
/-- `fullPrice` is given by `1/ε^2 + extent s ε / ε + ρ * (extent s ε / ε^2)`. -/
def fullPrice (s ε ρ : ℝ) :=
  1/ε^2 + extent s ε / ε + ρ * (extent s ε / ε^2)

open scoped Classical in
theorem fullPrice_eq {ρ : ℝ} (s : ℝ) (he : 0 < ε) :
    fullPrice s ε ρ = ε^(-(2:ℝ)) + ε^(-(1+1/s)) + ρ * ε^(-(2+1/s)) := by
  have h₁ : extent s ε / ε = ε^(-(1+1/s)) := by
    rw [extent,← Real.rpow_sub_one he.ne']; ring_nf
  have h₂ : extent s ε / ε^2 = ε^(-(2+1/s)) := by
    rw [sq,← div_div,h₁,← Real.rpow_sub_one he.ne']; ring_nf
  rw [fullPrice,h₁,h₂,Real.rpow_neg he.le 2,Real.rpow_two,one_div]

open scoped Classical in
theorem reciprocal {ρ : ℝ} (hr : 0 ≤ ρ) (he : 0 < ε) :
    ρ/ε ≤ 1 / Real.log (1+ε/ρ) ∧ 1 / Real.log (1+ε/ρ) ≤ 1 + ρ/ε := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hx := div_pos he hr
  have hq := Real.log_pos (lt_add_of_pos_right (1:ℝ) hx)
  constructor
  · refine le_trans (b := 1/(ε/ρ)) ?_ (one_div_le_one_div_of_le hq (Info.log_upper hx.le))
    rw [one_div,inv_div]
  refine (one_div_le_one_div_of_le (by positivity) (Info.log_lower hx.le)).trans_eq ?_
  field_simp
  ring

open scoped Classical in
theorem full_free {ρ : ℝ} (s : ℝ) (hr : 0 ≤ ρ) (he : 0 < ε) :
    fullPrice s ε ρ ≤ freePrice s ε ρ ∧ freePrice s ε ρ ≤ 2*fullPrice s ε ρ := by
  have hw : 0 < extent s ε := by unfold extent; positivity
  have h := reciprocal hr he
  have hl := mul_le_mul_of_nonneg_left h.1 (div_pos hw he).le
  have hu := mul_le_mul_of_nonneg_left h.2 (div_pos hw he).le
  have heq : extent s ε / ε * (ρ/ε) = ρ * (extent s ε / ε^2) := by field_simp
  rw [heq] at hl
  rw [mul_add,heq] at hu
  unfold freePrice fullPrice
  constructor
  · linarith
  linarith [show 0 ≤ 1/ε^2 + ρ * (extent s ε / ε^2) by positivity]

open scoped Classical in
theorem free_finite {ρ : ℝ} (hs : 0 < s) (hr : 0 ≤ ρ) (he : 0 < ε) (he' : ε ≤ 1)
    (j : ℕ) : freePrice s ε ρ ≤ darkPrice s ε ρ j := by
  have hw := extent_one hs he he'
  have hb : 0 ≤ fixedBonus s (extent s ε) j := by
    unfold fixedBonus
    split
    · exact Real.log_nonneg hw
    exact le_rfl
  exact add_le_add (div_le_div_of_nonneg_right (le_add_of_nonneg_right hb) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (depth_one j hw)
        (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg he.le hr))))) (by positivity))

open scoped Classical in
theorem free_attained (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ j : ℕ, 2 ≤ j ∧ ∀ ρ, darkPrice s ε ρ j = freePrice s ε ρ := by
  have hw := extent_one hs he he'
  obtain ⟨j,hj⟩ := depth_eventually hw
  have heq := le_antisymm ((depth_decreases hw (Nat.le_add_right j 2)).trans_eq hj)
    (depth_one (j+2) hw)
  exact ⟨j+2,by omega,fun ρ => by simp [darkPrice,freePrice,fixedBonus,overhead,heq]⟩


end Visible
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
