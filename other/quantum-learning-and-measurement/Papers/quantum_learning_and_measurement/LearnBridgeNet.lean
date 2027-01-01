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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirections
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A quarter-net with at most nine to the real dimension many points

The packing argument dilates unit vectors by eight and compares disjoint
unit balls with the ball of radius nine. The selected points remain on
the unit sphere.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory Metric Module

variable {D : Type*} [Fintype D]

/-- `Packed` is given by `(∀ x ∈ S, ‖x‖ = 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/4 ≤ dist x y)`. -/
def Packed (S : Finset (Vec D)) : Prop :=
  (∀ x ∈ S, ‖x‖ = 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/4 ≤ dist x y)

theorem packed_size {S : Finset (Vec D)} (h : Packed S) :
    S.card ≤ 9 ^ (2 * Fintype.card D) := by
  let μ : Measure (Vec D) := volume
  let f := fun x : Vec D => ball ((8 : ℝ) • x) 1
  have hd : Set.PairwiseDisjoint (S : Set (Vec D)) f := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith only [h.2 x hx y hy hxy]
  have ha : (⋃ x ∈ S, f x) ⊆ ball (0 : Vec D) 9 := by
    apply Set.iUnion₂_subset
    intro x hx
    apply ball_subset_ball'
    rw [dist_zero_right, norm_smul, h.1 x hx]
    norm_num
  have hp : 0 < μ.real (ball (0 : Vec D) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have he : μ.real (ball (0 : Vec D) 9) =
      (9 : ℝ) ^ (2 * Fintype.card D) * μ.real (ball (0 : Vec D) 1) := by
    have hk : finrank ℝ (Vec D) = 2 * Fintype.card D := by
      rw [← finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
        finrank_euclideanSpace]
    rw [measureReal_def, μ.addHaar_ball_of_pos _ (by norm_num : (0 : ℝ) < 9),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hk]
    rfl
  have hb := measureReal_mono (μ := μ) ha measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun x _ => measurableSet_ball)
    (fun x _ => measure_ball_lt_top.ne), he] at hb
  have hf (x : Vec D) : μ.real (f x) = μ.real (ball (0 : Vec D) 1) :=
    μ.addHaar_real_ball_center _ _
  simp only [hf, sum_const, nsmul_eq_mul] at hb
  exact_mod_cast le_of_mul_le_mul_right hb hp

theorem unit_net (D : Type*) [Fintype D] :
    ∃ S : Finset (Vec D), S.card ≤ 9 ^ (2 * Fintype.card D) ∧
      (∀ x ∈ S, ‖x‖ = 1) ∧ (∀ y : Vec D, ‖y‖ = 1 → ∃ x ∈ S, dist y x ≤ 1/4) := by
  classical
  by_contra h
  have extend (S : Finset (Vec D)) (hs : Packed S) :
      ∃ y : Vec D, ‖y‖ = 1 ∧ ∀ x ∈ S, 1/4 < dist y x := by
    by_contra! hx
    exact h ⟨S, packed_size hs, hs.1, hx⟩
  have arbitrarily_large (n : ℕ) : ∃ S : Finset (Vec D), Packed S ∧ S.card = n := by
    induction n with
    | zero => exact ⟨∅, by simp [Packed], card_empty⟩
    | succ n ih =>
      obtain ⟨S, hs, hc⟩ := ih
      obtain ⟨y, hy, hd⟩ := extend S hs
      have hn : y ∉ S := fun h => by have := hd y h; rw [dist_self] at this; linarith
      refine ⟨insert y S, ⟨?_, ?_⟩, by rw [card_insert_of_notMem hn, hc]⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hy
        · exact hs.1 _ hx
      · intro x hx z hz hne
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hz with rfl | hz'
        · contradiction
        · exact (hd z hz').le
        · rw [dist_comm]; exact (hd x hx').le
        · exact hs.2 x hx' z hz' hne
  obtain ⟨S, hs, hc⟩ := arbitrarily_large (9 ^ (2 * Fintype.card D) + 1)
  exact Nat.not_succ_le_self _ (hc ▸ packed_size hs)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
