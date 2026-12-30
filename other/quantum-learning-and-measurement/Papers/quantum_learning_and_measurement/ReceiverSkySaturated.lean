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

public import Papers.quantum_learning_and_measurement.ReceiverSkySupportWidth

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An optimal nonlinear response in the larger class of chord-bounded sensors
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver Metric Family

/-- `rail` is given by `max 0 (min x d)`. -/
def rail (d x : ℝ) := max 0 (min x d)

theorem rail_bound (d x y : ℝ) : |rail d x - rail d y| ≤ |x-y| := by
  have aux (a b : ℝ) (h : a ≤ b) :
      0 ≤ rail d b - rail d a ∧ rail d b - rail d a ≤ b-a := by
    unfold rail
    constructor
    · exact sub_nonneg.mpr (max_le_max le_rfl (min_le_min h le_rfl))
    · simp only [max_def,min_def]
      split_ifs <;> linarith
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (aux y x h).1,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (aux y x h).2
  · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (aux x y h).1,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (aux x y h).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : Set E} {a b : E} {q p : ℝ} {N : Submodule ℝ E}

/-- `regulated` in an optimal nonlinear response in the larger class of chord-bounded sensors. -/
def regulated (L : Phase E) (s d : ℝ) : Sensor E Bool where
  law x := prob (tilted d) (rail d (L.eval x-s))
  normalized _ := normalized _ _
  chord x y := (readout_chord _ _ _).trans ((rail_bound d _ _).trans
    (by rw [sub_sub_sub_cancel_right,← map_sub]; exact L.bound _))

theorem regulated_achieve (ho : q ≤ 1) (h : supported A B a b N q) :
    let p := win (clip ((1-q)*rangeOf a b N))
    ∃ R : Sensor E Bool,
      (∀ x ∈ A, ∀ z ∈ N, p ≤ R.law (x+z) false) ∧
      (∀ y ∈ B, ∀ z ∈ N, p ≤ R.law (y+z) true) := by
  intro p
  let D := rangeOf a b N
  let d := clip ((1-q)*D)
  obtain ⟨L,hl,he,ha,hb⟩ := h
  change L.eval (b-a) = D at he
  rw [map_sub] at he
  have hd : 0 ≤ d := le_min (mul_nonneg (sub_nonneg.mpr ho) infDist_nonneg) (by positivity)
  have hu : d ≤ (1-q)*D := min_le_left _ _
  let s := L.eval a + q/2*D
  refine ⟨regulated L s d,?_,?_⟩
  · intro x hx z hz
    have ht : |L.eval (x-a)| ≤ q/2*D := ha x hx
    rw [map_sub,abs_le] at ht
    change win d ≤ prob (tilted d) (rail d (L.eval (x+z)-s)) false
    rw [map_add,hl z hz,add_zero,rail,max_eq_left (min_le_of_left_le
      (by unfold s; linarith only [ht])),Family.null]
    exact le_rfl
  · intro y hy z hz
    have ht : |L.eval (y-b)| ≤ q/2*D := hb y hy
    rw [map_sub,abs_le] at ht
    change win d ≤ prob (tilted d) (rail d (L.eval (y+z)-s)) true
    rw [map_add,hl z hz,add_zero,rail,min_eq_right (by unfold s; linarith only [ht,hu,he]),
      max_eq_right hd]
    exact Family.hit hd le_rfl (min_le_right _ _)

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
