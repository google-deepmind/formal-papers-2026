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

public import Papers.quantum_learning_and_measurement.WordSelectionFirst

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Initial scale from one additive scheduling call
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordFamily WordArms WordContour

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable {V U : ∀ i, Mat (n i)}
    (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hD : ∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ)

variable (O : Scheduler slots α)

/-- `initialWord` is given by `O.pick (weights S X D)`. -/
def initialWord (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) : Ω := O.pick (weights S X D)

/-- `initial` is given by `∑ i ∈ slots (initialWord O S X D), weights S X D i`. -/
def initial (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) : ℝ :=
  ∑ i ∈ slots (initialWord O S X D), weights S X D i

include hv hx hV hD in
theorem first_bound (hm : ∀ w, (slots w).card ≤ m) (w : Ω) :
    α * score S X D (slots w) ≤ (1 + 2*m) * initial O S X D := by
  have ha := O.works (weights S X D) (weights_nonneg hv hV hD) w
  change _ ≤ initial O S X D at ha
  have hp : 0 ≤ initial O S X D :=
    Finset.sum_nonneg fun i _ => weights_nonneg hv hV hD i
  rw [WordFamily.score, mul_max_of_nonneg _ _ O.range.1]
  apply max_le
  · exact ha.trans (le_mul_of_one_le_left hp (by simp))
  · refine (mul_le_mul_of_nonneg_left (phase_warm hv hx hV hD (slots w)) O.range.1).trans ?_
    rw [show ∀ a b : ℝ, α * (a * (2 * b)) = 2 * a * (α * b) by intros; ring]
    have hw : ((slots w).card : ℝ) ≤ m := by exact_mod_cast hm w
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith [hw]) hp)

variable [Fintype Ω] [Nonempty Ω]

include hv hx hV hD in
theorem warm (hm : ∀ w, (slots w).card ≤ m) {J : ℝ}
    (hJ : J ≤ 10 * benchmark slots S X D) :
    0 ≤ initial O S X D ∧ initial O S X D ≤ score S X D (slots (initialWord O S X D)) ∧
    α^2 * J / (499/50) ≤ (2 + 6*m) * initial O S X D := by
  have hi : 0 ≤ initial O S X D :=
    Finset.sum_nonneg fun i _ => weights_nonneg hv hV hD i
  refine ⟨hi, le_max_left _ _, ?_⟩
  obtain ⟨w,hw⟩ := winning_word slots S X D
  rw [hw] at hJ
  have h := first_bound hv hx hV hD O hm w
  have h₂ : α^2 ≤ α := by nlinarith [O.range.1,O.range.2]
  have hb := mul_le_mul_of_nonneg_right h₂ (score_nonneg S X D (slots w))
  linarith only [hi, mul_nonneg (Nat.cast_nonneg m) hi, hb, h,
    mul_le_mul_of_nonneg_left hJ (sq_nonneg α)]

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
