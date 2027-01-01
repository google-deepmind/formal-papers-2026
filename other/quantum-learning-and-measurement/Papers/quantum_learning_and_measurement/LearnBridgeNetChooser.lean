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

public import Papers.quantum_learning_and_measurement.LearnBridgeFiniteSettings

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A decoder returning an actual model
-/

open Finset
noncomputable section
namespace QuantumLearning.Calibration
open ProductTest

variable {n m : ℕ} {γ ε : ℝ} {X S : Type*}
variable {d : X → X → ℝ} {p : S → X → Set.Icc (0 : ℝ) 1}

/-- `vector` is given by `fun i => p (tests i) x`. -/
def vector (p : S → X → Set.Icc (0 : ℝ) 1) (tests : Fin m → S) (x : X) :=
  fun i => p (tests i) x

theorem decoder [Nonempty X] (p : S → X → Set.Icc (0 : ℝ) 1)
    (tests : Fin m → S) (A : Finset X) (γ : ℝ) (n : ℕ) :
    ∃ choose : Data m n → X, ∀ w, (∃ x ∈ A, Accurate (vector p tests x) w (2*γ)) →
      choose w ∈ A ∧ Accurate (vector p tests (choose w)) w (2*γ) := by
  have hh : ∀ w : Data m n, ∃ z : X, (∃ x ∈ A, Accurate (vector p tests x) w (2*γ)) →
      z ∈ A ∧ Accurate (vector p tests z) w (2*γ) := by
    intro w
    by_cases h : ∃ x ∈ A, Accurate (vector p tests x) w (2*γ)
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.arbitrary X, fun h' => (h h').elim⟩
  choose choice hc using hh
  exact ⟨choice,hc⟩

theorem recovery [Nonempty X] (hp : Contractive p d) {A : Finset X}
    (hc : ∀ x : X, ∃ y ∈ A, d x y ≤ γ) (tests : Fin m → S)
    (hs : ∀ y ∈ A, ∀ z ∈ A, ∃ i, witness p γ y z (tests i)) (n : ℕ) :
    ∃ choose : Data m n → X, ∀ x w, Accurate (vector p tests x) w γ →
      ∀ t, |(p t x).val - (p t (choose w)).val| ≤ 5*γ := by
  obtain ⟨choose,hh⟩ := decoder p tests A γ n
  refine ⟨choose,?_⟩
  intro x w hw t
  obtain ⟨y,hy,hd⟩ := hc x
  have hxy (s : S) := (hp s x y).trans hd
  have hv : Accurate (vector p tests y) w (2*γ) := by
    intro i
    refine (abs_sub_le _ (p (tests i) x).val _).trans ?_
    rw [two_mul]
    exact add_le_add (hw i) (hxy _)
  obtain ⟨hz,hz'⟩ := hh w ⟨y,hy,hv⟩
  obtain ⟨i,hi⟩ := hs y hy _ hz
  have htest : |(p (tests i) y).val - (p (tests i) (choose w)).val| ≤ 4*γ := by
    refine (abs_sub_le _ (frequency (w i)) _).trans ?_
    rw [abs_sub_comm (p (tests i) y).val]
    exact (add_le_add (hv i) (hz' i)).trans_eq (by ring)
  exact (abs_sub_le _ (p t y).val _).trans ((add_le_add (hxy t) (hi htest t)).trans_eq (by ring))


end QuantumLearning.Calibration
end

end Papers.quantum_learning_and_measurement
