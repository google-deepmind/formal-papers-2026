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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitExpectation

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}

variable {p : Eval n α} {q : α → Eval n β}




open scoped Classical in
/-- `miss` is given by `if G a then 0 else 1`. -/
def miss (G : α → Prop) (a : α) : ℝ := if G a then 0 else 1

open scoped Classical in
lemma miss_nonneg (G : α → Prop) (a : α) : 0 ≤ miss G a := by
  unfold miss; split <;> norm_num

open scoped Classical in
lemma miss_le (G : α → Prop) (a : α) : miss G a ≤ 1 := by
  unfold miss; split <;> norm_num

open scoped Classical in
lemma miss_mono {G G' : α → Prop} (h : ∀ a, G a → G' a) (a : α) :
    miss G' a ≤ miss G a := by
  by_cases ha : G a
  · rw [miss,miss,ite_eq_left ha,ite_eq_left (h a ha)]
  · exact (miss_le _ _).trans_eq (by simp [miss,ha])

open scoped Classical in
lemma miss_refl {G : α → Prop} {a : α} (h : G a) : miss G a = 0 := ite_eq_left h

variable {L : (α → ℝ) → ℝ} {G : α → Prop} {F : β → Prop}

open scoped Classical in
theorem Expectation.markov (hL : Expectation L) {g : α → ℝ}
    (hn : ∀ a, 0 ≤ g a) (ht : 0 < t) (h : ∀ a, g a ≤ t → G a)
    (he : L g ≤ t * ξ) : L (miss G) ≤ ξ := by
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [← hL.smul]
  refine (hL.mono ?_).trans he
  intro a
  by_cases ha : g a ≤ t
  · rw [miss_refl (h a ha),mul_zero]
    exact hn _
  exact (mul_le_of_le_one_right ht.le (miss_le _ _)).trans (not_le.mp ha).le

omit [Nonempty n] in
open scoped Classical in
theorem Lab.union (hp : Lab V R N p) (hq : ∀ a, Lab V R M (q a)) (hx : proc V X)
    (he : 0 ≤ η) (h₁ : p X (miss G) ≤ ξ) (h₂ : ∀ a, G a → q a X (miss F) ≤ η) :
    bind p q X (miss F) ≤ ξ + η := by
  have h := hp.expectation hx
  have hbound (a) : q a X (miss F) ≤ miss G a + η := by
    by_cases ha : G a
    · rw [miss_refl ha,zero_add]
      exact h₂ a ha
    rw [miss, ite_eq_right ha]
    exact (((hq a).expectation hx).bound (miss_le _)).trans (le_add_of_nonneg_right he)
  exact (h.mono hbound).trans ((h.add_const _ _).le.trans (add_le_add h₁ le_rfl))

omit [Nonempty n] in
open scoped Classical in
theorem Lab.improve {G' : α → Prop} (hp : Lab V R N p) (hx : proc V X)
    (h : ∀ a, G a → G' a) (he : p X (miss G) ≤ ξ) : p X (miss G') ≤ ξ :=
  ((hp.expectation hx).mono (miss_mono h)).trans he

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
