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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitFinite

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


/-- Fields of `Expectation` for the companion construction: `const`, `add`, `smul`, `mono`. -/
structure Expectation (L : (α → ℝ) → ℝ) : Prop where
  /-- `Expectation.const` has type `∀ a, L (fun _ => a) = a`. -/
  const : ∀ a, L (fun _ => a) = a
  /-- `Expectation.add` has type `∀ f g, L (fun a => f a + g a) = L f + L g`. -/
  add : ∀ f g, L (fun a => f a + g a) = L f + L g
  /-- `Expectation.smul` has type `∀ r f, L (fun a => r * f a) = r * L f`. -/
  smul : ∀ r f, L (fun a => r * f a) = r * L f
  /-- `Expectation.mono` has type `∀ {f g}, (∀ a, f a ≤ g a) → L f ≤ L g`. -/
  mono : ∀ {f g}, (∀ a, f a ≤ g a) → L f ≤ L g

omit [Nonempty n] in
theorem Lab.expectation (hp : Lab V R N p) (hx : proc V X) : Expectation (p X) := by
  obtain ⟨ι, _, a, r, hr, he⟩ := hp.finite
  obtain ⟨hn,ht⟩ := hr X hx
  constructor
  · intro c
    rw [he, ← Finset.sum_mul,ht,one_mul]
  · intro f g
    simp only [he, mul_add, Finset.sum_add_distrib]
  · intro c f
    simp only [he, Finset.mul_sum, mul_left_comm c]
  · intro f g h
    rw [he,he]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hn _)

variable {L : (α → ℝ) → ℝ}

lemma Expectation.sub (hL : Expectation L) (f g : α → ℝ) :
    L (fun a => f a - g a) = L f - L g := by
  simpa only [neg_one_mul,sub_eq_add_neg,hL.smul] using
    (hL.add f (fun a => (-1) * g a)).trans (congrArg (L f + ·) (hL.smul (-1) g))

lemma Expectation.bound (hL : Expectation L) {f : α → ℝ} (h : ∀ a, f a ≤ t) :
    L f ≤ t := (hL.mono (g := fun _ => t) h).trans_eq (hL.const _)

lemma Expectation.nonnegative (hL : Expectation L) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ L f := (hL.const 0).symm.le.trans (hL.mono h)

lemma Expectation.const_add (hL : Expectation L) (c : ℝ) (f : α → ℝ) :
    L (fun a => c + f a) = c + L f := by rw [hL.add, hL.const]

lemma Expectation.add_const (hL : Expectation L) (f : α → ℝ) (c : ℝ) :
    L (fun a => f a + c) = L f + c := by rw [hL.add, hL.const]

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
