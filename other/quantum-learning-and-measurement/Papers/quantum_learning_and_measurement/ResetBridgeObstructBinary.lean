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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructFuture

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


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]

/-- `Paired` is given by `∃ W, tests V id m Bool W ∧ (∀ b, W b X = bit p b) ∧ (∀ b, W b Y = bit q
b)`. -/
def Paired (V : Submodule ℝ (Mat n)) (X Y : Mat n) (m : ℕ) (p q : ℝ) : Prop :=
  ∃ W, tests V id m Bool W ∧ (∀ b, W b X = bit p b) ∧ (∀ b, W b Y = bit q b)

omit [Nonempty n] in
lemma yes_no {H K : Mat (Fin m → n)} (h :
    _root_.Papers.quantum_learning_and_measurement.Phase.joint V H K) (hx : proc V X)
    (hp : rp H (copies m X) = p) (b : Bool) :
    rp (if b then H else K) (copies m X) = bit p b := by
  cases b
  · change rp K (copies m X) = 1-p
    have ht : rp K (copies m X) + rp H (copies m X) = 1 := by
      rw [add_comm,rp_comm K,rp_comm H,← rp_add,rp_comm,rp,h.2.2.copies hx,Complex.one_re]
    exact eq_sub_of_add_eq (by rwa [← hp])
  · exact hp

omit [Nonempty n] in
theorem paired_joint {H K : Mat (Fin m →
    n)} (h : _root_.Papers.quantum_learning_and_measurement.Phase.joint V H K)
    (hx : proc V X) (hy : proc V Y) (hp : rp H (copies m X) = p)
    (hq : rp H (copies m Y) = q) : Paired V X Y m p q := by
  let E := fun b : Bool => if b then H else K
  refine ⟨outcomes E id,⟨E,fun b => ?_,?_,rfl⟩,yes_no h hx hp,yes_no h hy hq⟩
  · cases b
    · exact h.2.1
    · exact h.1
  · rw [Fintype.sum_bool]
    exact h.2.2

/-- Abbreviation for `Fin k → Bool`. -/
abbrev Word (k : ℕ) := Fin k → Bool

/-- `product` is given by `∏ i, bit (u i) (y i)`. -/
def product (u : Fin k → ℝ) (y : Word k) := ∏ i, bit (u i) (y i)

/-- `trial` is given by `product (p ∘ l.get)`. -/
def trial (l : List ℕ) (p : ℕ → ℝ) := product (p ∘ l.get)

/-- `prepend` is given by `(Equiv.sigmaEquivProd Bool Ω).trans (((Equiv.refl Bool).prodCongr
e).trans (Fin.consEquiv (fun _ => Bool)))`. -/
def prepend (e : Ω ≃ Word k) : ((_ : Bool) × Ω) ≃ Word (k+1) :=
  (Equiv.sigmaEquivProd Bool Ω).trans
    (((Equiv.refl Bool).prodCongr e).trans (Fin.consEquiv (fun _ => Bool)))

omit [Fintype Ω] in
lemma trial_prepend (m : ℕ) (l : List ℕ) (p : ℕ → ℝ) (e : Ω ≃ Word l.length)
    (y : (_ : Bool) × Ω) :
    trial (m::l) p (prepend e y) = bit (p m) y.fst * trial l p (e y.snd) := by
  change ∏ i : Fin (l.length+1), bit (p ((m::l).get i))
    (Fin.cons (α := fun _ => Bool) y.fst (e y.snd) i) = _
  rw [Fin.prod_univ_succ,Fin.cons_zero,List.get_cons_zero]
  simp only [Fin.cons_succ]
  rfl

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
