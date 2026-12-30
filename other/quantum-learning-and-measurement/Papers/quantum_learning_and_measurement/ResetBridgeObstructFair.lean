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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructFirst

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
variable {f g : Word k → ℝ} {a₀ : Fin k → ℝ}

/-- `fair` is given by `(1/2)^k * ∑ i, f i`. -/
def fair (f : Word k → ℝ) := (1/2)^k * ∑ i, f i

lemma fair_zero (f : Word 0 → ℝ) : fair f = f default := by
  rw [fair,pow_zero,one_mul,Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

/-- `ahead` in the companion construction. -/
def ahead (b : Bool) (y : Word k) : Word (k+1) := Fin.cons (α := fun _ => Bool) b y

lemma fair_step (f : Word (k + 1) → ℝ) :
    fair f = fair (fun y : Word k => (f (ahead true y) + f (ahead false y))/2) := by
  let e := Fin.consEquiv (n := k) (fun _ => Bool)
  unfold fair
  rw [← e.sum_comp f, Fintype.sum_prod_type,Fintype.sum_bool,
    ← Finset.sum_div, Finset.sum_add_distrib, pow_succ]
  change (1/2:ℝ)^k * (1/2) * ((∑ y : Word k, f (ahead true y)) + ∑ y : Word k, f (ahead false y))
    = _
  ring

lemma fair_add (f g : Word k → ℝ) :
    fair (fun y => f y + g y) = fair f + fair g := by
  rw [fair,Finset.sum_add_distrib,mul_add]; rfl

lemma fair_sub (f g : Word k → ℝ) :
    fair (fun y => f y - g y) = fair f - fair g := by
  rw [fair,Finset.sum_sub_distrib,mul_sub]; rfl

lemma fair_mul (p : ℝ) (f : Word k → ℝ) :
    fair (fun y => p * f y) = p * fair f := by
  rw [fair,← Finset.mul_sum,mul_left_comm]; rfl

lemma fair_const (k : ℕ) (p : ℝ) : fair (fun _ : Word k => p) = p := by
  induction k with
  | zero => rw [fair_zero]
  | succ k ih =>
    rw [fair_step,show (p+p)/2 = p by ring]
    exact ih

lemma fair_mono (h : ∀ y, f y ≤ g y) : fair f ≤ fair g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h y) (by positivity)

lemma fair_nonneg (h : ∀ y, 0 ≤ f y) : 0 ≤ fair f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => h y)

lemma fair_cs (f g : Word k → ℝ) :
    (fair (fun y => f y * g y))^2 ≤ fair (fun y => f y^2) * fair (fun y => g y^2) := by
  unfold fair
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)
    (sq_nonneg _)).trans_eq (by ring)

lemma fair_sq (f : Word k → ℝ) : (fair f)^2 ≤ fair (fun y => f y^2) := by
  simpa only [one_mul,one_pow,fair_const] using fair_cs (fun _ => 1) f

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
