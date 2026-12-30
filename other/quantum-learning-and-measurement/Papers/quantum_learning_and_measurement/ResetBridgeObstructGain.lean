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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructMoments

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

/-- `biased` is given by `product (fun i => (1 + a i)/2)`. -/
def biased (a : Fin k → ℝ) := product (fun i => (1 + a i)/2)

/-- `detect` is given by `if 1 ≤ likelihood a y then 1 else 0`. -/
def detect (a : Fin k → ℝ) (y : Word k) : ℝ := if 1 ≤ likelihood a y then 1 else 0

/-- `gain` is given by `fair (fun y => |likelihood a y - 1|) / 2`. -/
def gain (a : Fin k → ℝ) := fair (fun y => |likelihood a y - 1|) / 2

lemma detect_unit (a : Fin k → ℝ) (y : Word k) : detect a y ∈ Set.Icc (0:ℝ) 1 := by
  unfold detect
  split <;> simp

lemma bit_sign (u : ℝ) (b : Bool) : bit ((1+u)/2) b = 1/2 * (1 + u * sign b) := by
  cases b <;> simp only [bit,sign,Bool.false_eq_true,↓reduceIte] <;> ring

lemma biased_likelihood (a : Fin k → ℝ) (y : Word k) :
    biased a y = (1/2)^k * likelihood a y := by
  simp only [biased,product,bit_sign,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,likelihood]

lemma uniform_word (y : Word k) : product (fun _ => 1/2) y = (1/2)^k := by
  have he (b : Bool) : bit (1/2) b = 1/2 := by cases b <;> norm_num [bit]
  simp only [product,he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma gain_identity (a : Fin k → ℝ) :
    Compete.average (biased a) (detect a) -
    Compete.average (product (fun _ => 1/2)) (detect a) = gain a := by
  have he (y : Word k) :
      likelihood a y * detect a y - detect a y =
        (|likelihood a y - 1| + (likelihood a y - 1)) / 2 := by
    unfold detect
    split
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  calc
    _ = fair (fun y => likelihood a y * detect a y - detect a y) := by
      rw [Compete.average,Compete.average,← Finset.sum_sub_distrib, fair,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [biased_likelihood,uniform_word]
      ring
    _ = fair (fun y => (1/2) * (|likelihood a y - 1| + (likelihood a y - 1))) := by
      congr 1
      funext y
      rw [he]
      ring
    _ = _ := by
      rw [fair_mul,fair_add,fair_sub,likelihood_mass,fair_const,gain]
      ring

theorem gain_lower (a : Fin k → ℝ) :
    (√(energy a / 3) - √(Real.exp (energy a) - 1 - energy a)) / 2 ≤ gain a := by
  have h1 : fair (fun y => |remnant a y|) ≤ √(Real.exp (energy a) - 1 - energy a) := by
    apply Real.le_sqrt_of_sq_le
    have h := fair_sq (fun y => |remnant a y|)
    simp only [sq_abs] at h
    exact h.trans (tail_square a)
  have h2 : fair (fun y => |linear a y|) ≤
      fair (fun y => |likelihood a y - 1|) + fair (fun y => |remnant a y|) := by
    rw [← fair_add]
    apply fair_mono
    intro y
    refine le_trans ?_ (abs_sub _ _)
    rw [remnant,sub_sub_cancel]
  rw [gain]
  linarith only [linear_abs a,h1,h2]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
