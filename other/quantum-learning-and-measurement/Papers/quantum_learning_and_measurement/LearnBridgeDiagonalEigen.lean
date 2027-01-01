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

public import Papers.quantum_learning_and_measurement.LearnBridgeDiagonalPath

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Scalar action on each side of the observable for a prescribed eigenpath
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {P Q : Spectrum ι M} {p : ℕ} {d : ℝ}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

open QuantumLearning.Stationary.Dual
variable {x y : H} {u v : Path ι} {α : Type} [Fintype α]

omit [CompleteSpace H] in
theorem apply_mul (A B : Operator H) (z : H) : (A*B) z = A (B z) := rfl

omit [CompleteSpace H] in
theorem apply_smul (c : ℂ) (A : Operator H) (z : H) : (c • A) z = c • A z := rfl

/-- `Eigen` is given by `∀ i t, R.field i t x = (u.atLabel i t : ℂ) • x`. -/
def Eigen (x : H) (u : Path ι) :=
  ∀ i t, R.field i t x = (u.atLabel i t : ℂ) • x

theorem apply_right (h : R.Eigen y v) (u : Path ι) (hr : Side true l) :
    R.product l y = u.monomial v l • y := by
  induction l with
  | nil => simp [product,Path.monomial]
  | cons e l ih =>
    obtain ⟨i,t,-,rfl⟩ := hr e List.mem_cons_self
    have hs : Side true l := fun z hz => hr z (List.mem_cons_of_mem _ hz)
    rw [product_cons,apply_mul,ih hs,Path.monomial_cons]
    simp only [atTime,factor,Path.sign,map_smul,apply_smul,h i t,smul_smul]
    rw [mul_comm (_ : ℂ) (-Complex.I * _)]

theorem apply_left (h : R.Eigen x u) (v : Path ι) (hl : Side false l) (z : H) :
    inner ℂ x (R.product l z) = u.monomial v l * inner ℂ x z := by
  induction l with
  | nil => simp [product,Path.monomial]
  | cons e l ih =>
    obtain ⟨i,t,-,rfl⟩ := hl e List.mem_cons_self
    have hs : Side false l := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [product_cons,apply_mul,Path.monomial_cons]
    simp only [atTime,factor,Path.sign,apply_smul,inner_smul_right]
    have he : inner ℂ x (R.field i t (R.product l z)) =
        inner ℂ (R.field i t x) (R.product l z) :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (R.hermitian i t)) x _).symm
    rw [he,h,inner_smul_left,Complex.conj_ofReal,ih hs]
    ring

theorem eigen_word (h : R.Eigen x u) (k : R.Eigen y v) (hl : Valid l) :
    inner ℂ x (R.product (stock l) y) =
      inner ℂ x (R.observe y) * u.monomial v l := by
  obtain ⟨a,b,he,ha,hb,hc⟩ := hl.split
  rw [hc,product_append,product_cons,apply_mul,
    R.apply_left h v ha,apply_mul,R.apply_right k u hb,
    u.monomial_symm v he,Path.monomial_append]
  change u.monomial v a * inner ℂ x (R.observe (u.monomial v b • y)) = _
  rw [map_smul,inner_smul_right]
  ring

/-- Fields of `Paths` for scalar action on each side of the observable for a prescribed eigenpath:
`state`, `path`, `input`, `eigen`. -/
structure Paths (α : Type) [Fintype α] where
  /-- `Paths.state` has type `α → H`. -/
  state : α → H
  /-- `Paths.path` has type `α → Path ι`. -/
  path : α → Path ι
  /-- `Paths.input` has type `R.input = ∑ a, state a`. -/
  input : R.input = ∑ a, state a
  /-- `Paths.eigen` has type `∀ a, R.Eigen (state a) (path a)`. -/
  eigen : ∀ a, R.Eigen (state a) (path a)

variable {R}

/-- `Paths.gram` is given by `inner ℂ (D.state a) (R.observe (D.state b))`. -/
def Paths.gram (D : R.Paths α) (a b : α) := inner ℂ (D.state a) (R.observe (D.state b))

theorem Paths.word (D : R.Paths α) (hl : Valid l) :
    R.word l = ∑ a, ∑ b, D.gram a b * (D.path a).monomial (D.path b) l := by
  change inner ℂ R.input (R.product (stock l) R.input) = _
  rw [D.input,map_sum,sum_inner]
  simp_rw [inner_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    R.eigen_word (D.eigen a) (D.eigen b) hl


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
