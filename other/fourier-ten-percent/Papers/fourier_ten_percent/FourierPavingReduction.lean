/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.RandomColorOpenPath
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite decoupling of a principal Bernoulli restriction.  The same selector
acts on the two sides of a complex matrix in its Euclidean operator norm.
The comparison uses independent copies of the original site-dependent law. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierPavingReduction

open Matrix Finset RandomColorOpenPath
open scoped Matrix Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Retain only the rows and columns prescribed by two selectors. -/
@[expose] def restrict (A : Matrix I I ℂ) (x y : I → Bool) : Matrix I I ℂ :=
  fun i j => if x i then (if y j then A i j else 0) else 0

/-- Every rectangular coordinate restriction contracts the Euclidean operator norm. -/
theorem norm_restrict_le (A : Matrix I I ℂ) (x y : I → Bool) :
    ‖restrict A x y‖ ≤ ‖A‖ := by
  let D (s : I → Bool) : Matrix I I ℂ := diagonal (fun i => if s i then 1 else 0)
  have hD (s : I → Bool) : ‖D s‖ ≤ 1 := by
    dsimp only [D]
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases h : s i <;> simp [h]
  have ident : restrict A x y = D x * A * D y := by
    ext i j
    simp only [restrict, D, mul_diagonal, diagonal_mul]
    cases x i <;> cases y j <;> simp
  rw [ident]
  calc
    _ ≤ ‖D x * A‖ * ‖D y‖ := norm_mul_le _ _
    _ ≤ ‖D x * A‖ := mul_le_of_le_one_right (norm_nonneg _) (hD _)
    _ ≤ ‖D x‖ * ‖A‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (hD _)

/-- An independent fair coin at every site selects the two parts of the cut. -/
def fair (I : Type*) : Law I Bool where
  p := fun _ _ => 1/2
  nonneg := fun _ _ => by norm_num
  total := fun _ => by norm_num [Fintype.sum_bool]

private theorem fair_pair {i j : I} (h : i ≠ j) :
    ∑ t : I → Bool, mass (fair I) t * (if t i then 1 else 0) *
      (if t j then 0 else 1) = (1/4 : ℝ) := by
  let f (k : I) (b : Bool) : ℝ :=
    (if k = i then (if b then 1 else 0) else 1) *
    (if k = j then (if b then 0 else 1) else 1)
  have prod (t : I → Bool) : ∏ k, f k (t k) =
      (if t i then 1 else 0) * (if t j then 0 else 1 : ℝ) := by
    dsimp only [f]
    rw [prod_mul_distrib]
    simp
  have collapse (k : I) : ∑ b : Bool, (fair I).p k b * f k b =
      (if k = i then 1/2 else 1) * (if k = j then 1/2 else 1 : ℝ) := by
    by_cases hi : k = i
    · subst k
      norm_num [fair, f, Fintype.sum_bool, h]
    · by_cases hj : k = j <;> norm_num [fair, f, Fintype.sum_bool, hi, hj, Ne.symm h]
  calc
    _ = ∑ t : I → Bool, ∏ k, (fair I).p k (t k) * f k (t k) := by
      apply sum_congr rfl
      intro t _
      rw [prod_mul_distrib, prod, mass]
      ring
    _ = ∏ k, ∑ b : Bool, (fair I).p k b * f k b := by
      simpa only [Fintype.piFinset_univ] using (prod_univ_sum (fun _ : I => (univ : Finset Bool))
        (fun k b => (fair I).p k b * f k b)).symm
    _ = _ := by
      simp_rw [collapse]
      rw [prod_mul_distrib]
      norm_num

/-- A directed cut places row i on its true side and column j on its false side. -/
def cut (A : Matrix I I ℂ) (t : I → Bool) : Matrix I I ℂ :=
  restrict A t (fun j => !(t j))

/-- Averaging all directed cuts recovers one quarter of a zero-diagonal matrix. -/
theorem cut_average (A : Matrix I I ℂ) (zeroDiag : ∀ i, A i i = 0) :
    ∑ t : I → Bool, mass (fair I) t • cut A t = (1/4 : ℝ) • A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  by_cases eq : i = j
  · subst j
    simp [cut, restrict, zeroDiag]
  · calc
      _ = ∑ t : I → Bool, (mass (fair I) t * (if t i then 1 else 0) *
          (if t j then 0 else 1) : ℝ) • A i j := by
        apply sum_congr rfl
        intro t _
        cases a : t i <;> cases b : t j <;> simp [cut, restrict, a, b]
      _ = _ := by rw [← sum_smul, fair_pair eq]

private def splice {Ω : Type*} (t : I → Bool) (x y : I → Ω) : I → Ω :=
  fun i => if t i then x i else y i

private def swapCoordinates {Ω : Type*} (t : I → Bool) :
    (I → Ω) × (I → Ω) ≃ (I → Ω) × (I → Ω) where
  toFun z := (splice t z.1 z.2, splice t z.2 z.1)
  invFun z := (splice t z.1 z.2, splice t z.2 z.1)
  left_inv z := by ext i <;> cases h : t i <;> simp [splice, h]
  right_inv z := by ext i <;> cases h : t i <;> simp [splice, h]

private theorem total_mass {Ω : Type*} [Fintype Ω] (P : Law I Ω) :
    (∑ x : I → Ω, mass P x) = 1 := by
  exact (sum_congr (by ext; simp) (fun _ _ => rfl)).trans (mass_one P)

private theorem splice_mean {Ω : Type*} [Fintype Ω] (P : Law I Ω) (t : I → Bool)
    (g : (I → Ω) → ℝ) :
    ∑ x : I → Ω, mass P x * g x =
      ∑ x : I → Ω, mass P x * ∑ y : I → Ω, mass P y * g (splice t x y) := by
  let e := swapCoordinates (Ω := Ω) t
  have preserve (z : (I → Ω) × (I → Ω)) :
      mass P (e z).1 * mass P (e z).2 = mass P z.1 * mass P z.2 := by
    simp only [mass, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    cases h : t i <;> simp [e, swapCoordinates, splice, h, mul_comm]
  calc
    _ = ∑ z : (I → Ω) × (I → Ω), mass P z.1 * mass P z.2 * g z.1 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      calc
        _ = (mass P x * g x) * ∑ y : I → Ω, mass P y := by
          rw [show (∑ y : I → Ω, mass P y) = 1 from total_mass P, mul_one]
        _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro y _; ring
    _ = ∑ z : (I → Ω) × (I → Ω), mass P (e z).1 * mass P (e z).2 * g (e z).1 :=
      (e.sum_comp (fun z => mass P z.1 * mass P z.2 * g z.1)).symm
    _ = _ := by
      simp_rw [preserve]
      rw [Fintype.sum_prod_type]
      simp [e, swapCoordinates, mul_sum, mul_assoc]

omit [Fintype I] [DecidableEq I] in
private theorem cut_splice (A : Matrix I I ℂ) (t x y : I → Bool) :
    cut (restrict A (splice t x y) (splice t x y)) t = cut (restrict A x y) t := by
  ext i j
  cases hi : t i <;> cases hj : t j <;> simp [cut, restrict, splice, hi, hj]

/-- Expectation under independent site labels with law `P`. -/
@[expose] def mean {Ω : Type*} [Fintype Ω] (P : Law I Ω) (g : (I → Ω) → ℝ) : ℝ :=
  ∑ x : I → Ω, mass P x * g x

private theorem mean_mono {Ω : Type*} [Fintype Ω] (P : Law I Ω)
    {f g : (I → Ω) → ℝ} (h : ∀ x, f x ≤ g x) : mean P f ≤ mean P g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (mass_nonneg P x)

private theorem mean_const {Ω : Type*} [Fintype Ω] (P : Law I Ω) (c : ℝ) :
    mean P (fun _ => c) = c := by
      rw [mean, ← sum_mul, show (∑ y : I → Ω, mass P y) = 1 from total_mass P, one_mul]

private theorem mean_scale {Ω : Type*} [Fintype Ω] (P : Law I Ω) (c : ℝ)
    (f : (I → Ω) → ℝ) : mean P (fun x => c * f x) = c * mean P f := by
  rw [mean, mean, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem mean_add {Ω : Type*} [Fintype Ω] (P : Law I Ω) (f g : (I → Ω) → ℝ) :
    mean P (fun x => f x + g x) = mean P f + mean P g := by
  simp only [mean, mul_add, sum_add_distrib]

private theorem mean_swap {Ω S : Type*} [Fintype Ω] [Fintype S] (P : Law I Ω) (Q : Law I S)
    (f : (I → Ω) → (I → S) → ℝ) :
    mean P (fun x => mean Q (f x)) = mean Q (fun y => mean P (fun x => f x y)) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact sum_congr rfl (fun x _ => by ring)

/-- Averaging any increasing score of a directed cut is dominated by independent
row and column selectors.  Their common site law may vary with the site. -/
theorem cut_score_le_independent (P : Law I Bool) (A : Matrix I I ℂ)
    (f : ℝ → ℝ) (mono : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f b) :
    mean P (fun x => mean (fair I) (fun t => f ‖cut (restrict A x x) t‖)) ≤
      mean P (fun x => mean P (fun y => f ‖restrict A x y‖)) := by
  rw [mean_swap]
  apply le_trans _ (mean_const (fair I) _).le
  apply mean_mono
  intro t
  change (∑ x, mass P x * f ‖cut (restrict A x x) t‖) ≤ _
  rw [splice_mean P t (fun x => f ‖cut (restrict A x x) t‖)]
  simp_rw [cut_splice]
  apply mean_mono
  intro x
  apply mean_mono
  intro y
  exact mono _ _ (norm_nonneg _) (norm_restrict_le _ _ _)

/-- Indicator of a weak upper tail. -/
@[expose] def tail (u x : ℝ) : ℝ := if u ≤ x then 1 else 0

private theorem tail_mono (u a b : ℝ) (h : a ≤ b) : tail u a ≤ tail u b := by
  by_cases e : u ≤ a
  · simp [tail, e, e.trans h]
  · simp [tail, e]
    split <;> norm_num

private theorem cut_norm_average (A : Matrix I I ℂ) (zeroDiag : ∀ i, A i i = 0) :
    (1/4 : ℝ) * ‖A‖ ≤ mean (fair I) (fun t => ‖cut A t‖) := by
  have q := norm_sum_le (univ : Finset (I → Bool)) (fun t => mass (fair I) t • cut A t)
  rw [cut_average A zeroDiag, norm_smul] at q
  simpa [mean, norm_smul, Real.norm_eq_abs, abs_of_nonneg, mass_nonneg] using q

/-- A tail decoupling valid at every positive threshold.  It loses a factor
`8‖A‖/u` in probability, so an independent-selector superpolynomial tail
gives the same-selector tail whenever this factor grows polynomially. -/
theorem principal_tail_le_independent (P : Law I Bool) (A : Matrix I I ℂ)
    (zeroDiag : ∀ i, A i i = 0) {u : ℝ} (hu : 0 < u) :
    u * mean P (fun x => tail u ‖restrict A x x‖) ≤
      (8 * ‖A‖) * mean P (fun x => mean P (fun y => tail (u/8) ‖restrict A x y‖)) := by
  let K := ‖A‖
  have hK : 0 ≤ K := norm_nonneg _
  let Q := fair I
  have one (x : I → Bool) : u * tail u ‖restrict A x x‖ ≤
      (8 * K) * mean Q (fun t => tail (u/8) ‖cut (restrict A x x) t‖) := by
    let B := restrict A x x
    have bound (t : I → Bool) : ‖cut B t‖ ≤ u/8 + K * tail (u/8) ‖cut B t‖ := by
      by_cases e : u/8 ≤ ‖cut B t‖
      · simp only [tail, ite_eq_left e, mul_one]
        exact (norm_restrict_le B _ _).trans
          ((norm_restrict_le A x x).trans (by dsimp [K]; linarith))
      · simp only [tail, ite_eq_right e, mul_zero, add_zero]
        linarith
    have law := mean_mono Q bound
    have total := mean_add Q (fun _ => u/8) (fun t => K * tail (u/8) ‖cut B t‖)
    rw [total, mean_const, mean_scale] at law
    by_cases e : u ≤ ‖restrict A x x‖
    · simp only [tail, ite_eq_left e, mul_one]
      have low := cut_norm_average B (by intro i; simp [B, restrict, zeroDiag])
      change (1/4 : ℝ) * ‖B‖ ≤ mean Q (fun t => ‖cut B t‖) at low
      change u ≤ ‖B‖ at e
      change u ≤ 8 * K * mean Q (fun t => tail (u/8) ‖cut B t‖)
      linarith
    · simp only [tail, ite_eq_right e, mul_zero]
      apply mul_nonneg (by positivity)
      apply sum_nonneg
      intro t _
      exact mul_nonneg (mass_nonneg Q t) (by dsimp; split <;> norm_num)
  calc
    _ = mean P (fun x => u * tail u ‖restrict A x x‖) := (mean_scale _ _ _).symm
    _ ≤ _ := mean_mono P one
    _ = _ := mean_scale _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (cut_score_le_independent P A (tail (u/8))
      (fun a b _ h => tail_mono _ a b h)) (by positivity)


end FourierPavingReduction

end

end Papers.fourier_ten_percent
