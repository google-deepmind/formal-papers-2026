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

public import Papers.fourier_ten_percent.RandomJointOpenPath
public import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.Positivity

/-! Interpret the checked path moment as a matrix entry of an actual product
of centered diagonal observables, after conjugation to two observation bases. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierObservedWords

open Matrix Finset RandomColorOpenPath
open scoped Matrix

variable {I B Ω : Type*} [Fintype I]

open Classical in
/-- Products of the diagonal color observables in the physical basis.
The first and last entries in the basis sequence are the observation bases. -/
@[expose] def sampledProduct (U : B → Matrix I I ℂ) (basis : ℕ → B)
    (f : ℕ → I → Ω → ℝ) (σ : I → Ω) (offset : ℕ) : ℕ → Matrix I I ℂ
  | 0 => 1
  | k+1 => U (basis (offset+1)) * diagonal (fun i => (f offset i (σ i) : ℂ)) *
        (U (basis (offset+1)))ᴴ * sampledProduct U basis f σ (offset+1) k

/-- Change of basis from the next observation basis to the current one. -/
@[expose] def transitions (U : B → Matrix I I ℂ) (basis : ℕ → B) (q : ℕ) :=
  (U (basis q))ᴴ * U (basis (q+1))

open Classical in
/-- Matrix entries in an observation basis are exactly the verified open paths. -/
theorem observed_word (U : B → Matrix I I ℂ) (basis : ℕ → B) (f : ℕ → I → Ω → ℝ)
    (σ : I → Ω) (offset k : ℕ) :
    (U (basis offset))ᴴ * sampledProduct U basis f σ offset k * U (basis (offset+k+1)) =
      RandomJointOpenPath.word (transitions U basis) f σ offset k := by
  induction k generalizing offset with
  | zero => simp [sampledProduct,RandomJointOpenPath.word_zero,transitions]
  | succ k ih =>
    rw [sampledProduct,RandomJointOpenPath.word_succ]
    have e : offset+(k+1)+1=offset+1+k+1 := by omega
    rw [e,← ih (offset+1)]
    simp only [transitions,Matrix.mul_assoc]

open Classical in
theorem word_local {edge edge' : ℕ → Matrix I I ℂ} (f : ℕ → I → Ω → ℝ)
    (σ : I → Ω) (offset k : ℕ)
    (agree : ∀ j, offset ≤ j → j ≤ offset + k → edge j = edge' j) :
    RandomJointOpenPath.word edge f σ offset k = RandomJointOpenPath.word edge' f σ offset k := by
  induction k generalizing offset with
  | zero => simpa only [RandomJointOpenPath.word_zero] using agree offset (by omega) (by omega)
  | succ k ih =>
    rw [RandomJointOpenPath.word_succ,RandomJointOpenPath.word_succ,agree offset (by omega)
        (by omega),
      ih (offset+1) (fun j h1 h2 => agree j (by omega) (by omega))]

open Classical in
/-- The joint-site high-moment tail for actual conjugated observables. Incoherence
is needed only between consecutive bases in this particular observed word. -/
theorem observed_tail [Nonempty I] [Fintype Ω] (P : Law I Ω)
    (U : B → Matrix I I ℂ) (basis : ℕ → B) (f : ℕ → I → Ω → ℝ)
    (center : ∀ q i, ∑ ω, P.p i ω * f q i ω = 0)
    (bounded : ∀ q i ω, |f q i ω| ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (offset k r : ℕ)
    (flat : ∀ q i j, offset ≤ q → q ≤ offset + k →
      ‖transitions U basis q i j‖ ≤ C / Real.sqrt (Fintype.card I))
    {η : ℝ} (hη : 0 < η) :
    (∑ σ ∈ univ.filter (fun v : I → Ω => ∃ i j, η ≤
      ‖((U (basis offset))ᴴ * sampledProduct U basis f v offset k *
        U (basis (offset+k+1))) i j‖),mass P σ) ≤
      (Fintype.card I:ℝ)^2 * (((r*k : ℕ):ℝ)^(2*r*k)*
        C^(2*r*(k+1))/(Fintype.card I:ℝ)^r)/η^(2*r) := by
  classical
  let edge : ℕ → Matrix I I ℂ := fun q =>
    if offset ≤ q ∧ q ≤ offset+k then transitions U basis q else 0
  have hEdge (q : ℕ) (i j : I) : ‖edge q i j‖ ≤ C/Real.sqrt (Fintype.card I) := by
    by_cases h : offset ≤ q ∧ q ≤ offset+k
    · simpa [edge,h] using flat q i j h.1 h.2
    · simp [edge,h,div_nonneg hC (Real.sqrt_nonneg _)]
  have he (σ : I → Ω) : (U (basis offset))ᴴ * sampledProduct U basis f σ offset k *
        U (basis (offset+k+1)) = RandomJointOpenPath.word edge f σ offset k := by
    rw [observed_word]
    exact word_local f σ _ _ (fun j h1 h2 => by simp [edge,h1,h2])
  refine le_trans (le_of_eq ?_) (RandomJointOpenPath.flat_open_tail P edge f center bounded
    hC hEdge offset k r hη)
  apply Finset.sum_congr
  · ext σ
    simp only [mem_filter,mem_univ,true_and,he]
  · intro σ _
    rfl

open Classical in
/-- A letter in the left observation basis contributes its diagonal on the
outside of the shorter word. -/
theorem remove_left_endpoint (U X V : Matrix I I ℂ) (D : I → ℂ) (unitary : Uᴴ * U = 1) :
    Uᴴ * (U * diagonal D * Uᴴ * X) * V =
      diagonal D * (Uᴴ * X * V) := by
  rw [← Matrix.mul_assoc Uᴴ (U*diagonal D*Uᴴ) X,
    ← Matrix.mul_assoc Uᴴ (U*diagonal D) Uᴴ,← Matrix.mul_assoc Uᴴ U (diagonal D),
    unitary, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

open Classical in
/-- The right matching letter has the analogous exact factorization. -/
theorem remove_right_endpoint (U X V : Matrix I I ℂ) (D : I → ℂ) (unitary : Vᴴ * V = 1) :
    Uᴴ * (X * (V * diagonal D * Vᴴ)) * V =
      (Uᴴ * X * V) * diagonal D := by
  simp only [Matrix.mul_assoc, unitary, Matrix.mul_one]

open Classical in
/-- Taking out a matched endpoint cannot increase an entrywise error
when its diagonal values have magnitude at most one. -/
theorem norm_diagonal_sandwich_entry (D E : I → ℂ) (A : Matrix I I ℂ)
    (hD : ∀ i, ‖D i‖ ≤ 1) (hE : ∀ i, ‖E i‖ ≤ 1) (i j : I) :
    ‖(diagonal D * A * diagonal E) i j‖ ≤ ‖A i j‖ := by
  rw [mul_diagonal,diagonal_mul, norm_mul,norm_mul]
  calc
    _ ≤ (1*‖A i j‖)*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hD i) (norm_nonneg _)) (hE j)
        (norm_nonneg _) (by positivity)
    _ = _ := by simp

end FourierObservedWords

end

end Papers.fourier_ten_percent
