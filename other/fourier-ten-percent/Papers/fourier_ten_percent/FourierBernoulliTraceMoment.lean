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

public import Papers.fourier_ten_percent.FourierCyclicTraceMoment
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite moments for the actual coordinate and Fourier projections of a single
Bernoulli selector. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierBernoulliTraceMoment
open Matrix Finset RandomColorOpenPath RandomJointOpenPath RandomDenseCompression
    FourierCyclicTraceMoment
open scoped Matrix
variable {I : Type*} [Fintype I]

/-- The site law that assigns probability `ρ` to selecting each coordinate. -/
@[expose] def bernoulliLaw (I : Type*) (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) : Law I Bool where
  p _ b := if b then ρ else 1-ρ
  nonneg _ b := by cases b <;> simp [lo,sub_nonneg.mpr hi]
  total _ := by simp

/-- The centered indicator of a Bernoulli outcome. -/
@[expose] def d (ρ : ℝ) (b : Bool) : ℝ := (if b then 1 else 0)-ρ

/-- The finite set of coordinates selected by `σ`. -/
@[expose] def mask (σ : I → Bool) := univ.filter (fun i => σ i = true)

open Classical in
/-- The coordinate projection onto the support of `σ`. -/
@[expose] def selector (σ : I → Bool) := coordP (mask σ)

open Classical in
/-- The diagonal matrix of centered Bernoulli indicators. -/
@[expose] def diagCentered (ρ : ℝ) (σ : I → Bool) : Matrix I I ℂ :=
  diagonal (fun i => (d ρ (σ i) : ℂ))

open Classical in
theorem diagCentered_eq (ρ : ℝ) (σ : I → Bool) :
    diagCentered ρ σ = selector σ - ρ • (1 : Matrix I I ℂ) := by
  ext i j
  by_cases he : i=j
  · subst j
    cases h : σ i <;> simp [diagCentered,selector,coordP_apply,mask,d,h]
  · simp [diagCentered,selector,coordP_apply,he,
        Matrix.one_apply_ne he]

private def edge (F : Matrix I I ℂ) (q : ℕ) := if q%2=0 then Fᴴ else F

open Classical in
private theorem power_eq (F : Matrix I I ℂ) (ρ : ℝ) (σ : I → Bool) (q k : ℕ) :
    diagCentered ρ σ * word (edge F) (fun _ _ => d ρ) σ (2*q) (2*k+1) =
      (diagCentered ρ σ * (Fᴴ * diagCentered ρ σ * F))^(k+1) := by
  induction k generalizing q with
  | zero => simp [word_succ,word_zero,edge,diagCentered,Matrix.mul_assoc]
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega, word_succ,word_succ]
    have h1 : edge F (2*q) = Fᴴ := by simp [edge]
    have h2 : edge F (2*q+1) = F := by simp [edge]
    rw [h1,h2,show 2*q+1+1 = 2*(q+1) by omega, pow_succ']
    change diagCentered ρ σ * (Fᴴ * diagCentered ρ σ *
      (F * diagCentered ρ σ * word _ _ _ _ _)) = _
    rw [← ih (q+1)]
    simp only [Matrix.mul_assoc]

open Classical in
/-- The centered diagonal in the Fourier basis uses the very same random mask. -/
@[expose] def centeredPair (F : Matrix I I ℂ) (ρ : ℝ) (σ : I → Bool) :=
  (selector σ - ρ • (1 : Matrix I I ℂ)) *
    (Fᴴ * selector σ * F - ρ • (1 : Matrix I I ℂ))

open Classical in
private theorem conjugation (F : Matrix I I ℂ) (hF : Fᴴ * F = 1) (ρ : ℝ) (σ : I → Bool) :
    Fᴴ * diagCentered ρ σ * F = Fᴴ * selector σ * F - ρ • (1 : Matrix I I ℂ) := by
  rw [diagCentered_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul,hF]

open Classical in
/-- High moments of every nonconstant centered alternating cyclic pair word for a unitary
with entrywise bound C/√n, on the product space of one selector. -/
theorem centered_pair_moment [Nonempty I] (F : Matrix I I ℂ) (hF : Fᴴ * F = 1)
    (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (flat : ∀ i j, ‖F i j‖ ≤ C / Real.sqrt (Fintype.card I)) (k r : ℕ) :
    (∑ σ : I → Bool, RandomFrameOpenPath.probability ρ σ *
      ‖normalizedTrace (centeredPair F ρ σ ^ (k+1))‖^(2*r)) ≤
      ((r*(2*k+2) : ℕ) : ℝ)^(2*r*(2*k+2)) * C^(2*r*(2*k+2)) / (Fintype.card I : ℝ)^(2*r) := by
  let P := bernoulliLaw I ρ lo hi
  have center (i : I) : ∑ b, P.p i b*d ρ b = 0 := by simp [P,bernoulliLaw,d]; ring
  have bounded (b : Bool) : |d ρ b| ≤ 1 := by
    cases b
    · change |0 - ρ| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |1 - ρ| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he (q : ℕ) (i j : I) : ‖edge F q i j‖ ≤ C/Real.sqrt (Fintype.card I) := by
    unfold edge; split_ifs
    · simpa [Matrix.conjTranspose_apply] using flat j i
    · exact flat i j
  have h := flat_closed_trace_moment P (edge F) (fun _ => d ρ) (fun _ _ => d ρ) center
    (fun _ => center) (fun _ => bounded) (fun _ _ => bounded) hC he 0 (2*k+1) r
  have hw (σ : I → Bool) : diagCentered ρ σ * word (edge F) (fun _ _ => d ρ) σ 0 (2*k+1) =
      centeredPair F ρ σ ^ (k+1) := by
    rw [show 0=2*0 by decide, power_eq, conjugation F hF,diagCentered_eq,centeredPair]
  have hdiag (σ : I → Bool) : diagonal (fun i => (d ρ (σ i) : ℂ)) = diagCentered ρ σ := rfl
  have hmass (σ : I → Bool) : mass P σ = RandomFrameOpenPath.probability ρ σ := rfl
  simpa only [show 2*k+1+1=2*k+2 by omega,hdiag,hw,hmass] using h

theorem fourier_centered_pair_moment (n : ℕ) [NeZero n] (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (k r : ℕ) :
    (∑ σ : ZMod n → Bool, RandomFrameOpenPath.probability ρ σ *
      ‖normalizedTrace (centeredPair (fourierMatrix n) ρ σ ^ (k+1))‖^(2*r)) ≤
      ((r*(2*k+2) : ℕ) : ℝ)^(2*r*(2*k+2)) / (n:ℝ)^(2*r) := by
  have flat (i j : ZMod n) : ‖fourierMatrix n i j‖ ≤ (1:ℝ)/Real.sqrt (Fintype.card (ZMod n)) := by
    rw [ZMod.card,one_div, ← Real.sqrt_inv]
    apply Real.le_sqrt_of_sq_le
    exact (fourierMatrix_flat n i j).le
  have h := centered_pair_moment (fourierMatrix n) (by convert fourierMatrix_gram n)
    ρ lo hi zero_le_one flat k r
  simp only [ZMod.card,one_pow,mul_one] at h
  convert h using 1
  apply Finset.sum_congr
  · ext; simp
  · intro σ _
    rw [show ZMod.decidableEq n = (fun a b : ZMod n => Classical.propDecidable (a = b))
        from Subsingleton.elim _ _]

end FourierBernoulliTraceMoment

end

end Papers.fourier_ten_percent
