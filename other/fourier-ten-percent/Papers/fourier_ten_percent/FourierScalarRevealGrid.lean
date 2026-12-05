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

public import Papers.fourier_ten_percent.FourierRevealGridProbability
public import Papers.fourier_ten_percent.FourierScalarRevealPencil
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The upper staircase on the shared scalar Fourier reveal-clock space. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarRevealGrid
open Finset Matrix RandomHermitianBorder RandomHermitianGap RandomColorBarrier
  FourierScalarRevealPencil FourierRevealGridProbability FourierBinaryBranch
  FourierMatrixConcentrationHistory RandomColorOpenPath RandomColorVariance RandomDenseCompression
open scoped Matrix Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Grid point at stage j, with spacing b and terminal point s at stage J. -/
@[expose] def grid (s b : ℝ) (J j : ℕ) := s-b*((J:ℝ)-j)

/-- Positive inertia is zero after the last batch whenever the same-shift
upper comparisons hold. The effective color and the initial count use the
explicit exterior Bernoulli branch. -/
theorem upper_telescope {U : Matrix I I ℂ} (unit : U ∈ unitary (Matrix I I ℂ))
    {J : ℕ} (τ : I → Fin (J + 1) × Bool) {ρ s b : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hb : 0 ≤ b) (inside : 1 + edge ρ < grid s b J 0)
    (step : ∀ j : Fin J, let t := grid s b J (j.val+1)
      npos (pencil_hermitian U τ (upperEffective ρ) (j.val+1) t) ≤
      npos (shift_hermitian (pencil_hermitian U τ (upperEffective ρ) j.val t) b)) :
    npos (pencil_hermitian U τ (upperEffective ρ) J s)=0 := by
  let e := upperEffective ρ
  have pos (j : ℕ) : grid s b J j ∈ Set.Ioi (1+edge ρ) := by
    have non := mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) j)
    change 1+edge ρ < _
    unfold grid at inside ⊢
    push_cast at inside
    nlinarith
  have zero (j : ℕ) (hj : j≤J) : npos (pencil_hermitian U τ e j (grid s b J j))=0 := by
    induction j with
    | zero => exact initial_npos unit τ e _ (upperEffective_initial hρ half inside).le
    | succ j ih =>
      have stride : grid s b J j + b ≤ grid s b J (j+1) := by unfold grid; push_cast; linarith
      have cut := absorb_upper (pencil_hermitian U τ e j)
        (pencil_slope U τ e j (upperEffective_antitone hρ half))
        (pos j) (pos (j+1)) hb stride
      have localStep := step ⟨j,by omega⟩
      dsimp only at localStep
      exact Nat.eq_zero_of_le_zero ((localStep.trans cut).trans_eq (ih (by omega)))
  simpa [grid,e] using zero J le_rfl

/-- Set of sites where the Boolean selector is true. -/
@[expose] def selected (σ : I → Bool) : Finset I := univ.filter fun i => σ i

/-- Sum of the two selected coordinate projections shifted by minus s. -/
@[expose] def target (U : Matrix I I ℂ) (s : ℝ) (σ : I → Bool) : Matrix I I ℂ :=
  shift (coordP (selected σ) + Uᴴ * coordP (selected σ) * U) (-s)

theorem target_hermitian (U : Matrix I I ℂ) (s : ℝ) (σ : I → Bool) :
    (target U s σ).IsHermitian := by
  have h : (coordP (selected σ)).IsHermitian := by
    unfold IsHermitian
    ext i j
    by_cases he : i=j <;> simp [he,Ne.symm,coordP_apply,conjTranspose_apply]
  exact shift_hermitian (h.add (isHermitian_conjTranspose_mul_mul _ h)) _

/-- A finite error bound for the strict exterior inertia of the literal
permanent selector and the unitary-conjugated copy of that same selector.
The remaining one-stage input is an upper comparison on successful tests. -/
theorem exterior_inertia_tail (P : Law I Bool) {U : Matrix I I ℂ}
    (unit : U ∈ unitary (Matrix I I ℂ)) {J : ℕ} {ρ s b θ : ℝ}
    (hρ : 0 < ρ) (half : ρ < 1 / 2) (lo : 0 ≤ θ) (hi : θ ≤ 1) (hb : 0 ≤ b)
    (inside : 1 + edge ρ < grid s b J 0)
    (oldBad : Fin J → (I → Option (Fin (J + 1) × Bool)) → Prop)
    (freshBad : Fin J → (I → Option (Fin (J + 1) × Bool)) → (I → Option Bool) → Prop)
    (δ η : Fin J → ℝ) (hη : ∀ k, 0 ≤ η k)
    (oldBound : ∀ k, prob (imageLaw (clockLaw P lo hi J) (fun _ => record k.val)) (oldBad k) ≤ δ k)
    (freshBound : ∀ k r, ¬oldBad k r → prob (maskedLaw P lo hi)
      (fun x => freshBad k r (fun i => gate r i (x i))) ≤ η k)
    (localStep : ∀ (τ : I → Fin (J + 1) × Bool) (j : Fin J),
      ¬(oldBad j (fun i => record j.val (τ i)) ∨
        freshBad j (fun i => record j.val (τ i)) (fun i => newTuple j.val (τ i))) →
      let t := grid s b J (j.val + 1)
      npos (pencil_hermitian U τ (upperEffective ρ) (j.val + 1) t) ≤
      npos (shift_hermitian (pencil_hermitian U τ (upperEffective ρ) j.val t) b)) :
    prob P (fun σ => npos (target_hermitian U s σ)≠0) ≤
      (Fintype.card I:ℝ)*(1-θ)^J + ∑ k : Fin J × Bool,(δ k.1+η k.1) := by
  apply grid_failure P lo hi J (fun k => oldBad k.1) (fun k => freshBad k.1)
    (fun k => δ k.1) (fun k => η k.1) (fun k => hη k.1)
    (fun k => oldBound k.1) (fun k => freshBound k.1)
    (fun σ => npos (target_hermitian U s σ)=0)
  intro τ done good
  have zero := upper_telescope unit τ hρ half hb inside (fun j => localStep τ j (good (j,true)))
  have eq : pencil U τ (upperEffective ρ) J s = target U s (fun i => (τ i).2) :=
    final_eq U τ (upperEffective ρ) s done
  have transport {M N : Matrix I I ℂ} (eq : M=N) (hm : M.IsHermitian) (hn : N.IsHermitian) :
      npos hm = npos hn := by subst N; rfl
  exact (transport eq _ _).symm.trans zero

end FourierScalarRevealGrid

end

end Papers.fourier_ten_percent
