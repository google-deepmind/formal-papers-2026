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

public import Papers.fourier_ten_percent.FourierScalarWindowProbability
public import Papers.fourier_ten_percent.FourierPavingReductionBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Joint conditional probability of the three sparse reveal tests. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarFreshBatch
open Matrix Finset RandomColorOpenPath RandomColorVariance FourierRevealGridProbability
  FourierScalarWindowProbability FourierMatrixConcentrationSites FourierPavingReductionBlocks
  FourierScalarExteriorBatch FourierBinaryBranch
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

/-- The event that the signed drift, captured mass, or off-site restriction exceeds its bound. -/
@[expose] def bad (F : I → Matrix H Bool ℂ) (A : Matrix (Bool × I) (Bool × I) ℂ)
    (ρ t θ β η κ u : ℝ) (x : I → Option Bool) : Prop :=
  (η≤‖signed F ρ t x‖ ∨ θ*β+κ ≤ ‖capture F x‖) ∨
    4*u ≤ ‖siteRestrict A (fun i => (x i).isSome)‖

/-- The sum of the three tail bounds for the bad event of a fresh batch. -/
@[expose] def error (d n p : ℕ) (θ ℓ β C η κ μ K u s t : ℝ) : ℝ :=
  ((d:ℝ)*(2*p*((2*C)^2*ℓ*β))^p/η^(2*p) + (d:ℝ)*(2*p*(4*ℓ*β))^p/κ^(2*p)) +
  4*(8*K * ((n:ℝ)*(2*p*(4*(θ*K^2+s)*K^2))^p/t^(2*p) +
    (n:ℝ)*(2*p*(4*μ^2*K^2))^p/s^(2*p))/u)

theorem fresh_probability (F : I → Matrix H Bool ℂ) (A : Matrix (Bool × I) (Bool × I) ℂ)
    {ρ t θ ℓ β C η κ μ K u σ v : ℝ}
    (hρ : 0 < ρ) (half : ρ < 1 / 2) (ht : 1 + edge ρ < t) (lo : 0 ≤ θ) (hi : θ ≤ 1)
    (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hc : ∀ b, |coefficient ρ t b| ≤ C)
    (leverage : ∀ i, ‖(F i)ᴴ * F i‖ ≤ ℓ)
    (frame : ((β : ℂ) • (1 : Matrix H H ℂ) - ∑ i, F i * (F i)ᴴ).PosSemidef)
    (p : ℕ) (hp : 0 < p) (hη : 0 < η) (hκ : 0 < κ)
    (diag : ∀ a b i, A (a, i) (b, i) = 0) (entries : ∀ a b i j, ‖A (a, i) (b, j)‖ ≤ μ)
    (op : ‖A‖ ≤ K) (hu : 0 < u) (hσ : 0 < σ) (hv : 0 < v)
    (threshold : θ * K ^ 2 + v ≤ (u / 8) ^ 2) :
    prob (maskedLaw (selectorLaw I hρ.le (by linarith : ρ≤1)) lo hi)
      (bad F A ρ t θ β η κ u) ≤
      error (Fintype.card H) (Fintype.card I) p θ ℓ β C η κ μ K u σ v := by
  let P := selectorLaw I hρ.le (by linarith : ρ≤1)
  change prob (maskedLaw P lo hi) (fun x => (_ ∨ _) ∨ _) ≤ _ + _
  apply (prob_union _ _ _).trans (add_le_add (window_joint_tail F hρ half ht lo hi hℓ hβ hC
    hc leverage frame p hp hη hκ) ?_)
  rw [prob_image (maskedLaw P lo hi) (fun _ x => x.isSome)
    (fun z => 4*u ≤ ‖siteRestrict A z‖), mask_image]
  have actual := block_paving A diag entries op lo hi hu hσ hv threshold p hp
  simp only [Fintype.card_bool,Nat.cast_ofNat,show (2:ℝ)^2=4 by norm_num,
    prob,flag,FourierPavingReduction.mean,FourierPavingReduction.tail] at actual ⊢
  convert actual using 2
  · ext; simp
  · ring

theorem gate_preserves_bad {J : ℕ} (r : I → Option (Fin (J + 1) × Bool))
    (F : I → Matrix H Bool ℂ) (A : Matrix (Bool × I) (Bool × I) ℂ)
    (inactiveF : ∀ i, (r i).isSome → F i = 0)
    (inactiveA : ∀ a b i j, ((r i).isSome ∨ (r j).isSome) → A (a, i) (b, j) = 0)
    (ρ t θ β η κ u : ℝ) (x : I → Option Bool) :
    bad F A ρ t θ β η κ u (fun i => gate r i (x i)) ↔ bad F A ρ t θ β η κ u x := by
  have drift : signed F ρ t (fun i => gate r i (x i))=signed F ρ t x := by
    apply sum_congr rfl
    intro i _
    cases h : r i with
    | none => simp [gate,h]
    | some a =>
      have hF := inactiveF i (by simp [h])
      cases hx : x i <;> simp [gate,h,hF,update]
  have cap : capture F (fun i => gate r i (x i))=capture F x := by
    apply sum_congr rfl
    intro i _
    cases h : r i with
    | none => simp [gate,h]
    | some a =>
      have hF := inactiveF i (by simp [h])
      cases hx : x i <;> simp [gate,h,hF,hx]
  have pave : siteRestrict A (fun i => (gate r i (x i)).isSome) =
      siteRestrict A (fun i => (x i).isSome) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    cases hi : r i <;> cases hj : r j
    · simp [siteRestrict,FourierPavingReduction.restrict,gate,hi,hj]
    all_goals
      have z := inactiveA a b i j (by simp [hi,hj])
      simp [siteRestrict,FourierPavingReduction.restrict,gate,hi,hj,z]
  simp only [bad,drift,cap,pave]

end FourierScalarFreshBatch

end

end Papers.fourier_ten_percent
