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

public import Papers.fourier_ten_percent.FourierScalarExteriorBatch
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual Bernoulli Schur drift and positive window capture in a common
batch. The fresh law can be gated by the complete prior site history. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarWindowProbability
open Finset Matrix RandomColorOpenPath RandomColorVariance RandomColorCapture
  FourierMatrixConcentrationSites FourierMatrixConcentrationHistory FourierRevealGridProbability
  FourierScalarExteriorBatch FourierScalarRevealSchur FourierScalarRevealPencil FourierBinaryBranch
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I H : Type*} [Fintype I] [Fintype H] [DecidableEq H]

/-- Scalar Schur correction associated with a revealed Bernoulli value. -/
@[expose] def coefficient (ρ t : ℝ) (b : Bool) := (mean ρ t - (atom b-upperEffective ρ t)⁻¹)⁻¹

theorem coefficient_resolvent {ρ t : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (ht : 1 + edge ρ < t) (b : Bool) :
    coefficient ρ t b = ((mean ρ t)-(V ρ (parameter ρ t)-atom b)⁻¹)/(mean ρ t)^2 := by
  let p := parameter ρ t
  let v := V ρ p
  let m := mean ρ t
  let d := atom b-upperEffective ρ t
  have hp := (parameter_correct hρ half ht).1
  obtain ⟨hv,hm,_,he,_,_⟩ := regular_parameters hρ half hp
  have hd : d≠0 := (exterior_pivots hρ half ht b).1
  have hden : 0<1-m*d := (exterior_pivots hρ half ht b).2
  have htarg : 0<v-atom b := by cases b <;> simp [atom,v,p] at * <;> linarith
  have hm0 : m≠0 := hm.ne'
  have hmd : m-d⁻¹≠0 := by
    intro h
    rw [sub_eq_zero.mp h,inv_mul_cancel₀ hd,sub_self] at hden
    exact lt_irrefl _ hden
  have vd : v-atom b = m⁻¹-d := by
    change V ρ p-atom b = (cauchy ρ (V ρ p))⁻¹-(atom b-effective ρ p)
    linarith
  have hr : m*(v-atom b)=1-m*d := by rw [vd,mul_sub,mul_inv_cancel₀ hm0]
  change (m-d⁻¹)⁻¹ = (m-(v-atom b)⁻¹)/m^2
  have factor : m-d⁻¹ = -(m*(v-atom b))/d := by
    apply (eq_div_iff hd).2
    rw [sub_mul,inv_mul_cancel₀ hd]
    linarith
  have rel : m-(v-atom b)⁻¹ = -(m*d)/(v-atom b) := by
    apply (eq_div_iff htarg.ne').2
    rw [sub_mul,inv_mul_cancel₀ htarg.ne']
    linarith
  rw [factor,rel,inv_div]
  field_simp [hm0,htarg.ne']

/-- The two real scalar blocks have mean zero for Bernoulli mass ρ. -/
theorem coefficient_center {ρ t : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2) (ht : 1 + edge ρ < t) :
    (1-ρ)*coefficient ρ t false + ρ*coefficient ρ t true=0 := by
  rw [coefficient_resolvent hρ half ht false,coefficient_resolvent hρ half ht true]
  simp only [atom,Bool.false_eq_true,ite_false,ite_true,sub_zero]
  let v := V ρ (parameter ρ t)
  have eqn : mean ρ t = (1-ρ)*v⁻¹ + ρ*(v-1)⁻¹ := by simp [mean,cauchy,v,div_eq_mul_inv]
  rw [show (1-ρ)*((mean ρ t-v⁻¹)/(mean ρ t)^2) +
    ρ*((mean ρ t-(v-1)⁻¹)/(mean ρ t)^2) =
    (mean ρ t-((1-ρ)*v⁻¹+ρ*(v-1)⁻¹))/(mean ρ t)^2 by ring,←eqn,sub_self,zero_div]

omit [Fintype I] in
private theorem bool_center {ρ t : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (ht : 1 + edge ρ < t) (i : I) :
    ∑ b : Bool, ((selectorLaw I hρ.le (by linarith : ρ≤1)).p i b:ℂ) •
      scalarBlock (coefficient ρ t b) = 0 := by
  have h := congrArg (fun r : ℝ => (r:ℂ)) (coefficient_center hρ half ht)
  push_cast at h
  simp only [Fintype.sum_bool,selectorLaw,captureP,Bool.false_eq_true,ite_false,ite_true,
    scalarBlock,smul_smul,←add_smul,Complex.ofReal_sub,Complex.ofReal_one]
  rw [add_comm,h,zero_smul]

open Classical in
private theorem prob_filter {Ω : Type*} [Fintype Ω] (P : Law I Ω) (g : (I → Ω) → Prop) :
    prob P g = ∑ σ∈univ.filter g,mass P σ := by
  rw [sum_filter]
  apply sum_congr rfl
  intro σ _
  by_cases p : g σ <;> simp [flag,p]

omit [Fintype I] in
/-- The isSome projection of the masked tuple law is the fresh Bernoulli selector. -/
theorem mask_image {Ω : Type*} [Fintype Ω] (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) :
    imageLaw (maskedLaw P lo hi) (fun _ x => x.isSome) = selectorLaw I lo hi := by
  have ext (A B : Law I Bool) (h : ∀ i b,A.p i b=B.p i b) : A=B := by
    cases A; cases B; congr 1; exact funext fun i => funext (h i)
  apply ext
  intro i b
  cases b <;> simp [imageLaw,maskedLaw,selectorLaw,captureP,Fintype.sum_option,←mul_sum,P.total]

/-- Sum of the signed updates contributed by observed sites. -/
@[expose] def signed (F : I → Matrix H Bool ℂ) (ρ t : ℝ) (x : I → Option Bool) : Matrix H H ℂ :=
  ∑ i,update (F i) (fun b => scalarBlock (coefficient ρ t b)) (x i)

/-- Unsigned frame capture on the sites for which a value is present. -/
@[expose] def capture (F : I → Matrix H Bool ℂ) (x : I → Option Bool) : Matrix H H ℂ :=
  selectedCapture F (fun i => (x i).isSome)

/-- A joint finite bound on the signed Schur correction and unsigned capture,
under exactly the common masked tuple law. -/
theorem window_joint_tail (F : I → Matrix H Bool ℂ) {ρ t θ ℓ β C η κ : ℝ}
    (hρ : 0 < ρ) (half : ρ < 1 / 2) (ht : 1 + edge ρ < t) (lo : 0 ≤ θ) (hi : θ ≤ 1)
    (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hc : ∀ b, |coefficient ρ t b| ≤ C)
    (leverage : ∀ i, ‖(F i)ᴴ * F i‖ ≤ ℓ)
    (frame : ((β : ℂ) • (1 : Matrix H H ℂ) - ∑ i, F i * (F i)ᴴ).PosSemidef)
    (p : ℕ) (hp : 0 < p) (hη : 0 < η) (hκ : 0 < κ) :
    prob (maskedLaw (selectorLaw I hρ.le (by linarith : ρ≤1)) lo hi)
      (fun x => η≤‖signed F ρ t x‖ ∨ θ*β+κ ≤ ‖capture F x‖) ≤
      (Fintype.card H:ℝ)*(2*p*((2*C)^2*ℓ*β))^p/η^(2*p) +
      (Fintype.card H:ℝ)*(2*p*(4*ℓ*β))^p/κ^(2*p) := by
  let P := selectorLaw I hρ.le (by linarith : ρ≤1)
  have bound (i : I) (b : Bool) : ‖scalarBlock (coefficient ρ t b)‖ ≤ C := by
    simpa [scalarBlock,norm_smul,Real.norm_eq_abs] using hc b
  refine (prob_union (maskedLaw P lo hi) (fun x => η≤‖signed F ρ t x‖)
    (fun x => θ*β+κ ≤ ‖capture F x‖)).trans (add_le_add ?_ ?_)
  · rw [prob_filter]
    exact masked_norm_tail F P (fun _ b => scalarBlock (coefficient ρ t b))
      (fun _ b => scalar_hermitian _)
          (bool_center hρ half ht) hC hℓ hβ lo hi bound leverage frame p hp hη
  · change prob (maskedLaw P lo hi)
        (fun x => θ*β+κ ≤ ‖selectedCapture F (fun i => (x i).isSome)‖) ≤ _
    rw [prob_image (maskedLaw P lo hi) (fun _ x => x.isSome)
        (fun z => θ*β+κ ≤ ‖selectedCapture F z‖),
      mask_image,prob_filter]
    exact capture_norm_tail F hℓ hβ lo hi leverage frame p hp hκ

end FourierScalarWindowProbability

end

end Papers.fourier_ten_percent
