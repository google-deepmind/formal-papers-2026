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

public import Papers.fourier_ten_percent.FourierMatrixConcentrationExchange
public import Papers.fourier_ten_percent.RandomColorCapture
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Conditional square bounds for replacing one sample at a compressed site. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierMatrixConcentrationSites
open Matrix Finset RandomColorOpenPath RandomColorVariance
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I D H Ω : Type*} [Fintype I] [Fintype D] [Fintype H] [Fintype Ω]
variable [DecidableEq D] [DecidableEq H]

/-- A bound on the sum over sites of the conditional squared change under a
fresh independent replacement at one site. The previous sample can be arbitrary. -/
theorem compressed_replacement_cap (F : I → Matrix H D ℂ) (P : Law I Ω)
    (T : I → Ω → Matrix D D ℂ) (herm : ∀ i x, (T i x).IsHermitian)
    {C ℓ β : ℝ} (hℓ : 0 ≤ ℓ) (cap : ∀ i x, ‖T i x‖ ≤ C)
    (leverage : ∀ i, ‖(F i)ᴴ * F i‖ ≤ ℓ)
    (capture : ((β : ℂ) • (1 : Matrix H H ℂ) - ∑ i, F i * (F i)ᴴ).PosSemidef)
    (σ : I → Ω) :
    (((((2*C)^2*ℓ*β : ℝ):ℂ) • (1:Matrix H H ℂ)) -
      ∑ i, ∑ x, (P.p i x:ℂ) •
        (F i*T i (σ i)*(F i)ᴴ - F i*T i x*(F i)ᴴ)^2).PosSemidef := by
  let T' i x := T i (σ i) - T i x
  let u := (2*C)^2*ℓ
  let S := ∑ i, F i * (F i)ᴴ
  let V i := ∑ x, (P.p i x:ℂ) • (F i*T' i x*(F i)ᴴ)^2
  have bound (i : I) (x : Ω) : ‖T' i x‖ ≤ 2*C :=
    (norm_sub_le _ _).trans (by linarith [cap i (σ i),cap i x])
  have part := positive_sum (fun i => (u:ℂ) • (F i*(F i)ᴴ) - V i)
    (fun i => site_variance (F i) P i (T' i)
      (fun x => (herm i (σ i)).sub (herm i x)) (bound i) (leverage i))
  rw [sum_sub_distrib,←smul_sum] at part
  have rest := nonnegative_smul capture (mul_nonneg (sq_nonneg (2*C)) hℓ)
  change ((u:ℂ) • ((β:ℂ) • 1 - S)).PosSemidef at rest
  rw [smul_sub,smul_smul] at rest
  have both := rest.add part
  change (((u:ℂ)*(β:ℂ)) • (1:Matrix H H ℂ) - (u:ℂ) • S +
    ((u:ℂ) • S - ∑ i,V i)).PosSemidef at both
  rw [show ((u:ℂ)*(β:ℂ)) • (1:Matrix H H ℂ) - (u:ℂ) • S +
    ((u:ℂ) • S - ∑ i,V i) = ((u:ℂ)*(β:ℂ)) • (1:Matrix H H ℂ) - ∑ i,V i by abel] at both
  simpa only [V,T',u,Matrix.mul_sub,Matrix.sub_mul,Complex.ofReal_mul] using both

/-- The conditional bound for the signed update with the literal Bernoulli
mask. Zeroing the matrices of ineligible sites permits arbitrary fixed histories. -/
theorem masked_replacement_cap (F : I → Matrix H D ℂ) (P : Law I Ω)
    (T : I → Ω → Matrix D D ℂ) (herm : ∀ i x, (T i x).IsHermitian)
    {C ℓ β θ : ℝ} (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (cap : ∀ i x, ‖T i x‖ ≤ C) (leverage : ∀ i, ‖(F i)ᴴ * F i‖ ≤ ℓ)
    (capture : ((β : ℂ) • (1 : Matrix H H ℂ) - ∑ i, F i * (F i)ᴴ).PosSemidef)
    (σ : I → Option Ω) :
    (((((2*C)^2*ℓ*β : ℝ):ℂ) • (1:Matrix H H ℂ)) -
      ∑ i, ∑ x, ((maskedLaw P hθ hθ').p i x:ℂ) •
        (update (F i) (T i) (σ i) - update (F i) (T i) x)^2).PosSemidef := by
  let T' (i : I) : Option Ω → Matrix D D ℂ := fun x => x.elim 0 (T i)
  have he (i : I) (x : Option Ω) : (T' i x).IsHermitian := by
    cases x with
    | none => exact isHermitian_zero
    | some x => exact herm i x
  have hc (i : I) (x : Option Ω) : ‖T' i x‖ ≤ C := by
    cases x with
    | none => simpa [T'] using hC
    | some x => exact cap i x
  have form (i : I) (x : Option Ω) : F i*T' i x*(F i)ᴴ = update (F i) (T i) x := by
    cases x <;> simp [T',update]
  simpa only [form] using
    compressed_replacement_cap F (maskedLaw P hθ hθ') T' he hℓ hc leverage capture σ


open FourierMatrixConcentrationExchange RandomColorCapture

open Classical in
/-- The probability bound for the actual signed, independently masked sum,
conditional on any fixed history satisfying the displayed frame bounds. -/
theorem masked_norm_tail (F : I → Matrix H D ℂ) (P : Law I Ω)
    (T : I → Ω → Matrix D D ℂ) (herm : ∀ i x, (T i x).IsHermitian)
    (center : ∀ i, ∑ x, (P.p i x : ℂ) • T i x = 0)
    {C ℓ β θ t : ℝ} (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (cap : ∀ i x, ‖T i x‖ ≤ C) (leverage : ∀ i, ‖(F i)ᴴ * F i‖ ≤ ℓ)
    (capture : ((β : ℂ) • (1 : Matrix H H ℂ) - ∑ i, F i * (F i)ᴴ).PosSemidef)
    (p : ℕ) (hp : 0 < p) (ht : 0 < t) :
    (∑ σ ∈ univ.filter (fun σ => t ≤ ‖∑ i, update (F i) (T i) (σ i)‖),
      mass (maskedLaw P hθ hθ') σ) ≤
      (Fintype.card H:ℝ) * (2*p*((2*C)^2*ℓ*β))^p / t^(2*p) := by
  classical
  exact operatorNormTail (maskedLaw P hθ hθ') (fun i => update (F i) (T i))
    (fun i => update_hermitian _ _ (herm i))
    (fun i => masked_center P hθ hθ' _ _ i (center i))
    (mul_nonneg (mul_nonneg (sq_nonneg _) hℓ) hβ)
    (masked_replacement_cap F P T herm hC hℓ hθ hθ' cap leverage capture) p hp ht

/-- The product law of a common Bernoulli selector on the site set. -/
@[expose] def selectorLaw (I : Type*) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) : Law I Bool where
  p _ := captureP θ
  nonneg _ b := by cases b <;> simp [captureP,hθ,sub_nonneg.mpr hθ']
  total _ := by simp [captureP]

/-- Sum the positive capture matrices of selected sites. -/
@[expose] def selectedCapture (F : I → Matrix H D ℂ) (σ : I → Bool) : Matrix H H ℂ :=
  ∑ i, if σ i then F i*(F i)ᴴ else 0

private def captureCoefficient (D : Type*) [DecidableEq D] (θ : ℝ) (b : Bool) : Matrix D D ℂ :=
  (((if b then 1 else 0)-θ:ℝ):ℂ) • (1:Matrix D D ℂ)

omit [Fintype H] [DecidableEq H] in
private theorem capture_form (F : Matrix H D ℂ) (θ : ℝ) (b : Bool) :
    F * captureCoefficient D θ b * Fᴴ = difference F θ b := by
  simp [captureCoefficient,difference,Matrix.mul_smul,Matrix.smul_mul]

open Classical in
/-- The probability that a Bernoulli selector captures more than its mean cap
plus a deviation. There is no independence assumption between columns of one site. -/
theorem capture_norm_tail (F : I → Matrix H D ℂ) {ℓ β θ t : ℝ}
    (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (leverage : ∀ i, ‖(F i)ᴴ * F i‖ ≤ ℓ)
    (capture : ((β : ℂ) • (1 : Matrix H H ℂ) - ∑ i, F i * (F i)ᴴ).PosSemidef)
    (p : ℕ) (hp : 0 < p) (ht : 0 < t) :
    (∑ σ ∈ univ.filter (fun σ => θ*β+t ≤ ‖selectedCapture F σ‖),
      mass (selectorLaw I hθ hθ') σ) ≤
      (Fintype.card H:ℝ) * (2*p*(4*ℓ*β))^p / t^(2*p) := by
  classical
  let P := selectorLaw I hθ hθ'
  let T := captureCoefficient D θ
  have herm (i : I) (b : Bool) : (T b).IsHermitian := by
    unfold T captureCoefficient IsHermitian
    simp [conjTranspose_smul]
  have cap (i : I) (b : Bool) : ‖T b‖ ≤ 1 := by
    have idcap : ‖(1:Matrix D D ℂ)‖ ≤ (1:ℝ) := by
      nontriviality Matrix D D ℂ
      simp
    have coeff : |(if b then 1 else 0)-θ| ≤ 1 := by
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        apply abs_le.mpr <;> constructor <;> linarith
    rw [show T b = (((if b then 1 else 0)-θ:ℝ):ℂ) • (1:Matrix D D ℂ) by rfl,
      norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul coeff idcap (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have squareCap (σ : I → Bool) :
      ((((4*ℓ*β : ℝ):ℂ) • (1:Matrix H H ℂ)) -
        squareSum P (fun i => difference (F i) θ) σ).PosSemidef := by
    have bound := compressed_replacement_cap F P (fun _ => T) herm hℓ cap leverage capture σ
    simpa only [squareSum,T,capture_form,mul_one,show (2:ℝ)^2=4 by norm_num] using bound
  have sampled := operatorNormTail P (fun i => difference (F i) θ)
    (fun i b => by
      rw [←capture_form]
      change (F i * T b * (F i)ᴴ).IsHermitian
      unfold IsHermitian
      simp only [conjTranspose_mul,conjTranspose_conjTranspose,(herm i b).eq, Matrix.mul_assoc])
    (fun i => capture_mean_zero _ _) (by positivity : 0≤4*ℓ*β) squareCap p hp ht
  apply le_trans _ sampled
  apply sum_le_sum_of_subset_of_nonneg _ (fun σ _ _ => mass_nonneg P σ)
  intro σ hσ
  have h := (mem_filter.mp hσ).2
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  let S := ∑ i,F i*(F i)ᴴ
  have scap : ‖S‖ ≤ β := norm_le_of_psd_cap
    (positive_sum _ (fun i => posSemidef_self_mul_conjTranspose (F i))) hβ capture
  have mcap : ‖(θ:ℂ) • S‖ ≤ θ*β := by
    rw [norm_smul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left scap hθ
  have dec : selectedCapture F σ =
      sampleSum (fun i => difference (F i) θ) σ + (θ:ℂ) • S := by
    simp only [selectedCapture,sampleSum,S,smul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases σ i <;> simp only [difference,Bool.false_eq_true,ite_false,ite_true,
      Complex.ofReal_sub,Complex.ofReal_zero,Complex.ofReal_one,←add_smul,
          sub_add_cancel,one_smul,zero_smul]
  rw [dec] at h
  have triangle := norm_add_le (sampleSum (fun i => difference (F i) θ) σ) ((θ:ℂ) • S)
  linarith


end FourierMatrixConcentrationSites

end

end Papers.fourier_ten_percent
