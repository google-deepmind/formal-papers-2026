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

public import Papers.fourier_ten_percent.FourierScalarRevealNorm
public import Papers.fourier_ten_percent.FourierScalarRevealSchur
public import Papers.fourier_ten_percent.FourierScalarRevealGrid
public import Papers.fourier_ten_percent.RandomColorOneBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sparse upper-edge barriers for the two scalar projections. The local
input is a complementary resolvent compression, a signed drift and the
capture of the actual site frame. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarExteriorBatch
open Finset Matrix RandomHermitianBorder RandomHermitianGap RandomColorBarrier
  FourierScalarRevealPencil FourierScalarRevealGrid FourierScalarRevealSchur
  FourierRevealGridProbability FourierBinaryBranch FourierMatrixConcentrationHistory
  RandomColorOpenPath RandomColorVariance
open scoped Matrix Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ}

/-- The Bernoulli Cauchy transform evaluated at the exterior branch parameter. -/
@[expose] def mean (ρ t : ℝ) := cauchy ρ (V ρ (parameter ρ t))

/-- Above the sparse edge the effective atom lies strictly between the two real
atoms. Both signed pivots satisfy the exterior positivity condition. -/
theorem exterior_pivots {ρ t : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2) (hs : 1 + edge ρ < t) (c : Bool) :
    (atom c-upperEffective ρ t)≠0 ∧ 0<1-mean ρ t*(atom c-upperEffective ρ t) := by
  let p := parameter ρ t
  have hp := (parameter_correct hρ half hs).1
  obtain ⟨hv,hm,_,he,_,_⟩ := regular_parameters hρ half hp
  have hp0 : 0<p := (Real.sqrt_nonneg _).trans_lt hp
  have hvar : 0<variance ρ := mul_pos hρ (by linarith : 0<1-ρ)
  have hsq := Real.sq_sqrt hvar.le
  have root : Real.sqrt (variance ρ) < 1-ρ := by
    have h1 : 0<1-ρ := by linarith
    have h2 : variance ρ<(1-ρ)^2 := by unfold variance; nlinarith
    nlinarith [Real.sqrt_nonneg (variance ρ)]
  have small : variance ρ / p < 1-ρ := by
    apply (div_lt_iff₀ hp0).mpr
    nlinarith [mul_lt_mul_of_pos_left hp (show 0<1-ρ by linarith),
      mul_lt_mul_of_pos_right root (Real.sqrt_pos.mpr hvar)]
  have lo : 0<upperEffective ρ t := add_pos hρ (div_pos hvar hp0)
  have hi : upperEffective ρ t < 1 := by
    change ρ+variance ρ/p<1
    linarith
  have hv' : atom c < V ρ p := by cases c <;> simp [atom] <;> linarith
  constructor
  · cases c <;> simp only [atom,Bool.false_eq_true,ite_false,ite_true,zero_sub] <;> linarith
  · change 0<1-cauchy ρ (V ρ p)*(atom c-effective ρ p)
    rw [←he]
    have h := mul_pos hm (sub_pos.mpr hv')
    have hi' := mul_inv_cancel₀ hm.ne'
    nlinarith

/-- One old spectral chart and the three bounded quantities on its newly
selected columns, conditional on the current finite sample. -/
structure BatchData (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool) (j : ℕ) (ρ t b : ℝ) where
  /-- Number of exterior spectral coordinates. -/
  outsideDim : ℕ
  /-- Number of spectral coordinates in the window. -/
  windowDim : ℕ
  /-- The unitary change of basis from spectral to original coordinates. -/
  Q : Matrix I (Fin outsideDim ⊕ Fin windowDim) ℂ
  unit_left : Q*Qᴴ=1
  unit_right : Qᴴ*Q=1
  /-- The restriction of the old pencil to the exterior spectral coordinates. -/
  O : Matrix (Fin outsideDim) (Fin outsideDim) ℂ
  /-- The window block of the old pencil in this basis. -/
  W : Matrix (Fin windowDim) (Fin windowDim) ℂ
  outside_unit : IsUnit O
  outside_herm : O.IsHermitian
  window_herm : W.IsHermitian
  chart : Qᴴ*pencil U τ (upperEffective ρ) j t*Q=direct O W
  /-- Exterior components of the columns arriving in this batch. -/
  G : Matrix (Fin outsideDim) (Bool × Batch τ j) ℂ
  /-- Window components of the columns arriving in this batch. -/
  F : Matrix (Fin windowDim) (Bool × Batch τ j) ℂ
  columns : Qᴴ * siteFrame U τ j=stack G F
  /-- Bound on the error in the compressed exterior inverse. -/
  calibrationRadius : ℝ
  /-- Uniform bound on the inverse scalar reference blocks. -/
  inverseCap : ℝ
  /-- Bound on the signed sum of the window contributions. -/
  driftCap : ℝ
  calibration :
    ‖Gᴴ*O⁻¹*G+(mean ρ t:ℂ) • 1‖≤calibrationRadius
  inverse_radius : ∀ i : Batch τ j,
    |(mean ρ t-(siteDelta τ (upperEffective ρ) j t i)⁻¹)⁻¹| ≤ inverseCap
  cap_nonneg : 0 ≤ inverseCap
  small : calibrationRadius*inverseCap<1
  drift :
    ‖∑ k : Batch τ j,
      (F.submatrix id (fun i => (i,k))) *
      scalarBlock ((mean ρ t-(siteDelta τ (upperEffective ρ) j t k)⁻¹)⁻¹) *
      (F.submatrix id (fun i => (i,k)))ᴴ‖≤driftCap
  capture_budget :
      ‖F‖^2*((inverseCap/(1-calibrationRadius*inverseCap))*calibrationRadius*inverseCap)+
    driftCap≤b
  pivot_gap : ∀ i : Batch τ j,
      calibrationRadius < |mean ρ t-(siteDelta τ (upperEffective ρ) j t i)⁻¹|
  outside_gap : ∀ i,b < |outside_herm.eigenvalues i|

private theorem block_affine {K : Type*} [DecidableEq K] (m : ℝ) (d : K → ℝ) :
    blockDiagonal (fun i => scalarBlock (m-(d i)⁻¹)) =
      blockDiagonal (fun i => scalarBlock (-(d i)⁻¹)) +
        (m:ℂ) • (1:Matrix (Bool×K) (Bool×K) ℂ) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : i=j <;> by_cases q : a=b <;>
    simp [h,q,scalarBlock,blockDiagonal_apply]; ring

private theorem block_cap {K : Type*} [Fintype K] [DecidableEq K] (d : K → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, |d i| ≤ L) : ‖blockDiagonal (fun i => scalarBlock (d i))‖≤L := by
  have h := RandomColorOneBasis.norm_all_values (D:=Bool) (id:K→K)
    Function.surjective_id (fun i => scalarBlock (d i))
  change ‖blockDiagonal (fun i => scalarBlock (d i))‖=‖fun i => scalarBlock (d i)‖ at h
  rw [h,pi_norm_le_iff_of_nonneg hL]
  intro i
  simpa [scalarBlock,norm_smul,Real.norm_eq_abs] using hc i

/-- The actual pencil step follows from the calibrated chart and the scalar
exterior branch; no positive-inertia comparison is assumed. -/
theorem batch_upper {U : Matrix I I ℂ} {τ : I → Fin (J + 1) × Bool}
    {j : ℕ} {ρ t b : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2) (ht : 1 + edge ρ < t)
    (d : BatchData U τ j ρ t b) :
    npos (pencil_hermitian U τ (upperEffective ρ) (j+1) t) ≤
    npos (shift_hermitian (pencil_hermitian U τ (upperEffective ρ) j t) b) := by
  let δ := siteDelta τ (upperEffective ρ) j t
  let m := mean ρ t
  let := d.outside_unit.invertible
  have he := pencil_step_frame U τ (upperEffective ρ) j t
  have hstep : pencil U τ (upperEffective ρ) (j+1) t =
      pencil U τ (upperEffective ρ) j t +
      siteFrame U τ j * blockDiagonal (fun i => scalarBlock (δ i)) * (siteFrame U τ j)ᴴ := by
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
  have hcal :
      ‖auxiliarySchur d.O d.G (blockDiagonal (fun i => scalarBlock (-(δ i)⁻¹))) -
        blockDiagonal (fun i => scalarBlock (m-(δ i)⁻¹))‖≤d.calibrationRadius := by
    rw [block_affine]
    unfold auxiliarySchur
    rw [show blockDiagonal (fun i => scalarBlock (-(δ i)⁻¹))-d.Gᴴ*d.O⁻¹*d.G-
      (blockDiagonal (fun i => scalarBlock (-(δ i)⁻¹))+(m:ℂ) • 1) =
      -(d.Gᴴ*d.O⁻¹*d.G+(m:ℂ) • 1) by abel,norm_neg]
    exact d.calibration
  exact upper_step (pencil_hermitian U τ (upperEffective ρ) j t)
    (pencil_hermitian U τ (upperEffective ρ) (j+1) t) (siteFrame U τ j) δ m
    (fun i => (exterior_pivots hρ half ht (τ i.val).2).1)
    (fun i => (exterior_pivots hρ half ht (τ i.val).2).2) hstep
    d.Q d.unit_left d.unit_right d.O d.W d.outside_herm d.window_herm d.chart
    d.G d.F d.columns hcal (block_cap _ d.cap_nonneg d.inverse_radius)
    d.small d.drift d.capture_budget d.pivot_gap d.outside_gap


/-- A finite conditional upper-edge theorem. Starting with probability estimates
for local polynomial, paving, and window tests and their numerical consequences
in the spectral chart, it returns a tail for the *fully exposed* inertia. -/
theorem calibrated_inertia_tail (P : Law I Bool) {U : Matrix I I ℂ}
    (unit : U ∈ unitary (Matrix I I ℂ)) {ρ s b θ : ℝ}
    (hρ : 0 < ρ) (half : ρ < 1 / 2) (lo : 0 ≤ θ) (hi : θ ≤ 1) (hb : 0 ≤ b)
    (inside : 1 + edge ρ < grid s b J 0)
    (oldBad : Fin J → (I → Option (Fin (J + 1) × Bool)) → Prop)
    (freshBad : Fin J → (I → Option (Fin (J + 1) × Bool)) → (I → Option Bool) → Prop)
    (δ η : Fin J → ℝ) (hη : ∀ k, 0 ≤ η k)
    (oldBound : ∀ k, prob (imageLaw (clockLaw P lo hi J) (fun _ => record k.val)) (oldBad k) ≤ δ k)
    (freshBound : ∀ k r, ¬oldBad k r → prob (maskedLaw P lo hi)
      (fun x => freshBad k r (fun i => gate r i (x i))) ≤ η k)
    (data : ∀ (τ : I → Fin (J + 1) × Bool) (j : Fin J),
      ¬(oldBad j (fun i => record j.val (τ i)) ∨
        freshBad j (fun i => record j.val (τ i)) (fun i => newTuple j.val (τ i))) →
      Nonempty (BatchData U τ j.val ρ (grid s b J (j.val + 1)) b)) :
    prob P (fun σ => npos (target_hermitian U s σ)≠0) ≤
      (Fintype.card I:ℝ)*(1-θ)^J + ∑ k : Fin J × Bool,(δ k.1+η k.1) := by
  apply exterior_inertia_tail P unit hρ half lo hi hb inside oldBad freshBad δ
      η hη oldBound freshBound
  intro τ j h
  apply batch_upper hρ half _ (Classical.choice (data τ j h))
  unfold grid at *
  have hp := mul_nonneg hb (show 0≤(j.val:ℝ)+1 by positivity)
  push_cast at *
  linarith

/-- For the original selector law, the literal principal norm has a finite
upper tail controlled by the stage budgets and the terminal exposure failure. -/
theorem principal_upper_tail (P : Law I Bool) {U : Matrix I I ℂ}
    (unit : U ∈ unitary (Matrix I I ℂ)) {ρ s b θ : ℝ}
    (hρ : 0 < ρ) (half : ρ < 1 / 2) (lo : 0 ≤ θ) (hi : θ ≤ 1) (hb : 0 ≤ b)
    (inside : 1 + edge ρ < grid s b J 0)
    (oldBad : Fin J → (I → Option (Fin (J + 1) × Bool)) → Prop)
    (freshBad : Fin J → (I → Option (Fin (J + 1) × Bool)) → (I → Option Bool) → Prop)
    (δ η : Fin J → ℝ) (hη : ∀ k, 0 ≤ η k)
    (oldBound : ∀ k, prob (imageLaw (clockLaw P lo hi J) (fun _ => record k.val)) (oldBad k) ≤ δ k)
    (freshBound : ∀ k r, ¬oldBad k r → prob (maskedLaw P lo hi)
      (fun x => freshBad k r (fun i => gate r i (x i))) ≤ η k)
    (data : ∀ (τ : I → Fin (J + 1) × Bool) (j : Fin J),
      ¬(oldBad j (fun i => record j.val (τ i)) ∨
        freshBad j (fun i => record j.val (τ i)) (fun i => newTuple j.val (τ i))) →
      Nonempty (BatchData U τ j.val ρ (grid s b J (j.val + 1)) b)) :
    prob P (fun σ => s-1 < RandomDenseCompression.principalNorm U (selected σ)) ≤
      (Fintype.card I:ℝ)*(1-θ)^J + ∑ k : Fin J × Bool,(δ k.1+η k.1) := by
  have zeroTail := calibrated_inertia_tail P unit hρ half lo hi hb inside
    oldBad freshBad δ η hη oldBound freshBound data
  apply le_trans _ zeroTail
  apply prob_mono
  intro σ failure zero
  have hedge : 0≤edge ρ := by unfold edge; positivity
  have hs : 1≤s := by
    have neg := mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) J)
    simp [grid] at inside
    linarith
  have bounded := FourierScalarRevealNorm.principal_le_of_zero_inertia U unit (selected σ) hs zero
  exact (not_lt_of_ge bounded) failure

end FourierScalarExteriorBatch

end

end Papers.fourier_ten_percent
