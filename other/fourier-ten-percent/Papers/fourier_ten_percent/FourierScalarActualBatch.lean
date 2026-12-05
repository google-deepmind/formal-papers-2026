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

public import Papers.fourier_ten_percent.FourierScalarObservedFrame
public import Papers.fourier_ten_percent.FourierScalarSparseAssembly
public import Papers.fourier_ten_percent.FourierScalarWindowCalibration
import Mathlib.Tactic.ByContra

/-! Construct the Schur batch data from the measured old inverse polynomial
and simultaneous fresh capture, drift and paving bounds. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarActualBatch
open Finset Matrix RandomColorOpenPath RandomColorVariance RandomColorSpectralWindow
  FourierScalarWindowProbability FourierMatrixConcentrationHistory FourierScalarObservedFrame
  FourierScalarSparseAssembly FourierScalarRevealPencil FourierScalarRevealGrid
  FourierScalarExteriorBatch FourierScalarRevealSchur FourierBinaryBranch
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ}

/-- Hermiticity of the pencil reconstructed from the observed history. -/
theorem oldHerm (U : Matrix I I ℂ) (r : Record I J) (ρ t : ℝ) :
    (historyA U r (upperEffective ρ t) t).IsHermitian :=
  history_herm U r (upperEffective ρ t) t

/-- Compress the inverse approximation polynomial to the columns eligible for revelation. -/
@[expose] def polynomial (U : Matrix I I ℂ) (r : Record I J) (ρ t K : ℝ) (k : ℕ) :=
  let E := eligible U r
  Eᴴ * spectral (oldHerm U r ρ t) (fun z => inverseTest K z k) * E

/-- The window frames and off-site polynomial compression determined by the old history. -/
@[expose]
def observedMatrices (U : Matrix I I ℂ) (r : Record I J) (ρ t K g : ℝ) (k : ℕ) : OldMatrices I :=
  let h := oldHerm U r ρ t
  let E := eligible U r
  ⟨Fintype.card (FourierScalarWindowChart.Inside h g),
    atSite (FourierScalarWindowChart.F h g E),
        FourierScalarWindowCalibration.offSite (polynomial U r ρ t K k)⟩

/-- Calibration radius combining inverse approximation, capture, and paving errors. -/
@[expose] def calRadius (q : Budget) (K g d : ℝ) (k : ℕ) :=
  2*((1-g^2/K^2)^k/g)+(q.theta*q.frameBound+q.capture)*(Real.sqrt k/K)+(4*q.pavingTolerance+4*d)

/-- Turn old eigenvalue and inverse-polynomial comparisons and the three
successful fresh numerical tests into the calibrated chart of the literal
clock update. In particular Schur data is constructed, not postulated. -/
theorem actual_batch (q : Budget) {ρ t b K g d : ℝ} (k : ℕ) (τ : I → Fin (J + 1) × Bool)
    (j : ℕ) (U : Matrix I I ℂ) (hρ : 0 < ρ) (half : ρ < 1 / 2) (ht : 1 + edge ρ < t)
    (hg : 0 < g) (hgK : g ≤ K) (hbg : b ≤ g) (hd : 0 ≤ d)
    (eig : ∀ i, |(oldHerm U (past τ j) ρ t).eigenvalues i| ≤ K)
    (hE : ‖eligible U (past τ j)‖ ^ 2 ≤ 2)
    (diag : ∀ a c i, ((past τ j) i).isNone →
      ‖polynomial U (past τ j) ρ t K k (a, i) (c, i) -
        (mean ρ t : ℂ) * (1 : Matrix Bool Bool ℂ) a c‖ ≤ d)
    (coeff : ∀ a, |coefficient ρ t a| ≤ q.coeffBound)
    (small : calRadius q K g d k * q.coeffBound < 1)
    (budget : (q.theta * q.frameBound + q.capture) *
      ((q.coeffBound / (1 - calRadius q K g d k * q.coeffBound)) *
          calRadius q K g d k * q.coeffBound) + q.drift ≤ b)
    (good : ¬fails q (observedMatrices U (past τ j) ρ t K g k) ρ t
      (fun i => newTuple j (τ i))) :
    Nonempty (BatchData U τ j ρ t b) := by
  let r := past τ j
  let h := oldHerm U r ρ t
  let E := eligible U r
  let E' := subBatch E τ j
  let P := polynomial U r ρ t K k
  let W := FourierScalarWindowChart.F h g E
  let x := fun i => newTuple j (τ i)
  let cap := q.theta*q.frameBound+q.capture
  let α := calRadius q K g d k
  change ¬((q.drift≤‖signed (atSite W) ρ t x‖ ∨ cap≤‖capture (atSite W) x‖) ∨
    4*q.pavingTolerance≤‖FourierPavingReductionBlocks.siteRestrict
      (FourierScalarWindowCalibration.offSite P) (fun i => (x i).isSome)‖) at good
  obtain ⟨hw,hp⟩ := not_or.mp good
  obtain ⟨hs,hc⟩ := not_or.mp hw
  have FF : FourierScalarWindowChart.F h g E'=subBatch W τ j := window_subBatch h g E τ j
  have cg : ‖FourierScalarWindowChart.F h g E'‖^2 ≤ cap := by
    rw [FF,← norm_gram,frameGram]
    exact (lt_of_not_ge hc).le
  have sd : ‖∑ i : Batch τ j,
      ((FourierScalarWindowChart.F h g E').submatrix id (fun a => (a,i))) *
      scalarBlock ((mean ρ t-(siteDelta τ (upperEffective ρ) j t i)⁻¹)⁻¹) *
      ((FourierScalarWindowChart.F h g E').submatrix id (fun a => (a,i)))ᴴ‖ ≤ q.drift := by
    rw [FF,frameDrift]
    exact (lt_of_not_ge hs).le
  let embedding : Batch τ j ↪ I := Function.Embedding.subtype _
  have on (i : Batch τ j) : (x (embedding i)).isSome=true := by
    simp [x,embedding,newTuple,i.property]
  have hd' (a c : Bool) (i : Batch τ j) :
      ‖P (a,embedding i) (c,embedding i) - (mean ρ t:ℂ)*(1:Matrix Bool Bool ℂ) a c‖ ≤ d :=
    diag a c i.val (by simp [past,record,i.property])
  have hc' :=
      FourierScalarWindowCalibration.calibrate h hg hgK eig E embedding (fun i => (x i).isSome)
    on k hd hE cg P rfl hd' (lt_of_not_ge hp).le
  have α0 : 0 ≤ α := (norm_nonneg _).trans hc'
  have cg0 : 0 ≤ cap := (sq_nonneg _).trans cg
  refine ⟨{
    outsideDim := Fintype.card (FourierScalarWindowChart.Outside h g)
    windowDim := Fintype.card (FourierScalarWindowChart.Inside h g)
    Q := FourierScalarWindowChart.Q h g
    unit_left := FourierScalarWindowChart.unit_left h g
    unit_right := FourierScalarWindowChart.unit_right h g
    O := FourierScalarWindowChart.O h g
    W := FourierScalarWindowChart.W h g
    outside_unit := FourierScalarWindowChart.outside_unit h g hg.le
    outside_herm := FourierScalarWindowChart.outside_herm h g
    window_herm := FourierScalarWindowChart.window_herm h g
    chart := ?_
    G := FourierScalarWindowChart.G h g E'
    F := FourierScalarWindowChart.F h g E'
    columns := ?_
    calibrationRadius := α
    inverseCap := q.coeffBound
    driftCap := q.drift
    calibration := hc'
    inverse_radius := fun i => coeff (τ i.val).2
    cap_nonneg := q.hCoeff
    small := small
    drift := sd
    capture_budget := ?_
    pivot_gap := ?_
    outside_gap := FourierScalarWindowChart.outside_gap h g hbg }⟩
  · rw [← history_to_pencil U τ j (upperEffective ρ) t]
    exact FourierScalarWindowChart.chart h g
  · rw [← frame_subBatch U τ j]
    exact FourierScalarWindowChart.columns h g E'
  · apply le_trans _ budget
    exact add_le_add (mul_le_mul_of_nonneg_right cg (mul_nonneg
      (mul_nonneg (div_nonneg q.hCoeff (sub_nonneg.mpr small.le)) α0) q.hCoeff)) le_rfl
  · intro i
    let v := mean ρ t-(siteDelta τ (upperEffective ρ) j t i)⁻¹
    have piv := exterior_pivots hρ half ht (τ i.val).2
    have vn : v≠0 := by
      intro hz
      have hm : mean ρ t=(atom (τ i.val).2-upperEffective ρ t)⁻¹ := sub_eq_zero.mp hz
      have hh := piv.2
      rw [hm,inv_mul_cancel₀ piv.1,sub_self] at hh
      exact lt_irrefl _ hh
    have hpos := abs_pos.mpr vn
    have cr : |v|⁻¹≤q.coeffBound := by
      simpa only [v, siteDelta, coefficient, ← abs_inv] using coeff (τ i.val).2
    have one : 1 ≤ |v| * q.coeffBound := by
      rw [←mul_inv_cancel₀ hpos.ne']
      exact mul_le_mul_of_nonneg_left cr hpos.le
    change α < |v|
    by_contra! no
    have no' := mul_le_mul_of_nonneg_right no q.hCoeff
    exact (not_le_of_gt small) (one.trans no')

end FourierScalarActualBatch

end

end Papers.fourier_ten_percent
