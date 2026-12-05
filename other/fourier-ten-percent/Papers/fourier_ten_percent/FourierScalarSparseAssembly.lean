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

public import Papers.fourier_ten_percent.FourierScalarFreshBatch
import Mathlib.Tactic.Bound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A finite tail on the actual permanent Bernoulli selector with all three
conditional batch probabilities discharged. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarSparseAssembly
open Finset Matrix RandomColorOpenPath RandomColorVariance RandomDenseCompression
  FourierMatrixConcentrationSites FourierMatrixConcentrationHistory FourierRevealGridProbability
  FourierScalarWindowProbability FourierScalarFreshBatch FourierScalarExteriorBatch
  FourierScalarRevealGrid FourierBinaryBranch
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ}

/-- Uniform scales of one sparse-revelation run. -/
structure Budget where
  /-- Probability that an eligible site enters the fresh batch. -/
  theta : ℝ
  /-- Uniform upper bound on the squared operator norm of a site frame. -/
  leverage : ℝ
  /-- Upper frame bound for all eligible sites together. -/
  frameBound : ℝ
  /-- Uniform bound on the absolute Bernoulli correction coefficients. -/
  coeffBound : ℝ
  /-- Tolerance for the signed update in the spectral window. -/
  drift : ℝ
  /-- Tolerance for the unsigned contribution of the sampled sites. -/
  capture : ℝ
  /-- Upper bound on the magnitude of an entry of the old polynomial matrix. -/
  entry : ℝ
  /-- Upper bound on the operator norm of the old polynomial matrix. -/
  operator : ℝ
  /-- Norm threshold in the random principal restriction estimate. -/
  pavingTolerance : ℝ
  /-- Column energy threshold used in the restriction estimate. -/
  colEnergy : ℝ
  /-- Row energy threshold used in the restriction estimate. -/
  rowEnergy : ℝ
  /-- Trace moment order used in the probability bounds. -/
  order : ℕ
  hOrder : 0<order
  hTheta : 0≤theta
  hTheta' : theta≤1
  hLeverage : 0≤leverage
  hFrame : 0≤frameBound
  hCoeff : 0≤coeffBound
  hDrift : 0<drift
  hCapture : 0<capture
  hOperator : 0≤operator
  hPave : 0<pavingTolerance
  hCol : 0<colEnergy
  hRow : 0<rowEnergy
  threshold : theta*operator^2+rowEnergy ≤ (pavingTolerance/8)^2

/-- Fresh-batch error bound for a square problem of dimension n. -/
@[expose] def Budget.error (q : Budget) (n : ℕ) :=
  FourierScalarFreshBatch.error n n q.order q.theta q.leverage q.frameBound q.coeffBound q.drift
    q.capture q.entry q.operator q.pavingTolerance q.colEnergy q.rowEnergy

private theorem error_dim_mono (q : Budget) {d n : ℕ} (h : d ≤ n) :
    FourierScalarFreshBatch.error d n q.order q.theta q.leverage q.frameBound q.coeffBound q.drift
      q.capture q.entry q.operator q.pavingTolerance q.colEnergy q.rowEnergy ≤ q.error n := by
  have hℓ := q.hLeverage
  have hβ := q.hFrame
  have hδ := q.hDrift.le
  have hκ := q.hCapture.le
  have hd : (d:ℝ) ≤ n := by exact_mod_cast h
  unfold Budget.error FourierScalarFreshBatch.error
  gcongr

theorem Budget.error_nonneg (q : Budget) (n : ℕ) : 0≤q.error n := by
  have hℓ := q.hLeverage
  have hβ := q.hFrame
  have hδ := q.hDrift.le
  have hκ := q.hCapture.le
  have hK := q.hOperator
  have hu := q.hPave.le
  have hθ := q.hTheta
  have hs := q.hCol.le
  have ht := q.hRow.le
  unfold Budget.error FourierScalarFreshBatch.error
  positivity

/-- Observables computed before the next clock batch rings. -/
structure OldMatrices (I : Type*) where
  /-- Dimension of the old spectral window. -/
  windowDim : ℕ
  /-- Pair of columns at each site expressed in the old spectral window. -/
  frame : I → Matrix (Fin windowDim) Bool ℂ
  /-- Old inverse-polynomial observable, indexed by basis and site. -/
  poly : Matrix (Bool × I) (Bool × I) ℂ

/-- These are deterministic tests of the old configuration and its projection
and inverse-polynomial observables. No estimate involving a fresh mask occurs here. -/
structure OldBounds (q : Budget) (ρ t : ℝ) (r : I → Option (Fin (J + 1) × Bool))
    (a : OldMatrices I) : Prop where
  dim : a.windowDim ≤ Fintype.card I
  coeff : ∀ c, |coefficient ρ t c| ≤ q.coeffBound
  leverage : ∀ i, ‖(a.frame i)ᴴ*a.frame i‖ ≤ q.leverage
  frame : ((q.frameBound:ℂ) • (1:Matrix (Fin a.windowDim) (Fin a.windowDim) ℂ) -
    ∑ i,a.frame i*(a.frame i)ᴴ).PosSemidef
  diagonal : ∀ b c i,a.poly (b,i) (c,i)=0
  entries : ∀ b c i j, ‖a.poly (b,i) (c,j)‖ ≤ q.entry
  op : ‖a.poly‖ ≤ q.operator
  inactiveFrame : ∀ i,(r i).isSome → a.frame i=0
  inactivePoly : ∀ b c i j,((r i).isSome ∨ (r j).isSome) → a.poly (b,i) (c,j)=0

/-- Failure predicate for a fresh batch given the old matrices and their budget. -/
@[expose] def fails (q : Budget) (a : OldMatrices I) (ρ t : ℝ) :=
  bad a.frame a.poly ρ t q.theta q.frameBound q.drift q.capture q.pavingTolerance

theorem gated_tail (q : Budget) {ρ t : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2) (ht : 1 + edge ρ < t)
    (r : I → Option (Fin (J + 1) × Bool)) (a : OldMatrices I)
    (ok : OldBounds q ρ t r a) :
    prob (maskedLaw (selectorLaw I hρ.le (by linarith : ρ≤1)) q.hTheta q.hTheta')
      (fun x => fails q a ρ t (fun i => gate r i (x i))) ≤ q.error (Fintype.card I) := by
  have eq (x : I → Option Bool) : fails q a ρ t (fun i => gate r i (x i)) ↔ fails q a ρ t x :=
    gate_preserves_bad r a.frame a.poly ok.inactiveFrame ok.inactivePoly _ _ _ _ _ _ _ x
  simp_rw [eq]
  have z := fresh_probability a.frame a.poly hρ half ht q.hTheta q.hTheta' q.hLeverage q.hFrame
    q.hCoeff ok.coeff ok.leverage ok.frame q.order q.hOrder q.hDrift q.hCapture
        ok.diagonal ok.entries
    ok.op q.hPave q.hCol q.hRow q.threshold
  exact z.trans (by simpa only [Fintype.card_fin] using error_dim_mono q ok.dim)

/-- A finite bound for the literal principal norm under the Bernoulli-ρ
product law. Only the probability of the old tests and the deterministic
conversion of successful numerical tests to the spectral chart are inputs. -/
theorem explicit_principal_tail (q : Budget) {ρ s b : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2)
    {U : Matrix I I ℂ} (hU : U ∈ unitary (Matrix I I ℂ)) (hb : 0 ≤ b)
    (inside : 1 + edge ρ < grid s b J 0)
    (mat : Fin J → (I → Option (Fin (J + 1) × Bool)) → OldMatrices I)
    (localGood : Fin J → (I → Option (Fin (J + 1) × Bool)) → Prop)
    (δ : Fin J → ℝ)
    (oldBound : ∀ j, prob (imageLaw (clockLaw (selectorLaw I hρ.le (by linarith : ρ ≤ 1))
      q.hTheta q.hTheta' J) (fun _ => record j.val)) (fun r => ¬localGood j r) ≤ δ j)
    (bounds : ∀ j r, localGood j r → OldBounds q ρ (grid s b J (j.val + 1)) r (mat j r))
    (calibrate : ∀ (τ : I → Fin (J + 1) × Bool) (j : Fin J),
      let r := fun i => record j.val (τ i)
      let x := fun i => newTuple j.val (τ i)
      let t := grid s b J (j.val + 1)
      localGood j r → ¬fails q (mat j r) ρ t x → Nonempty (BatchData U τ j.val ρ t b)) :
    prob (selectorLaw I hρ.le (by linarith : ρ≤1)) (fun σ => s-1 < principalNorm U (selected σ)) ≤
      (Fintype.card I:ℝ)*(1-q.theta)^J +
        ∑ k : Fin J × Bool,(δ k.1+q.error (Fintype.card I)) := by
  let oldBad (j : Fin J) (r : I → Option (Fin (J+1) × Bool)) := ¬localGood j r
  let freshBad (j : Fin J) (r : I → Option (Fin (J+1) × Bool)) :=
    fails q (mat j r) ρ (grid s b J (j.val+1))
  apply principal_upper_tail _ hU hρ half q.hTheta q.hTheta' hb inside oldBad freshBad δ
    (fun _ => q.error (Fintype.card I)) (fun _ => q.error_nonneg _) oldBound
  · intro j r good
    have h : localGood j r := not_not.mp good
    have ht : 1+edge ρ < grid s b J (j.val+1) := by
      have hp := mul_nonneg hb (show 0≤(j.val:ℝ)+1 by positivity)
      unfold grid at *
      push_cast at *
      linarith
    exact gated_tail q hρ half ht r (mat j r) (bounds j r h)
  · intro τ j success
    have parts := not_or.mp success
    exact calibrate τ j (not_not.mp parts.1) parts.2

end FourierScalarSparseAssembly

end

end Papers.fourier_ten_percent
