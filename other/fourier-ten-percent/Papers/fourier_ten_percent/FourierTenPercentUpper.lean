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
public import Papers.fourier_ten_percent.FourierRevelationRates
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Budget the total displacement of the upper-inertia barrier at density 1/10. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierTenPercentUpper

open Filter
open FourierRevelationRates FourierScalarRevealGrid FourierBinaryBranch

/-- The accumulated drift of the logarithmic schedule is eventually smaller
than every positive margin, even with any fixed prefactor in the step size. -/
theorem barrier_displacement (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * invLog 18 n * (batchCount A n : ℝ) < ε := by
  let B := C*(A+3)
  have hb : B < ε * (B/ε + 1) := by
    have eq : ε * (B/ε + 1) = B + ε := by field_simp
    linarith
  filter_upwards [log_grows.eventually_ge_atTop 1,
    log_grows.eventually_ge_atTop (B/ε + 1)] with n hL hn
  have hp : 0 < L n := by linarith
  have hpow : 1 ≤ L n^17 := one_le_pow₀ hL
  have hr := Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0≤A+2)
    (pow_nonneg hp.le 17))
  have hcount : (batchCount A n:ℝ) ≤ (A+3)*L n^17 := by
    change (⌈(A+2)*L n^17⌉₊:ℝ) ≤ _
    linarith
  have hinv : 0≤C*invLog 18 n := mul_nonneg hC
    (one_div_nonneg.mpr (pow_nonneg hp.le _))
  calc
    _ ≤ C * invLog 18 n * ((A+3)*L n^17) := mul_le_mul_of_nonneg_left hcount hinv
    _ = B/L n := by
      dsimp [B, invLog]
      rw [show (18:ℕ)=17+1 by decide, pow_succ]
      field_simp
    _ < ε := (div_lt_iff₀ hp).2 (hb.trans_le (mul_le_mul_of_nonneg_left hn hε.le))

/-- At a final cutoff 8/5+ε for the additive pencil, the first grid point
stays at least ε/2 above the exterior edge of the 10% reference model. -/
theorem first_grid_margin (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1+edge (1/10) + ε/2 <
      grid (8/5+ε) (C * invLog 18 n) (batchCount A n) 0 := by
  filter_upwards [barrier_displacement A C hA hC (show 0<ε/2 by positivity)] with n h
  simp only [one_tenth_edge, grid, Nat.cast_zero, sub_zero]
  linarith

open FourierRevealGridProbability FourierMatrixConcentrationHistory
  FourierMatrixConcentrationSites FourierScalarRevealPencil RandomDenseCompression
      RandomColorVariance
open scoped Matrix Matrix.Norms.L2Operator

/-- The independent site law for the same 10% selector on both axes. -/
@[expose] def tenthLaw (n : ℕ) : RandomColorOpenPath.Law (ZMod n) Bool :=
  selectorLaw (ZMod n) (θ := 1/10) (by norm_num) (by norm_num)

/-- The actual DFT norm at the 3/5 edge plus a positive margin. The
probability budget and the numerical batch chart are explicit hypotheses. -/
theorem principal_upper_tail (n J : ℕ) [NeZero n] {ε b θ : ℝ}
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (hb : 0 ≤ b)
    (start : 8 / 5 < grid (8 / 5 + ε) b J 0)
    (oldBad : Fin J → (ZMod n → Option (Fin (J + 1) × Bool)) → Prop)
    (freshBad : Fin J → (ZMod n → Option (Fin (J + 1) × Bool)) →
      (ZMod n → Option Bool) → Prop)
    (δ η : Fin J → ℝ) (hη : ∀ k, 0 ≤ η k)
    (oldBound : ∀ k, prob
      (imageLaw (clockLaw (tenthLaw n) lo hi J) (fun _ => record k.val))
      (oldBad k) ≤ δ k)
    (freshBound : ∀ k r, ¬oldBad k r → prob (maskedLaw (tenthLaw n) lo hi)
      (fun x => freshBad k r (fun i => gate r i (x i))) ≤ η k)
    (data : ∀ (τ : ZMod n → Fin (J + 1) × Bool) (j : Fin J),
      ¬(oldBad j (fun i => record j.val (τ i)) ∨
        freshBad j (fun i => record j.val (τ i)) (fun i => newTuple j.val (τ i))) →
      Nonempty (FourierScalarExteriorBatch.BatchData (fourierMatrix n) τ j.val (1 / 10)
        (grid (8 / 5 + ε) b J (j.val + 1)) b)) :
    prob (tenthLaw n) (fun σ => 3/5+ε < principalNorm (fourierMatrix n) (selected σ)) ≤
      (n:ℝ)*(1-θ)^J + ∑ k : Fin J × Bool, (δ k.1+η k.1) := by
  have inner : 1+edge (1/10) < grid (8/5+ε) b J 0 := by
    rw [one_tenth_edge]
    linarith
  have bound := FourierScalarExteriorBatch.principal_upper_tail (tenthLaw n)
    (fourierMatrix_unitary n) (by norm_num : (0:ℝ)<1/10)
    (by norm_num : (1/10:ℝ)<1/2) lo hi hb inner
    oldBad freshBad δ η hη oldBound freshBound data
  convert bound using 1
  · congr 1
    funext σ
    congr 1
    ring
  · rw [ZMod.card]


end FourierTenPercentUpper

end

end Papers.fourier_ten_percent
