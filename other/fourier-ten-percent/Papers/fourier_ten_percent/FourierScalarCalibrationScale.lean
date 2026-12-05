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

public import Papers.fourier_ten_percent.FourierScalarActualBatch
public import Papers.fourier_ten_percent.FourierRevelationRates
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform calibration and barrier displacement at the logarithmic sparse
revelation scales. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarCalibrationScale
open Filter FourierRevelationRates FourierScalarActualBatch FourierScalarSparseAssembly

/-- Grid displacement factor used to absorb the calibration error at scale C. -/
def displacement (C : ℝ) := 1+78*C^2

theorem displacement_pos (C : ℝ) : 0<displacement C := by unfold displacement; positivity

theorem invLog_mono {n e f : ℕ} (hn : 1 ≤ L n) (ef : e ≤ f) : invLog f n ≤ invLog e n :=
  one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hn) _) (pow_le_pow_right₀ hn ef)

/-- The cutoff degree bound gives the operator cap for same-selector paving. -/
theorem degree_operator {K D : ℝ} (hK : 0 < K) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ D*Real.log (L n) → 4*(Real.sqrt k/K)≤L n := by
  filter_upwards [polynomial_op_cap (4*Real.sqrt D/K)] with n bound
  intro k hk
  have h := Real.sqrt_le_sqrt hk
  rw [Real.sqrt_mul hD] at h
  calc
    _ ≤ 4*((Real.sqrt D*Real.sqrt (Real.log (L n)))/K) := by gcongr
    _ = (4*Real.sqrt D/K)*Real.sqrt (Real.log (L n)) := by ring
    _ ≤ _ := bound

/-- The radius times the inverse pivot is at most one half. The capture and
calibration terms therefore fit in a single step of size (1+78C²)/log(n)^18. -/
theorem schur_schedule {C K g : ℝ} (hC : 0 ≤ C) (hg : 0 < g) (hgK : g ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ (q : Budget) (k : ℕ),
      q.theta=invLog 16 n → q.frameBound=2 → q.coeffBound=C →
      q.pavingTolerance=invLog 2 n → q.capture=invLog 16 n → q.drift=invLog 18 n →
      (1-g^2/K^2)^k/g ≤ invLog 2 n → 4*(Real.sqrt k/K)≤L n →
      let α := calRadius q K g (invLog 2 n) k
      α*q.coeffBound<1 ∧ (q.theta*q.frameBound+q.capture)*
        ((q.coeffBound/(1-α*q.coeffBound))*α*q.coeffBound)+q.drift≤displacement C*invLog 18 n := by
  filter_upwards [log_grows.eventually_ge_atTop (max 1 (26*C)),parameters] with n large pars
  intro q k hθ hβ hc hu hκ hη approximation op
  let α := calRadius q K g (invLog 2 n) k
  let ε := invLog 2 n
  let θ := invLog 16 n
  have hn : 1≤L n := (le_max_left _ _).trans large
  have hCbound : 26*C≤L n := (le_max_right _ _).trans large
  have hL := zero_lt_one.trans_le hn
  have hK := hg.trans_le hgK
  have hθp : 0≤θ := pars.1.le
  have hεp : 0≤ε := pars.2.2.1.le
  have ecap : θ*L n≤ε := by
    have id : θ*L n = invLog 15 n := by dsimp [θ,invLog]; field_simp
    rw [id]; exact invLog_mono hn (by decide)
  have cap : q.theta*q.frameBound+q.capture=3*θ := by rw [hθ,hβ,hκ]; dsimp [θ]; ring
  have sqrtK : 0≤Real.sqrt k/K := div_nonneg (Real.sqrt_nonneg _) hK.le
  have cterm : (q.theta*q.frameBound+q.capture)*(Real.sqrt k/K) ≤ 3*ε := calc
    _ ≤ (3*θ)*L n := by rw [cap]; gcongr; linarith
    _ ≤ _ := by linarith
  have radius : α≤13*ε := by
    dsimp only [α,calRadius]
    rw [hu]
    dsimp [ε] at cterm ⊢
    linarith
  have nz : 0≤1-g^2/K^2 := sub_nonneg.mpr
    ((div_le_one (sq_pos_of_pos hK)).mpr (pow_le_pow_left₀ hg.le hgK 2))
  have ha : 0≤α := by
    dsimp only [α,calRadius]
    rw [cap,hu]
    have hpow := pow_nonneg nz k
    dsimp only [ε] at hεp
    positivity
  have heds : 26*C*ε≤1 := by
    dsimp only [ε,invLog]
    rw [←mul_div_assoc]
    apply (div_le_one (pow_pos hL _)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hL.le]
  have hsmall : α*C≤1/2 := by nlinarith [mul_le_mul_of_nonneg_right radius hC]
  have hd : 0<1-α*C := by linarith
  have cinv : C/(1-α*C)≤2*C := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsmall hC]
  change α*q.coeffBound<1 ∧ _
  rw [hc]
  refine ⟨by linarith,?_⟩
  change (q.theta*q.frameBound+q.capture)*((C/(1-α*C))*α*C)+q.drift≤_
  rw [cap,hη]
  calc
    _ ≤ (3*θ)*((2*C)*(13*ε)*C)+invLog 18 n := by gcongr
    _ = displacement C * invLog 18 n := by
      have prod : θ*ε=invLog 18 n := pars.2.2.2.2
      rw [←prod]
      unfold displacement
      ring

end FourierScalarCalibrationScale

end

end Papers.fourier_ten_percent
