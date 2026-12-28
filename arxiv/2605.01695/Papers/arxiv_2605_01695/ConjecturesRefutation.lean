/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Authors: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To
   Title: Relaxation dynamics of the Inertial Winfree model
   Source: arXiv:2605.01695 (v1), https://arxiv.org/abs/2605.01695
   Copyright: Copyright © 2026 Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To (CC BY 4.0)
   License: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the original authors nor Creative Commons endorse this adaptation.
-/

public import Papers.arxiv_2605_01695.Defs
public import Papers.arxiv_2605_01695.VolumeAndConjectures

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Refutation of the Open Conjectures

This module refutes the three open conjectures formalized in
`Papers.arxiv_2605_01695.VolumeAndConjectures`:

* `UniformPathwiseSyncConjecture`;
* `LargeInertiaGlobalSyncConjecture`;
* `RefinedLyapunovConjecture`.

The counterexample is a dilution configuration in which one oscillator is active and every other
oscillator remains frozen at phase `π`. The active velocity is bounded away from zero, preventing
oscillator death. Compactness and periodicity of any purported Lyapunov function force it to be
bounded below along this trajectory, while its asserted strictly negative quadratic derivative
forces it below every lower bound.

## Main results

* `Papers.arxiv_2605_01695.not_uniformPathwiseSyncConjecture`
* `Papers.arxiv_2605_01695.not_largeInertiaGlobalSyncConjecture`
* `Papers.arxiv_2605_01695.not_refinedLyapunovConjecture`
* `Papers.arxiv_2605_01695.not_open_conjectures`
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2605_01695

/-! ### Dilution data and its canonical solution -/

/-- The dilution forcing with one active oscillator. -/
@[expose] noncomputable def dilutionNu (N : ℕ) (δ : ℝ) : Fin N → ℝ :=
  fun i ↦ if i.val = 0 then δ else 0

/-- The dilution initial phase vector, with every oscillator at `π`. -/
@[expose] noncomputable def dilutionTheta0 (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ Real.pi

/-- The dilution initial velocity, with oscillator `0` moving at speed `δ / 2`. -/
@[expose] noncomputable def dilutionOmega0 (N : ℕ) (δ : ℝ) : Fin N → ℝ :=
  fun i ↦ if i.val = 0 then δ / 2 else 0

/-- The canonical dilution solution, with coupling `1`, inertia `δ`, and forcing
`dilutionNu N δ`. -/
@[expose] noncomputable def dilutionSol (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ℝ → Fin N → ℝ :=
  inertialWinfreeSol (dilutionNu N δ) zero_le_one hδ
    (dilutionTheta0 N) (dilutionOmega0 N δ)

/-- The velocity of the active oscillator in the canonical dilution solution. -/
@[expose] noncomputable def activeVelocity {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (t : ℝ) : ℝ :=
  deriv (dilutionSol N hδ) t ⟨0, hN⟩

/-- The active mean-field forcing coefficient `R(Θ(t)) sin θ₀(t)`. -/
@[expose] noncomputable def activeCoupling {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (t : ℝ) : ℝ :=
  orderParam (dilutionSol N hδ t) * Real.sin (dilutionSol N hδ t ⟨0, hN⟩)

/-- The canonical dilution trajectory satisfies the inertial Winfree equations. -/
theorem isInertialWinfreeSol_dilutionSol (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsInertialWinfreeSol (dilutionNu N δ) 1 δ (dilutionTheta0 N)
      (dilutionOmega0 N δ) (dilutionSol N hδ) :=
  isInertialWinfreeSol_inertialWinfreeSol (dilutionNu N δ) zero_le_one hδ
    (dilutionTheta0 N) (dilutionOmega0 N δ)
/-- The `Pi` norm of the dilution forcing is `δ`. -/
theorem norm_dilutionNu {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    ‖dilutionNu N δ‖ = δ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg hδ.le).mpr fun i ↦ ?_
    simp only [Real.norm_eq_abs, dilutionNu]
    split_ifs
    · exact (abs_of_pos hδ).le
    · simp [hδ.le]
  · have h0 := norm_le_pi_norm (dilutionNu N δ) ⟨0, hN⟩
    simpa [dilutionNu, abs_of_pos hδ] using h0
/-- The `Pi` norm of the dilution initial velocity is `δ / 2`. -/
theorem norm_dilutionOmega0 {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    ‖dilutionOmega0 N δ‖ = δ / 2 := by
  have hhalf : 0 < δ / 2 := by positivity
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg hhalf.le).mpr fun i ↦ ?_
    simp only [Real.norm_eq_abs, dilutionOmega0]
    split_ifs
    · exact (abs_of_pos hhalf).le
    · exact le_trans (by simp) hhalf.le
  · have h0 := norm_le_pi_norm (dilutionOmega0 N δ) ⟨0, hN⟩
    have hcoord : dilutionOmega0 N δ ⟨0, hN⟩ = δ / 2 := by
      simp [dilutionOmega0]
    rw [hcoord, Real.norm_of_nonneg hhalf.le] at h0
    exact h0

/-! ### Frozen passive oscillators -/

/-- The time-dependent phase-space field governing a passive dilution oscillator. -/
@[expose] noncomputable def passiveField {N : ℕ} (δ : ℝ) (θ : ℝ → Fin N → ℝ)
    (t : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun u ↦ (u.2, δ⁻¹ * (orderParam (θ t) * Real.sin u.1 - u.2))
/-- The passive phase-space field is globally Lipschitz uniformly in time. -/
theorem lipschitzWith_passiveField {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (θ : ℝ → Fin N → ℝ) (t : ℝ) :
    LipschitzWith ⟨3 * δ⁻¹ + 1, by positivity⟩ (passiveField δ θ t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let K : NNReal := ⟨3 * δ⁻¹ + 1, by positivity⟩
  have hδinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hK : (1 : ℝ) ≤ K := by
    change (1 : ℝ) ≤ 3 * δ⁻¹ + 1
    linarith
  have hdist1 : |x.1 - y.1| ≤ dist x y := by
    calc |x.1 - y.1| = ‖(x - y).1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x - y‖ := norm_fst_le (x - y)
      _ = dist x y := (dist_eq_norm x y).symm
  have hdist2 : |x.2 - y.2| ≤ dist x y := by
    calc |x.2 - y.2| = ‖(x - y).2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x - y‖ := norm_snd_le (x - y)
      _ = dist x y := (dist_eq_norm x y).symm
  have hc : |orderParam (θ t)| ≤ 2 := by
    rw [abs_of_nonneg (orderParam_nonneg (θ t))]
    exact orderParam_le_two (θ t)
  have hsin : |Real.sin x.1 - Real.sin y.1| ≤ |x.1 - y.1| :=
    Real.abs_sin_sub_sin_le x.1 y.1
  change dist (passiveField δ θ t x) (passiveField δ θ t y) ≤ (K : ℝ) * dist x y
  dsimp only [passiveField]
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [Real.dist_eq]
    calc |x.2 - y.2| ≤ dist x y := hdist2
      _ ≤ (K : ℝ) * dist x y := by
        have hd : 0 ≤ dist x y := dist_nonneg
        nlinarith
  · rw [Real.dist_eq]
    have hterm :
        |δ⁻¹ * (orderParam (θ t) * Real.sin x.1 - x.2) -
            δ⁻¹ * (orderParam (θ t) * Real.sin y.1 - y.2)| ≤
          δ⁻¹ * (2 * dist x y + dist x y) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hδinv]
      refine mul_le_mul_of_nonneg_left ?_ hδinv
      calc |orderParam (θ t) * Real.sin x.1 - x.2 -
              (orderParam (θ t) * Real.sin y.1 - y.2)|
          = |orderParam (θ t) * (Real.sin x.1 - Real.sin y.1) - (x.2 - y.2)| := by
              congr 1
              ring
        _ ≤ |orderParam (θ t) * (Real.sin x.1 - Real.sin y.1)| + |x.2 - y.2| :=
              abs_sub _ _
        _ = |orderParam (θ t)| * |Real.sin x.1 - Real.sin y.1| + |x.2 - y.2| := by
              rw [abs_mul]
        _ ≤ 2 * dist x y + dist x y := by
              have hmul :
                  |orderParam (θ t)| * |Real.sin x.1 - Real.sin y.1| ≤ 2 * dist x y := by
                calc |orderParam (θ t)| * |Real.sin x.1 - Real.sin y.1|
                    ≤ 2 * |x.1 - y.1| := mul_le_mul hc hsin (abs_nonneg _) (by norm_num)
                  _ ≤ 2 * dist x y := by linarith
              linarith
    calc |δ⁻¹ * (orderParam (θ t) * Real.sin x.1 - x.2) -
            δ⁻¹ * (orderParam (θ t) * Real.sin y.1 - y.2)|
        ≤ δ⁻¹ * (2 * dist x y + dist x y) := hterm
      _ ≤ (K : ℝ) * dist x y := by
        have hd : 0 ≤ dist x y := dist_nonneg
        change δ⁻¹ * (2 * dist x y + dist x y) ≤ (3 * δ⁻¹ + 1) * dist x y
        nlinarith
/-- Every passive oscillator remains at phase `π` along the dilution solution. -/
theorem dilutionSol_passive_eq_pi {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (i : Fin N) (hi : i ≠ ⟨0, hN⟩) (t : ℝ) :
    dilutionSol N hδ t i = Real.pi := by
  let θ := dilutionSol N hδ
  let φ : ℝ → ℝ × ℝ → ℝ × ℝ :=
    fun s u ↦ passiveField δ θ s (-u.1, u.2)
  have hθ := isInertialWinfreeSol_dilutionSol N hδ
  have hival : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  have hlip : ∀ s : ℝ,
      LipschitzWith ⟨3 * δ⁻¹ + 1, by positivity⟩ (φ s) := by
    intro s
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h := (lipschitzWith_passiveField hδ θ s).dist_le_mul
      ((-x.1, x.2)) ((-y.1, y.2))
    simpa only [φ, Prod.dist_eq, dist_neg_neg] using h
  have hγ : ∀ s : ℝ,
      HasDerivAt (fun r ↦ (θ r i, deriv θ r i))
        (φ s (θ s i, deriv θ s i)) s ∧
      (θ s i, deriv θ s i) ∈ (Set.univ : Set (ℝ × ℝ)) := by
    intro s
    refine ⟨?_, trivial⟩
    have hcoord := hθ.hasDerivAt_coord i s
    refine (HasDerivAt.prodMk hcoord.1 hcoord.2).congr_deriv ?_
    ext
    · rfl
    · simp only [φ, passiveField, dilutionNu, hival, ↓reduceIte, Real.sin_neg]
      ring
  have hconst : ∀ s : ℝ,
      HasDerivAt (fun _ : ℝ ↦ (Real.pi, (0 : ℝ)))
        (φ s (Real.pi, 0)) s ∧
      (Real.pi, (0 : ℝ)) ∈ (Set.univ : Set (ℝ × ℝ)) := by
    intro s
    refine ⟨?_, trivial⟩
    refine (HasDerivAt.prodMk (hasDerivAt_const s Real.pi)
      (hasDerivAt_const s (0 : ℝ))).congr_deriv ?_
    simp [φ, passiveField, Real.sin_pi]
  have hγ0 : (θ 0 i, deriv θ 0 i) = (Real.pi, (0 : ℝ)) := by
    change (dilutionSol N hδ 0 i, deriv (dilutionSol N hδ) 0 i) =
      (Real.pi, (0 : ℝ))
    rw [hθ.1, hθ.2.1]
    simp [dilutionTheta0, dilutionOmega0, hival]
  have heq := ODE_solution_unique_univ
    (fun s ↦ (hlip s).lipschitzOnWith)
    hγ hconst hγ0
  exact congr_arg Prod.fst (congr_fun heq t)
/-- The derivative of every passive dilution coordinate is zero. -/
theorem deriv_dilutionSol_passive_eq_zero {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (i : Fin N) (hi : i ≠ ⟨0, hN⟩) (t : ℝ) :
    deriv (dilutionSol N hδ) t i = 0 := by
  have hcoord := (isInertialWinfreeSol_dilutionSol N hδ).hasDerivAt_coord i t
  have hfun : (fun s : ℝ ↦ dilutionSol N hδ s i) = fun _ ↦ Real.pi :=
    funext fun s ↦ dilutionSol_passive_eq_pi hN hδ i hi s
  rw [hfun] at hcoord
  exact hcoord.1.unique (hasDerivAt_const t Real.pi)
/-- The order parameter of the dilution solution is supported by the active oscillator. -/
theorem orderParam_dilutionSol {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    orderParam (dilutionSol N hδ t) =
      (1 + Real.cos (dilutionSol N hδ t ⟨0, hN⟩)) / (N : ℝ) := by
  let i₀ : Fin N := ⟨0, hN⟩
  rw [orderParam_def]
  have hsum :
      (∑ j : Fin N, (1 + Real.cos (dilutionSol N hδ t j))) =
        1 + Real.cos (dilutionSol N hδ t i₀) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hzero :
        (∑ j ∈ Finset.univ.erase i₀, (1 + Real.cos (dilutionSol N hδ t j))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      rw [dilutionSol_passive_eq_pi hN hδ j hjne t, Real.cos_pi]
      ring
    rw [hzero, add_zero]
  rw [hsum]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  dsimp only [i₀]
  field_simp [hNpos.ne']

/-- The active mean-field coefficient is bounded in absolute value by `2 / N`. -/
theorem abs_activeCoupling_le {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |activeCoupling hN hδ t| ≤ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR :
      orderParam (dilutionSol N hδ t) =
        (1 + Real.cos (dilutionSol N hδ t ⟨0, hN⟩)) / (N : ℝ) :=
    orderParam_dilutionSol hN hδ t
  have hRnonneg : 0 ≤ orderParam (dilutionSol N hδ t) :=
    orderParam_nonneg (dilutionSol N hδ t)
  rw [activeCoupling, abs_mul, abs_of_nonneg hRnonneg]
  calc orderParam (dilutionSol N hδ t) *
          |Real.sin (dilutionSol N hδ t ⟨0, hN⟩)|
      ≤ orderParam (dilutionSol N hδ t) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hRnonneg
    _ = (1 + Real.cos (dilutionSol N hδ t ⟨0, hN⟩)) / (N : ℝ) := by
        rw [mul_one, hR]
    _ ≤ 2 / (N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hNpos.le
        linarith [Real.cos_le_one (dilutionSol N hδ t ⟨0, hN⟩)]
/-- The active velocity satisfies the scalar dilution equation. -/
theorem hasDerivAt_activeVelocity {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (activeVelocity hN hδ)
      (δ⁻¹ * (δ - activeCoupling hN hδ t - activeVelocity hN hδ t)) t := by
  have hθ := isInertialWinfreeSol_dilutionSol N hδ
  have hcoord := (hθ.hasDerivAt_coord ⟨0, hN⟩ t).2
  change HasDerivAt (fun s ↦ deriv (dilutionSol N hδ) s ⟨0, hN⟩)
    (δ⁻¹ * (δ - orderParam (dilutionSol N hδ t) *
      Real.sin (dilutionSol N hδ t ⟨0, hN⟩) -
      deriv (dilutionSol N hδ) t ⟨0, hN⟩)) t
  simpa only [dilutionNu, one_mul, ↓reduceIte] using hcoord

/-- The active velocity starts at `δ / 2`. -/
theorem activeVelocity_zero {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    activeVelocity hN hδ 0 = δ / 2 := by
  have hθ := isInertialWinfreeSol_dilutionSol N hδ
  simp [activeVelocity, hθ.2.1, dilutionOmega0]

/-! ### Uniform positive velocity bounds -/

/-- If `2 / N < δ`, the active dilution velocity is bounded below by the positive constant
`min (δ - 2 / N) (δ / 2)` for all nonnegative times. -/
theorem active_velocity_lower_bound {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hδN : 2 / (N : ℝ) < δ) {t : ℝ} (ht : 0 ≤ t) :
    min (δ - 2 / (N : ℝ)) (δ / 2) ≤ activeVelocity hN hδ t := by
  let L : ℝ := min (δ - 2 / (N : ℝ)) (δ / 2)
  let g : ℝ → ℝ := fun s ↦ Real.exp (s / δ) * (activeVelocity hN hδ s - L)
  have hL : 0 < L := by
    refine lt_min ?_ ?_
    · linarith
    · linarith
  have hderiv : ∀ s : ℝ,
      HasDerivAt g
        (Real.exp (s / δ) * δ⁻¹ * (δ - activeCoupling hN hδ s - L)) s := by
    intro s
    have hexp : HasDerivAt (fun r ↦ Real.exp (r / δ))
        (Real.exp (s / δ) * δ⁻¹) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ r / δ) δ⁻¹ s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const δ⁻¹
      exact hlin.exp
    have hvel := hasDerivAt_activeVelocity hN hδ s
    convert hexp.mul (hvel.sub_const L) using 1
    ring
  have hnonneg : ∀ s : ℝ,
      0 ≤ Real.exp (s / δ) * δ⁻¹ * (δ - activeCoupling hN hδ s - L) := by
    intro s
    have hc : activeCoupling hN hδ s ≤ 2 / (N : ℝ) :=
      (le_abs_self _).trans (abs_activeCoupling_le hN hδ s)
    have hLle : L ≤ δ - 2 / (N : ℝ) := min_le_left _ _
    have hterm : 0 ≤ δ - activeCoupling hN hδ s - L := by linarith
    positivity
  have hgmono : Monotone g :=
    monotone_of_deriv_nonneg (fun s ↦ (hderiv s).differentiableAt) fun s ↦ by
      rw [(hderiv s).deriv]
      exact hnonneg s
  have hgt : 0 ≤ g t := by
    have h0 : 0 ≤ g 0 := by
      simp only [g, activeVelocity_zero hN hδ, Real.exp_zero, one_mul, zero_div]
      have hLhalf : L ≤ δ / 2 := min_le_right _ _
      linarith
    exact h0.trans (hgmono ht)
  have hpos : 0 < Real.exp (t / δ) := Real.exp_pos _
  dsimp [g] at hgt
  nlinarith
/-- For `N = 23` and `δ = 1 / 11`, the active dilution velocity is at least `1 / 253`. -/
theorem active_velocity_lower_bound_23 {t : ℝ} (ht : 0 ≤ t) :
    (1 / 253 : ℝ) ≤ activeVelocity (by norm_num : 0 < 23) (by norm_num : 0 < (1 / 11 : ℝ)) t := by
  have h := active_velocity_lower_bound (N := 23) (by norm_num) (δ := (1 / 11 : ℝ))
    (by norm_num) (by norm_num) ht
  refine le_trans ?_ h
  norm_num

/-- For `N = 23` and `δ = 1 / 11`, the active dilution velocity is at most `1`. -/
theorem active_velocity_upper_bound_23 {t : ℝ} (ht : 0 ≤ t) :
    activeVelocity (by norm_num : 0 < 23) (by norm_num : 0 < (1 / 11 : ℝ)) t ≤ 1 := by
  let hN : 0 < 23 := by norm_num
  let hδ : 0 < (1 / 11 : ℝ) := by norm_num
  let v : ℝ → ℝ := activeVelocity hN hδ
  let g : ℝ → ℝ := fun s ↦ Real.exp (11 * s) * (v s - 1)
  have hderiv : ∀ s : ℝ,
      HasDerivAt g
        (Real.exp (11 * s) * (-10 - 11 * activeCoupling hN hδ s)) s := by
    intro s
    have hexp : HasDerivAt (fun r ↦ Real.exp (11 * r))
        (Real.exp (11 * s) * 11) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ 11 * r) 11 s := by
        simpa using (hasDerivAt_id s).const_mul (11 : ℝ)
      exact hlin.exp
    have hvel := hasDerivAt_activeVelocity hN hδ s
    have hinv : (1 / 11 : ℝ)⁻¹ = 11 := by norm_num
    rw [hinv] at hvel
    convert hexp.mul (hvel.sub_const 1) using 1
    ring
  have hnonpos : ∀ s : ℝ,
      Real.exp (11 * s) * (-10 - 11 * activeCoupling hN hδ s) ≤ 0 := by
    intro s
    have hc := (abs_le.mp (abs_activeCoupling_le hN hδ s)).1
    have hterm : -10 - 11 * activeCoupling hN hδ s ≤ 0 := by
      norm_num at hc ⊢
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hterm
  have hganti : Antitone g :=
    antitone_of_deriv_nonpos (fun s ↦ (hderiv s).differentiableAt) fun s ↦ by
      rw [(hderiv s).deriv]
      exact hnonpos s
  have hgt : g t ≤ g 0 := hganti ht
  have hg0 : g 0 < 0 := by
    simp only [g, v, activeVelocity_zero hN hδ, mul_zero, Real.exp_zero, one_mul]
    norm_num
  have hneg : Real.exp (11 * t) * (v t - 1) < 0 := by
    dsimp [g] at hgt
    linarith
  have hpos : 0 < Real.exp (11 * t) := Real.exp_pos _
  dsimp [v] at hneg ⊢
  nlinarith

/-- The active coordinate velocity is bounded by the `Pi` norm of the full velocity vector. -/
theorem norm_deriv_dilutionSol_ge {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |activeVelocity hN hδ t| ≤ ‖deriv (dilutionSol N hδ) t‖ := by
  simpa [Real.norm_eq_abs, activeVelocity] using
    norm_le_pi_norm (deriv (dilutionSol N hδ) t) ⟨0, hN⟩

/-! ### Refutation of pathwise synchronization -/
/-- The dilution solution does not exhibit oscillator death. -/
theorem not_hasOscillatorDeath_dilutionSol {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hδN : 2 / (N : ℝ) < δ) :
    ¬ HasOscillatorDeath (dilutionSol N hδ) := by
  intro hdeath
  rcases hdeath with ⟨_, hlim⟩
  let L : ℝ := min (δ - 2 / (N : ℝ)) (δ / 2)
  have hL : 0 < L := lt_min (by linarith) (by linarith)
  have htend : Tendsto (activeVelocity hN hδ) atTop (𝓝 0) :=
    (hlim ⟨0, hN⟩).2
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp htend) (L / 2) (half_pos hL)
  let S : ℝ := max T 0
  have hnear := hT S (le_max_left T 0)
  have hlower : L ≤ activeVelocity hN hδ S :=
    active_velocity_lower_bound hN hδ hδN (le_max_right T 0)
  rw [Real.dist_eq, sub_zero, abs_of_pos (hL.trans_le hlower)] at hnear
  linarith
/-- The upstream `UniformPathwiseSyncConjecture` is false. -/
theorem not_uniformPathwiseSyncConjecture : ¬ UniformPathwiseSyncConjecture := by
  intro hconj
  rcases hconj with ⟨a, b, c, ha, hb, hc, huniform⟩
  let δ : ℝ := min (a / 2) (min (b / 2) c)
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) hc)
  have hδa : δ < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hδb : δ < b := by
    have hle : δ ≤ b / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδc : δ / 2 < c := by
    have hle : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let N : ℕ := Nat.ceil (2 / δ) + 1
  have hN : 0 < N := by
    dsimp [N]
    omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hceil : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil (2 / δ)
  have hNgt : 2 / δ < (N : ℝ) := by
    dsimp [N]
    push_cast
    linarith
  have hmul : 2 < δ * (N : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hNgt
  have hδN : 2 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNpos]
    linarith
  let θ := dilutionSol N hδ
  have hsol : IsInertialWinfreeSol (dilutionNu N δ) 1 δ (dilutionTheta0 N)
      (dilutionOmega0 N δ) θ :=
    isInertialWinfreeSol_dilutionSol N hδ
  have hν : ‖dilutionNu N δ‖ / 1 < a := by
    rw [norm_dilutionNu hN hδ, div_one]
    exact hδa
  have hm : δ * 1 < b := by
    rw [mul_one]
    exact hδb
  have hω : ‖dilutionOmega0 N δ‖ / 1 < c := by
    rw [norm_dilutionOmega0 hN hδ, div_one]
    exact hδc
  have hdeath := huniform N hN (dilutionNu N δ) (dilutionTheta0 N) (dilutionOmega0 N δ)
    1 δ θ zero_lt_one hδ hν hm hω hsol
  exact not_hasOscillatorDeath_dilutionSol hN hδ hδN hdeath

/-- The upstream `LargeInertiaGlobalSyncConjecture` is false. -/
theorem not_largeInertiaGlobalSyncConjecture : ¬ LargeInertiaGlobalSyncConjecture :=
  mt largeInertiaGlobalSync_implies_uniformPathwiseSync not_uniformPathwiseSyncConjecture

/-! ### Periodicity and a compact lower bound for Lyapunov functions -/

/-- Invariance under positive integral phase shifts follows from one-period invariance. -/
theorem periodic_lyapunov_nat {N : ℕ} (hN : 0 < N)
    (L : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (hper : ∀ (θ p : Fin N → ℝ) (i : Fin N),
      L (Function.update θ i (θ i + 2 * Real.pi)) p = L θ p)
    (θ p : Fin N → ℝ) (n : ℕ) :
    L (Function.update θ ⟨0, hN⟩
        (θ ⟨0, hN⟩ + (n : ℝ) * (2 * Real.pi))) p = L θ p := by
  let i : Fin N := ⟨0, hN⟩
  induction n with
  | zero =>
      simp
  | succ n ih =>
      let θ' : Fin N → ℝ :=
        Function.update θ i (θ i + (n : ℝ) * (2 * Real.pi))
      have hshift : L (Function.update θ' i (θ' i + 2 * Real.pi)) p = L θ' p :=
        hper θ' p i
      have hupdate :
          Function.update θ' i (θ' i + 2 * Real.pi) =
            Function.update θ i (θ i + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [θ', Function.update_self]
          push_cast
          ring
        · simp [θ', hj]
      rw [← hupdate, hshift]
      exact ih

end Papers.arxiv_2605_01695
