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

public import Papers.fourier_ten_percent.RandomHermitianGap
import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite matrix order estimates for simultaneous color revelation.  The common
real subordination derivative supplies a positive tuple solving `H = 1 + L H`.
Dilution by an effective color preserves the mean and multiplies the marginal
covariances by the exposure fraction.  The entire interval of dilutions then
has one strictly contractive order bound. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomColorSubordination
open Matrix Finset Function
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
/-- Square complex matrices indexed by `I`. -/
abbrev Mat (I : Type*) := Matrix I I ℂ

omit [Fintype I] in
theorem psd_real_smul {X : Mat I} (hX : X.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    (r • X).PosSemidef := hX.smul hr

omit [Fintype I] in
theorem psd_finset_sum {J : Type*} (e : Finset J) (F : J → Mat I)
    (h : ∀ j ∈ e, (F j).PosSemidef) : (∑ j ∈ e, F j).PosSemidef := by
  classical
  induction e using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Mat I).PosSemidef)
  | insert j e hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun k hk => h k (by simp [hk])))

/-- A finite Kraus sum, acting on arbitrary complex square matrices. -/
def covariance (p : A → ℝ) (B : A → Mat I) : Mat I →ₗ[ℝ] Mat I where
  toFun X := ∑ a, p a • ((B a)ᴴ * X * B a)
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' r X := by
    simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_smul, mul_comm]

theorem covariance_pos (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (B : A → Mat I)
    {X : Mat I} (hX : X.PosSemidef) : (covariance p B X).PosSemidef :=
  psd_finset_sum _ _ (fun a _ => psd_real_smul (hX.conjTranspose_mul_mul_same (B a)) (hp a))

/-- Add the effective atom at `none` and expose a fraction `t` of actual labels. -/
def dilute (t : ℝ) (p : A → ℝ) : Option A → ℝ
  | none => 1-t
  | some a => t*p a

omit [Fintype I] in
/-- The newly inserted effective atom already has the original mean resolvent. -/
theorem dilution_mean (t : ℝ) (p : A → ℝ) (W : A → Mat I) (M : Mat I)
    (hM : ∑ a, p a • W a = M) :
    ∑ a, dilute t p a • a.elim M W = M := by
  rw [Fintype.sum_option]
  simp only [dilute, Option.elim, mul_smul, ← Finset.smul_sum, hM, sub_smul, one_smul]
  abel

/-- The centered Kraus coefficient at the effective atom vanishes. -/
theorem dilution_covariance (t : ℝ) (p : A → ℝ) (B : A → Mat I) (X : Mat I) :
    covariance (dilute t p) (fun a => a.elim 0 B) X = t • covariance p B X := by
  change (∑ a, _) = _
  rw [Fintype.sum_option]
  simp [dilute, covariance, Option.elim, mul_smul, Finset.smul_sum]

/-- Coupled positive derivative, omitting the summand belonging to the observation basis. -/
def multi [DecidableEq S] (K : S → Mat I →ₗ[ℝ] Mat I) (X : S → Mat I) (s : S) :=
  ∑ j ∈ Finset.univ.erase s, K j (X j)

omit [Fintype I] in
theorem multi_pos [DecidableEq S] (K : S → Mat I →ₗ[ℝ] Mat I)
    (hK : ∀ s (X : Mat I), X.PosSemidef → (K s X).PosSemidef)
    {X : S → Mat I} (hX : ∀ s, (X s).PosSemidef) (s : S) : (multi K X s).PosSemidef :=
  psd_finset_sum _ _ (fun j _ => hK j _ (hX j))

/-- Two-sided Loewner bounds by a common positive order unit in every basis. -/
def BoundedBy (H X : S → Mat I) (r : ℝ) :=
  ∀ s, (r • H s - X s).PosSemidef ∧ (r • H s + X s).PosSemidef

omit [Fintype I] in
theorem multi_bounded [DecidableEq S] (K : S → Mat I →ₗ[ℝ] Mat I)
    (hK : ∀ s (X : Mat I), X.PosSemidef → (K s X).PosSemidef)
    {H X : S → Mat I} {r : ℝ} (h : BoundedBy H X r) :
    BoundedBy (multi K H) (multi K X) r := by
  intro s
  have lo := multi_pos K hK (X := fun j => r • H j - X j) (fun j => (h j).1) s
  have hi := multi_pos K hK (X := fun j => r • H j + X j) (fun j => (h j).2) s
  simpa [multi, smul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.smul_sum] using And.intro lo hi

omit [Fintype I] in
/-- One strict slack works simultaneously for every exposure fraction in `[0,1]`. -/
theorem diluted_slack [DecidableEq S] [DecidableEq I]
    (K : S → Mat I →ₗ[ℝ] Mat I) (hK : ∀ s (X : Mat I), X.PosSemidef → (K s X).PosSemidef)
    {H : S → Mat I} (hH : ∀ s, (H s).PosSemidef) (eq : ∀ s, H s = 1 + multi K H s)
    {η : ℝ} (cap : ∀ s, ((1 : Mat I) - η • H s).PosSemidef) {t : ℝ} (ht : t ≤ 1) (s : S) :
    ((1-η) • H s - t • multi K H s).PosSemidef := by
  have leftover := psd_real_smul (multi_pos K hK hH s) (sub_nonneg.mpr ht)
  convert (cap s).add leftover using 1
  simp only [sub_smul, one_smul]
  nth_rw 1 [eq s]
  abel

omit [Fintype I] in
/-- Each positive coupled map shrinks a two-sided order interval by the same factor. -/
theorem diluted_contract [DecidableEq S] (K : S → Mat I →ₗ[ℝ] Mat I)
    (hK : ∀ s (X : Mat I), X.PosSemidef → (K s X).PosSemidef)
    {H X : S → Mat I} {r q t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (cap : ∀ s, (q • H s - t • multi K H s).PosSemidef) (hX : BoundedBy H X r) :
    BoundedBy H (fun s => t • multi K X s) (r*q) := by
  intro s
  have bound := multi_bounded K hK hX s
  have extra := psd_real_smul (cap s) hr
  have lo := extra.add (psd_real_smul bound.1 ht)
  have hi := extra.add (psd_real_smul bound.2 ht)
  simp only [smul_sub, smul_add, smul_smul, mul_comm t r] at lo hi
  exact ⟨by convert lo using 1; abel, by convert hi using 1; abel⟩

omit [Fintype I] in
theorem iterate_diluted_contract [DecidableEq S] (K : S → Mat I →ₗ[ℝ] Mat I)
    (hK : ∀ s (X : Mat I), X.PosSemidef → (K s X).PosSemidef)
    {H X : S → Mat I} {r q t : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (cap : ∀ s, (q • H s - t • multi K H s).PosSemidef) (hX : BoundedBy H X r) (k : ℕ) :
    BoundedBy H ((fun Y s => t • multi K Y s)^[k] X) (r*q^k) := by
  induction k with
  | zero => simpa using hX
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact diluted_contract K hK (mul_nonneg hr (pow_nonneg hq _)) ht cap ih

omit [Fintype I] [Fintype S] in
/-- A positive uniform lower slack exists in every finite tuple of Hermitian matrices. -/
theorem order_unit_slack_exists [Finite I] [Finite S] [DecidableEq I] (H : S → Mat I)
    (hH : ∀ s, (H s).IsHermitian) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ s, ((1 : Mat I) - η • H s).PosSemidef := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite S
  let C : ℝ := 1 + ∑ s, ‖H s‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C⁻¹, inv_pos.mpr hCpos, (inv_le_one₀ hCpos).mpr hC, fun s => ?_⟩
  have hn : ‖H s‖ ≤ C := by
    exact (Finset.single_le_sum (f := fun s => ‖H s‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ s)).trans (by dsimp [C]; linarith)
  have ps := RandomHermitianGap.positive_shift (hH s).neg (by rwa [norm_neg] : ‖-H s‖ ≤ C)
  have rel : (C : ℂ) • (1 : Mat I) = C • (1 : Mat I) := by ext i j; simp [Complex.real_smul]
  have scaled := psd_real_smul ps (inv_nonneg.mpr hCpos.le)
  simpa [RandomHermitianGap.shift, rel, smul_add, smul_smul, hCpos.ne',
      sub_eq_add_neg, add_comm] using scaled

omit [Fintype I] in
/-- The same contraction ratio is strictly below one at every partial exposure. -/
theorem uniform_dilution_contraction [Finite I] [DecidableEq S] [DecidableEq I]
    (K : S → Mat I →ₗ[ℝ] Mat I) (hK : ∀ s (X : Mat I), X.PosSemidef → (K s X).PosSemidef)
    {H : S → Mat I} (hH : ∀ s, (H s).PosSemidef) (eq : ∀ s, H s = 1 + multi K H s) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ X r, 0 ≤ r →
      BoundedBy H X r → ∀ k : ℕ, BoundedBy H ((fun Y s => t • multi K Y s)^[k] X) (r*q^k) := by
  let := Fintype.ofFinite I
  obtain ⟨η, hη, hη₁, hr⟩ := order_unit_slack_exists H (fun s => (hH s).isHermitian)
  refine ⟨1-η, sub_nonneg.mpr hη₁, by linarith, fun t ht ht₁ X r hr₀ hX k => ?_⟩
  exact iterate_diluted_contract K hK hr₀ (sub_nonneg.mpr hη₁) ht
      (diluted_slack K hK hH eq hr ht₁) hX k

/-- The mean of the uncentered quadratic term splits exactly at the finite mean. -/
theorem center_moment (p : A → ℝ) (W : A → Mat I) (M X : Mat I)
    (mass : ∑ a, p a = 1) (mean : ∑ a, p a • W a = M) :
    ∑ a, p a • ((W a - M)*X*(W a - M)) = ∑ a, p a • (W a*X*W a) - M*X*M := by
  have first : ∑ a, p a • (M*X*W a) = M*X*M := by
    rw [←mean, Matrix.mul_sum]; simp [Matrix.mul_smul]
  have second : ∑ a, p a • (W a*X*M) = M*X*M := by
    rw [←mean, Matrix.sum_mul, Matrix.sum_mul]; simp [Matrix.smul_mul]
  have constant : ∑ a, p a • (M*X*M) = M*X*M := by simp [←Finset.sum_smul, mass]
  simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub, Finset.sum_sub_distrib,
      first, second, constant]
  abel

/-- The directional derivative of inverse along a real path in complex matrix space. -/
theorem matrix_inv_deriv [DecidableEq I] {f : ℝ → Mat I} {d : Mat I} {s : ℝ}
    (hf : HasDerivAt f d s) (unitF : IsUnit (f s)) :
    HasDerivAt (fun x => (f x)⁻¹) (-(f s)⁻¹ * d * (f s)⁻¹) s := by
  obtain ⟨u, hu⟩ := unitF
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [Matrix.coe_units_inv, hu] at hi
  simpa [Function.comp_def, ← Matrix.nonsing_inv_eq_ringInverse,
      ContinuousLinearMap.mulLeftRight_apply] using hi.comp_hasDerivAt s hf

/-- Noncommutative centering identifies the derivative of the reciprocal Cauchy
transform with its positive Kraus representation. -/
theorem centered_resolvent_covariance [DecidableEq I]
    (p : A → ℝ) (W : A → Mat I) (M X : Mat I)
    (mass : ∑ a, p a = 1) (mean : ∑ a, p a • W a = M)
    (hW : ∀ a, (W a).IsHermitian) (hM : M.IsHermitian) (unitM : IsUnit M) :
    covariance p (fun a => (W a-M)*M⁻¹) X = M⁻¹*(∑ a, p a • (W a*X*W a))*M⁻¹-X := by
  have hu := M.isUnit_iff_isUnit_det.mp unitM
  have cancel : M⁻¹*(M*X*M)*M⁻¹=X := by
    calc
      _ = (M⁻¹*M)*X*(M*M⁻¹) := by simp [Matrix.mul_assoc]
      _ = X := by simp [M.nonsing_inv_mul hu, M.mul_nonsing_inv hu]
  calc
    _ = M⁻¹ * (∑ a, p a • ((W a-M)*X*(W a-M))) * M⁻¹ := by
      simp only [covariance, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Matrix.conjTranspose_mul, hM.inv.eq, ((hW a).sub hM).eq]
      simp [Matrix.mul_assoc]
    _ = _ := by rw [center_moment p W M X mass mean, Matrix.mul_sub, Matrix.sub_mul, cancel]

/-- Finite-marginal operator-valued Cauchy transform on matrix arguments. -/
def cauchy [DecidableEq I] (p : A → ℝ) (D : A → Mat I) (U : Mat I) :=
  ∑ a, p a • (U - D a)⁻¹

theorem cauchy_deriv [DecidableEq I] (p : A → ℝ) (D : A → Mat I)
    {U : ℝ → Mat I} {H : Mat I} {s : ℝ} (hU : HasDerivAt U H s)
    (unitW : ∀ a, IsUnit (U s - D a)) :
    HasDerivAt (fun x => cauchy p D (U x)) (-(∑ a, p a • ((U s-D a)⁻¹*H*(U s-D a)⁻¹))) s := by
  have each (a : A) := (matrix_inv_deriv (hU.sub_const (D a)) (unitW a)).const_smul (p a)
  simpa [cauchy, neg_mul] using HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => each a)

/-- Actual derivative of the effective unrevealed value `U - G(U)⁻¹`.
For a positive input derivative the derivative here is negative semidefinite. -/
theorem effective_deriv [DecidableEq I] (p : A → ℝ) (D : A → Mat I)
    {U : ℝ → Mat I} {H : Mat I} {s : ℝ} (hU : HasDerivAt U H s)
    (mass : ∑ a, p a = 1) (unitW : ∀ a, IsUnit (U s - D a))
    (hD : ∀ a, (D a).IsHermitian) (hermU : (U s).IsHermitian)
    (unitM : IsUnit (cauchy p D (U s))) :
    HasDerivAt (fun x => U x - (cauchy p D (U x))⁻¹)
      (-(covariance p (fun a => ((U s-D a)⁻¹-cauchy p D (U s))*(cauchy p D (U s))⁻¹) H)) s := by
  have hW : ∀ a, ((U s-D a)⁻¹).IsHermitian := fun a => (hermU.sub (hD a)).inv
  have hM : (cauchy p D (U s)).IsHermitian := by
    unfold Matrix.IsHermitian cauchy
    simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, fun a => (hW a).eq]
  rw [centered_resolvent_covariance p (fun a => (U s-D a)⁻¹)
      (cauchy p D (U s)) H mass rfl hW hM unitM]
  have deriv := hU.fun_sub (matrix_inv_deriv (cauchy_deriv p D hU unitW) unitM)
  simpa [neg_sub, neg_mul, mul_neg] using deriv

/-- Each effective site potential decreases along a positive Hermitian regular branch. -/
theorem effective_deriv_nonpositive [DecidableEq I] (p : A → ℝ) (D : A → Mat I)
    {U : ℝ → Mat I} {H : Mat I} {s : ℝ} (hU : HasDerivAt U H s) (hH : H.PosSemidef)
    (hp : ∀ a, 0 ≤ p a) (mass : ∑ a, p a = 1) (unitW : ∀ a, IsUnit (U s - D a))
    (hD : ∀ a, (D a).IsHermitian) (hermU : (U s).IsHermitian)
    (unitM : IsUnit (cauchy p D (U s))) :
    (-(deriv (fun x => U x - (cauchy p D (U x))⁻¹) s)).PosSemidef := by
  rw [(effective_deriv p D hU mass unitW hD hermU unitM).deriv, neg_neg]
  exact covariance_pos p hp _ hH

omit [Fintype S] in
/-- A common positive correction for every basis and every unrevealed site
preserves the downward scalar barrier on the physical Hilbert space. -/
theorem conjugated_effective_slope {J : Type*} [DecidableEq J]
    (e : Finset S) (D : S → Mat I) (E : S → Matrix I J ℂ)
    (slope : ∀ s ∈ e, (-(D s)).PosSemidef) :
    ((-(1 : Mat J)) - (-1 + ∑ s ∈ e, (E s)ᴴ * D s * E s)).PosSemidef := by
  have h := psd_finset_sum e (fun s => (E s)ᴴ * (-D s) * E s)
    (fun s hs => (slope s hs).conjTranspose_mul_mul_same (E s))
  simpa using h

omit [Fintype A] in
/-- At a fully exposed finite stage both integer barriers telescope with exactly
one correction per site and basis, even when the labels within a site are shared. -/
theorem stopped_affine_count (N : ℕ) (stop : I → ℕ) (fully : ∀ i, stop i < N)
    (label : S → I → A) (gapCount : S → A → ℤ) (base : ℤ)
    (low high : ℕ → ℤ) (target : ℤ)
    (startLow : low 0 = Fintype.card I * base) (startHigh : high 0 = Fintype.card I * base)
    (lower : ∀ j < N,
        low j + (∑ i, if stop i = j then ∑ s, (gapCount s (label s i) - base) else 0) ≤ low (j + 1))
    (upper : ∀ j < N,
        high (j + 1) ≤ high j +
          (∑ i, if stop i = j then ∑ s, (gapCount s (label s i) - base) else 0))
    (finalLow : low N ≤ target) (finalHigh : target ≤ high N) :
    target = (∑ s, ∑ i, gapCount s (label s i)) - ((Fintype.card S : ℤ)-1) *
        Fintype.card I * base := by
  classical
  let step (j : ℕ) := ∑ i, if stop i = j then ∑ s, (gapCount s (label s i) - base) else 0
  have sandwich (j : ℕ) (hj : j ≤ N) :
      Fintype.card I * base + ∑ k ∈ Finset.range j, step k ≤ low j ∧
      high j ≤ Fintype.card I * base + ∑ k ∈ Finset.range j, step k := by
    induction j with
    | zero => simp [startLow, startHigh]
    | succ j ih =>
      have lo := lower j hj
      have hi := upper j hj
      obtain ⟨il, ir⟩ := ih (by omega)
      simp only [Finset.sum_range_succ]
      dsimp [step] at *
      omega
  have totals : ∑ j ∈ Finset.range N, step j = ∑ i, ∑ s, (gapCount s (label s i) - base) := by
    unfold step
    rw [Finset.sum_comm]
    simp [fully]
  obtain ⟨lo, hi⟩ := sandwich N (le_refl _)
  have exactCount := le_antisymm (finalHigh.trans hi) (lo.trans finalLow)
  rw [exactCount, totals, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp [Finset.sum_sub_distrib]
  ring

omit [Fintype I] [Fintype S] in
/-- Hermitian directions fit a finite tuple of derivative order units. -/
theorem exists_interval_bound [Finite I] [Finite S] [DecidableEq I] (H X : S → Mat I)
    (unit : ∀ s, (H s - 1).PosSemidef) (herm : ∀ s, (X s).IsHermitian) :
    ∃ r : ℝ, 0 ≤ r ∧ BoundedBy H X r := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite S
  let r := ∑ s, ‖X s‖
  have hr : 0 ≤ r := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨r, hr, fun s => ?_⟩
  have hn : ‖X s‖ ≤ r := Finset.single_le_sum (f := fun s => ‖X s‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
  have base := psd_real_smul (unit s) hr
  have lo :=
      base.add (RandomHermitianGap.positive_shift (herm s).neg (by rwa [norm_neg] : ‖-X s‖ ≤ r))
  have hi := base.add (RandomHermitianGap.positive_shift (herm s) hn)
  have rel : (r : ℂ) • (1 : Mat I) = r • (1 : Mat I) := by ext i j; simp [Complex.real_smul]
  simp only [RandomHermitianGap.shift, rel, smul_sub] at lo hi
  exact ⟨by convert lo using 1; abel, by convert hi using 1; abel⟩

omit [Fintype S] [Fintype I] in
/-- A geometrically vanishing two-sided Loewner bound forces every finite Hermitian
block to vanish. -/
theorem zero_of_all_power_bounds [Finite I] {H X : S → Mat I} (herm : ∀ s, (X s).IsHermitian)
    {r q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (bound : ∀ k : ℕ, BoundedBy H X (r*q^k)) : X=0 := by
  classical
  let := Fintype.ofFinite I
  funext s
  let quad (B : Mat I) (v : I → ℂ) := RCLike.re (dotProduct (star v) (B *ᵥ v))
  have vanishes (v : I → ℂ) : quad (X s) v = 0 := by
    have test (k : ℕ) : quad (X s) v ≤ r*q^k*quad (H s) v ∧ -quad (X s) v ≤ r*q^k*quad (H s) v := by
      have a := ((bound k s).1).re_dotProduct_nonneg v
      have b := ((bound k s).2).re_dotProduct_nonneg v
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, map_sub, map_add, RCLike.smul_re] at a b
      change 0 ≤ r*q^k*quad (H s) v - quad (X s) v at a
      change 0 ≤ r*q^k*quad (H s) v + quad (X s) v at b
      constructor <;> linarith
    have lim : Filter.Tendsto (fun k : ℕ => r*q^k*quad (H s) v) Filter.atTop (nhds 0) := by
      simpa using
          (((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).const_mul r).mul_const (quad (H s) v))
    have a := le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun k => (test k).1)
    have b := le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun k => (test k).2)
    linarith
  have eigen : (herm s).eigenvalues = fun _ => 0 := by
    funext i
    rw [(herm s).eigenvalues_eq]
    exact vanishes _
  rw [(herm s).spectral_theorem, eigen]
  simp [Function.comp_def]

omit [Fintype I] in
/-- The homogeneous regular derivative equation has no nonzero Hermitian solution,
simultaneously on every partially diluted branch. -/
theorem homogeneous_derivative_unique [Finite I] [DecidableEq S] [DecidableEq I]
    (K : S → Mat I →ₗ[ℝ] Mat I) (hK : ∀ s (X : Mat I), X.PosSemidef → (K s X).PosSemidef)
    {H : S → Mat I} (hH : ∀ s, (H s).PosSemidef) (eq : ∀ s, H s = 1 + multi K H s)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (X : S → Mat I) (herm : ∀ s, (X s).IsHermitian)
    (fixed : (fun Y s => t • multi K Y s) X = X) : X=0 := by
  let := Fintype.ofFinite I
  have hu (s : S) : (H s-1).PosSemidef := by
    have hh : H s-1=multi K H s := by nth_rw 1 [eq s]; abel
    rw [hh]
    exact multi_pos K hK hH s
  obtain ⟨r, hr, hb⟩ := exists_interval_bound H X hu herm
  obtain ⟨q, hq, hq₁, powers⟩ := uniform_dilution_contraction K hK hH eq
  apply zero_of_all_power_bounds herm hq hq₁ (H := H) (r := r)
  intro k
  have v := powers t ht ht₁ X r hr hb k
  rwa [Function.iterate_fixed fixed k] at v

/-- Kraus derivatives commute with adjoints and with complex scalar multiplication. -/
theorem covariance_adjoint (p : A → ℝ) (B : A → Mat I) (X : Mat I) :
    covariance p B Xᴴ = (covariance p B X)ᴴ := by
  simp [covariance, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem covariance_complex_smul (p : A → ℝ) (B : A → Mat I) (z : ℂ) (X : Mat I) :
    covariance p B (z • X) = z • covariance p B X := by
  simp [covariance, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_comm (p _) z]

/-- The simultaneous derivative as a linear endomorphism of the full matrix tuple. -/
def multiLinear [DecidableEq S] (K : S → Mat I →ₗ[ℝ] Mat I) :
    (S → Mat I) →ₗ[ℝ] (S → Mat I) where
  toFun := multi K
  map_add' X Y := by funext s; simp [multi, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r X := by funext s; simp [multi, Pi.smul_apply, smul_sub, Finset.smul_sum]

omit [Fintype I] in
/-- Invertibility on *all* matrix entries: split a fixed vector into two Hermitian
directions, then use finite-dimensional injectivity. -/
theorem regular_jacobian_isUnit [Finite I] [DecidableEq S] [DecidableEq I]
    (K : S → Mat I →ₗ[ℝ] Mat I) (hK : ∀ s (X : Mat I), X.PosSemidef → (K s X).PosSemidef)
    (adjoint : ∀ s (X : Mat I), K s Xᴴ = (K s X)ᴴ)
    (complexLinear : ∀ s (z : ℂ) (X : Mat I), K s (z • X) = z • K s X)
    {H : S → Mat I} (hH : ∀ s, (H s).PosSemidef) (eq : ∀ s, H s = 1 + multi K H s)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsUnit ((LinearMap.id : Module.End ℝ (S → Mat I)) - t • multiLinear K) := by
  let := Fintype.ofFinite I
  let : Module.Finite ℝ (Mat I) := Module.Finite.trans (R := ℝ) ℂ (Mat I)
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro X kernel
  let T := t • multiLinear K
  have fixed : T X=X := (sub_eq_zero.mp kernel).symm
  let Y := fun s => (X s)ᴴ
  have fixedAdj : T Y = Y := by
    funext s
    have z := congrArg (fun V : S → Mat I => (V s)ᴴ) fixed
    simpa [T, Y, multiLinear, multi, adjoint, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sum] using z
  have Tsmul (z : ℂ) (V : S → Mat I) : T (z • V) = z • T V := by
    funext s
    simp [T, multiLinear, multi, complexLinear, Pi.smul_apply, smul_sub,
        Finset.smul_sum, smul_comm t z]
  have hRe : ∀ s, ((X+Y) s).IsHermitian := by
    intro s
    simp [Matrix.IsHermitian, Pi.add_apply, Y, Matrix.conjTranspose_add, add_comm]
  have hIm : ∀ s, (((Complex.I : ℂ) • (X-Y)) s).IsHermitian := by
    intro s
    simp [Matrix.IsHermitian, Pi.smul_apply, Pi.sub_apply, Y, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, neg_smul, ←smul_neg]
  have reFixed : T (X+Y) = X+Y := by rw [map_add, fixed, fixedAdj]
  have imFixed : T ((Complex.I : ℂ) • (X-Y)) = (Complex.I : ℂ) • (X-Y) := by
    rw [Tsmul, map_sub, fixed, fixedAdj]
  have reZero := homogeneous_derivative_unique K hK hH eq ht ht₁ (X+Y) hRe reFixed
  have imZero :=
      homogeneous_derivative_unique K hK hH eq ht ht₁ ((Complex.I : ℂ) • (X-Y)) hIm imFixed
  have xy : X=Y := sub_eq_zero.mp ((smul_eq_zero.mp imZero).resolve_left Complex.I_ne_zero)
  have doubled : (2 : ℂ) • X=0 := by rw [two_smul]; simpa [←xy] using reZero
  exact (smul_eq_zero.mp doubled).resolve_left (by norm_num)

/-- The coupled finite-marginal covariance Jacobian is a unit on the entire real
vector space of complex matrix entries, uniformly over all dilution fractions. -/
theorem finite_marginal_jacobian_isUnit [DecidableEq S] [DecidableEq I]
    (p : S → A → ℝ) (B : S → A → Mat I) (hp : ∀ s a, 0 ≤ p s a)
    {H : S → Mat I} (hH : ∀ s, (H s).PosSemidef)
    (eq : ∀ s, H s = 1 + multi (fun j => covariance (p j) (B j)) H s)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsUnit ((LinearMap.id : Module.End ℝ (S → Mat I)) - t • multiLinear (fun s => covariance (p s)
        (B s))) :=
  regular_jacobian_isUnit (fun s => covariance (p s) (B s))
    (fun s _ h => covariance_pos _ (hp s) _ h) (fun s => covariance_adjoint (p s) (B s))
    (fun s => covariance_complex_smul (p s) (B s)) hH eq ht ht₁

omit [Fintype I] in
/-- The inverse of the regular derivative sends positive right-hand sides to
positive solutions on the Hermitian subspace. -/
theorem positive_derivative_solution [Finite I] [DecidableEq S] [DecidableEq I]
    (K : S → Mat I →ₗ[ℝ] Mat I) (hK : ∀ s (X : Mat I), X.PosSemidef → (K s X).PosSemidef)
    {H : S → Mat I} (hH : ∀ s, (H s).PosSemidef) (eq : ∀ s, H s = 1 + multi K H s)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) {X Z : S → Mat I}
    (hX : ∀ s, (X s).IsHermitian) (hZ : ∀ s, (Z s).PosSemidef)
    (sol : ∀ s, X s = Z s + t • multi K X s) : ∀ s, (X s).PosSemidef := by
  let := Fintype.ofFinite I
  let T := fun (Y : S → Mat I) s => t • multi K Y s
  have mono (Y V : S → Mat I) (h : ∀ s, (Y s-V s).PosSemidef) (s : S) :
      (T Y s-T V s).PosSemidef := by
    have ps := psd_real_smul (multi_pos K hK (X := fun j => Y j - V j) h s) ht
    simpa [T, multi, Finset.sum_sub_distrib, smul_sub] using ps
  have rem (k : ℕ) (s : S) : (X s-(T^[k] X) s).PosSemidef := by
    induction k generalizing s with
    | zero => simpa using (Matrix.PosSemidef.zero : (0 : Mat I).PosSemidef)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := (hZ s).add (mono X (T^[k] X) ih s)
      change (X s - T (T^[k] X) s).PosSemidef
      rw [sol s]
      change (Z s + T X s - T (T^[k] X) s).PosSemidef
      simpa [add_sub_assoc] using h
  have u (s : S) : (H s-1).PosSemidef := by
    have h : H s-1=multi K H s := by nth_rw 1 [eq s]; abel
    rw [h]
    exact multi_pos K hK hH s
  obtain ⟨r, hr, hx⟩ := exists_interval_bound H X u hX
  obtain ⟨q, hq, hq₁, powers⟩ := uniform_dilution_contraction K hK hH eq
  intro s
  apply (hX s).posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let v : I → ℂ := (hX s).eigenvectorBasis i
  let form (F : Mat I) := RCLike.re (dotProduct (star v) (F *ᵥ v))
  have lower (k : ℕ) : -r*q^k*form (H s) ≤ (hX s).eigenvalues i := by
    have bounds := powers t ht ht₁ X r hr hx k s
    have ps := (rem k s).add bounds.2
    have eqn : X s-(T^[k] X) s + ((r*q^k) • H s+(T^[k] X) s) = (r*q^k) • H s+X s := by abel
    rw [show (X s-(T^[k] X) s + ((r*q^k) • H s+(T^[k] X) s)) = _ from eqn] at ps
    have ray := ps.re_dotProduct_nonneg v
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        map_add, RCLike.smul_re] at ray
    change 0 ≤ (r*q^k)*form (H s)+form (X s) at ray
    have ei : (hX s).eigenvalues i=form (X s) := (hX s).eigenvalues_eq i
    rw [ei]
    linarith
  have lim : Filter.Tendsto (fun k : ℕ => -r*q^k*form (H s)) Filter.atTop (nhds 0) := by
    simpa using
        (((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).const_mul (-r)).mul_const (form (H s)))
  exact le_of_tendsto_of_tendsto' lim tendsto_const_nhds lower

/-- The regular multiway subordination equation differentiated on an actual
real scalar path. The original equation need only hold on a neighborhood. -/
theorem differentiated_subordination [DecidableEq I] [DecidableEq S]
    (p : S → A → ℝ) (D : S → A → Mat I) (Z : Mat I) {z : ℝ}
    (U : S → ℝ → Mat I) (H : S → Mat I) (hU : ∀ s, HasDerivAt (U s) (H s) z)
    (mass : ∀ s, ∑ a, p s a = 1) (unitW : ∀ s a, IsUnit (U s z - D s a))
    (hD : ∀ s a, (D s a).IsHermitian) (hermU : ∀ s, (U s z).IsHermitian)
    (unitM : ∀ s, IsUnit (cauchy (p s) (D s) (U s z)))
    (branch : ∀ s, Filter.EventuallyEq (nhds z) (U s)
      (fun x => x • (1 : Mat I) + Z - ∑ j ∈ Finset.univ.erase s,
        (U j x - (cauchy (p j) (D j) (U j x))⁻¹))) :
    ∀ s, H s = 1 + multi (fun j => covariance (p j) (fun a =>
      ((U j z-D j a)⁻¹-cauchy (p j) (D j) (U j z))*(cauchy (p j) (D j) (U j z))⁻¹)) H s := by
  intro s
  have eff (j : S) := effective_deriv (p j) (D j) (hU j) (mass j) (unitW j)
      (hD j) (hermU j) (unitM j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ.erase s) (fun j _ => eff j)
  have hshift : HasDerivAt (fun x : ℝ => x • (1 : Mat I) + Z) 1 z := by
    simpa using ((hasDerivAt_id z).smul_const (1 : Mat I)).add_const Z
  have dup := (hU s).unique ((hshift.fun_sub hsum).congr_of_eventuallyEq (branch s))
  simpa only [multi, Finset.sum_neg_distrib, sub_neg_eq_add] using dup

/-- A physical regular branch with positive scalar derivatives has a nonsingular
full finite covariance Jacobian at every effective-color exposure, including both endpoints. -/
theorem subordination_jacobian_from_branch [DecidableEq I] [DecidableEq S]
    (p : S → A → ℝ) (D : S → A → Mat I) (Z : Mat I) {z : ℝ}
    (U : S → ℝ → Mat I) (H : S → Mat I) (hU : ∀ s, HasDerivAt (U s) (H s) z)
    (hH : ∀ s, (H s).PosSemidef) (hp : ∀ s a, 0 ≤ p s a) (mass : ∀ s, ∑ a, p s a = 1)
    (unitW : ∀ s a, IsUnit (U s z - D s a)) (hD : ∀ s a, (D s a).IsHermitian)
    (hermU : ∀ s, (U s z).IsHermitian) (unitM : ∀ s, IsUnit (cauchy (p s) (D s) (U s z)))
    (branch : ∀ s, Filter.EventuallyEq (nhds z) (U s)
      (fun x => x • (1 : Mat I) + Z - ∑ j ∈ Finset.univ.erase s,
        (U j x - (cauchy (p j) (D j) (U j x))⁻¹)))
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsUnit ((LinearMap.id : Module.End ℝ (S → Mat I)) - t • multiLinear (fun j =>
      covariance (p j) (fun a => ((U j z-D j a)⁻¹-cauchy (p j) (D j)
          (U j z))*(cauchy (p j) (D j) (U j z))⁻¹))) :=
  finite_marginal_jacobian_isUnit p _ hp hH
    (differentiated_subordination p D Z U H hU mass unitW hD hermU unitM branch) ht ht₁

/-- Add the value of one unrevealed site to the original color potentials. -/
def effectiveAlphabet [DecidableEq I] (U M : Mat I) (D : A → Mat I) (a : Option A) :=
  a.elim (U-M⁻¹) D

/-- The real Cauchy transform at the common subordination argument is independent
of the fraction of sites revealed, as an exact identity of finite matrices. -/
theorem effective_dilution_mean [DecidableEq I] (p : A → ℝ) (D : A → Mat I) (U M : Mat I)
    (mean : cauchy p D U = M) (unitM : IsUnit M) (t : ℝ) :
    cauchy (dilute t p) (effectiveAlphabet U M D) U = M := by
  have opt : (fun a => (U-effectiveAlphabet U M D a)⁻¹) =
      (fun a : Option A => a.elim M (fun j => (U-D j)⁻¹)) := by
    funext a
    cases a with
    | some j => rfl
    | none =>
      simpa [effectiveAlphabet] using M.nonsing_inv_nonsing_inv (M.isUnit_iff_isUnit_det.mp unitM)
  unfold cauchy
  simp_rw [congrFun opt]
  exact dilution_mean t p _ M mean

/-- The derivative of the diluted transform has exactly the exposed fraction of
the original covariance, including the two extremal mixtures. -/
theorem effective_dilution_covariance [DecidableEq I] (p : A → ℝ) (D : A → Mat I)
    (U M X : Mat I) (unitM : IsUnit M) (t : ℝ) :
    covariance (dilute t p) (fun a => ((U-effectiveAlphabet U M D a)⁻¹-M)*M⁻¹) X =
      t • covariance p (fun a => ((U-D a)⁻¹-M)*M⁻¹) X := by
  have opt : (fun a => ((U-effectiveAlphabet U M D a)⁻¹-M)*M⁻¹) =
      (fun a : Option A => a.elim 0 (fun j => ((U-D j)⁻¹-M)*M⁻¹)) := by
    funext a
    cases a with
    | some j => rfl
    | none => simp [effectiveAlphabet, M.nonsing_inv_nonsing_inv (M.isUnit_iff_isUnit_det.mp unitM)]
  rw [opt]
  exact dilution_covariance t p _ X

/-- The sum of fully effective site potentials yields the constant initial pencil. -/
theorem fully_effective_pencil [DecidableEq I] (U : S → Mat I) (M Z : Mat I)
    (balance : ∑ s, U s = Z + ((Fintype.card S : ℝ) - 1) • M⁻¹) :
    (∑ s, (U s-M⁻¹)) - Z = -M⁻¹ := by
  rw [Finset.sum_sub_distrib, balance, sub_smul, one_smul, Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]
  abel

omit [Fintype I] in
private noncomputable local instance matrixFiniteReal [Finite I] : Module.Finite ℝ (Mat I) := by
  let := Fintype.ofFinite I
  exact Module.Finite.trans (R := ℝ) ℂ (Mat I)

/-- Full multivariate Fréchet derivative of the effective potential on all complex
matrix entries, viewed as a real vector space. -/
theorem effective_fderiv [DecidableEq I] (p : A → ℝ) (D : A → Mat I) (U : Mat I)
    (mass : ∑ a, p a = 1) (unitW : ∀ a, IsUnit (U - D a))
    (hD : ∀ a, (D a).IsHermitian) (hermU : U.IsHermitian)
    (unitM : IsUnit (cauchy p D U)) :
    HasFDerivAt (fun X => X-(cauchy p D X)⁻¹)
      (-LinearMap.toContinuousLinearMap
          (covariance p (fun a => ((U-D a)⁻¹-cauchy p D U)*(cauchy p D U)⁻¹))) U := by
  have invDiff (M : Mat I) (u : IsUnit M) : DifferentiableAt ℝ (fun X : Mat I => X⁻¹) M := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using (differentiableAt_inverse (𝕜 := ℝ) u)
  have summand (a : A) : DifferentiableAt ℝ (fun X => p a • (X-D a)⁻¹) U :=
    ((invDiff _ (unitW a)).comp U (differentiableAt_id.sub_const (D a))).const_smul (p a)
  have df : DifferentiableAt ℝ (fun X => X-(cauchy p D X)⁻¹) U :=
    differentiableAt_id.sub ((invDiff _ unitM).comp U (DifferentiableAt.fun_sum (u := Finset.univ)
        (fun a _ => summand a)))
  apply df.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro Y
  let line := fun t : ℝ => U + t • Y
  have hl : HasDerivAt line Y 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add U
  have hu : line 0=U := by simp [line]
  have hu' : ∀ a, IsUnit (line 0-D a) := hu ▸ unitW
  have herm' : (line 0).IsHermitian := hu ▸ hermU
  have um' : IsUnit (cauchy p D (line 0)) := hu ▸ unitM
  have e := effective_deriv p D hl mass hu' hD herm' um'
  have pred := df.hasFDerivAt
  rw [←hu] at pred
  have ident := (pred.comp_hasDerivAt 0 hl).unique e
  simpa [hu, LinearMap.coe_toContinuousLinearMap'] using ident

/-- Multiway residual in a neighborhood of a common regular matrix argument. -/
def residual [DecidableEq I] [DecidableEq S] (p : S → A → ℝ) (D : S → A → Mat I)
    (Z : Mat I) (U : S → Mat I) (s : S) : Mat I :=
  U s - Z + ∑ j ∈ Finset.univ.erase s, (U j-(cauchy (p j) (D j) (U j))⁻¹)

/-- Actual Fréchet derivative of the coupled multivariate subordination residual. -/
theorem residual_fderiv [DecidableEq I] [DecidableEq S]
    (p : S → A → ℝ) (D : S → A → Mat I) (Z : Mat I) (U : S → Mat I)
    (mass : ∀ s, ∑ a, p s a = 1) (unitW : ∀ s a, IsUnit (U s - D s a))
    (hD : ∀ s a, (D s a).IsHermitian) (hermU : ∀ s, (U s).IsHermitian)
    (unitM : ∀ s, IsUnit (cauchy (p s) (D s) (U s))) :
    HasFDerivAt (residual p D Z) (LinearMap.toContinuousLinearMap
      (LinearMap.id - multiLinear (fun s => covariance (p s) (fun a =>
        ((U s-D s a)⁻¹-cauchy (p s) (D s) (U s))*(cauchy (p s) (D s) (U s))⁻¹)))) U := by
  apply hasFDerivAt_pi''
  intro s
  have component (j : S) :=
    (effective_fderiv (p j) (D j) (U j) (mass j) (unitW j) (hD j) (hermU j) (unitM j)).comp U
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : S => Mat I) j U)
  have sum := HasFDerivAt.fun_sum (u := Finset.univ.erase s) (fun j _ => component j)
  have deriv :=
    ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : S => Mat I) s U).sub_const Z).fun_add sum
  apply deriv.congr_fderiv
  apply ContinuousLinearMap.ext
  intro X
  simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    _root_.neg_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap',
    LinearMap.sub_apply, LinearMap.id_coe, id_eq, Pi.sub_apply, Finset.sum_neg_distrib,
        multiLinear]
  abel

private theorem exists_strict_inv [DecidableEq I] {M : Mat I} (unitM : IsUnit M) :
    ∃ f' : Mat I →L[ℝ] Mat I, HasStrictFDerivAt (fun X : Mat I => X⁻¹) f' M := by
  obtain ⟨u, hu⟩ := unitM
  refine ⟨-ContinuousLinearMap.mulLeftRight ℝ (Mat I) (↑u⁻¹) (↑u⁻¹), ?_⟩
  simpa only [Matrix.nonsing_inv_eq_ringInverse, hu] using hasStrictFDerivAt_ringInverse (𝕜 := ℝ) u

/-- The full effective derivative is strict and therefore meets the regularity
hypothesis of the finite-dimensional inverse function theorem. -/
theorem effective_strict_fderiv [DecidableEq I] (p : A → ℝ) (D : A → Mat I) (U : Mat I)
    (mass : ∑ a, p a = 1) (unitW : ∀ a, IsUnit (U - D a))
    (hD : ∀ a, (D a).IsHermitian) (hermU : U.IsHermitian)
    (unitM : IsUnit (cauchy p D U)) :
    HasStrictFDerivAt (fun X => X-(cauchy p D X)⁻¹)
      (-LinearMap.toContinuousLinearMap
          (covariance p (fun a => ((U-D a)⁻¹-cauchy p D U)*(cauchy p D U)⁻¹))) U := by
  choose deriv invEval using fun a => exists_strict_inv (unitW a)
  obtain ⟨_, invMean⟩ := exists_strict_inv unitM
  have each (a : A) :=
      ((invEval a).comp U ((hasStrictFDerivAt_id (𝕜 := ℝ) U).sub_const (D a))).const_smul (p a)
  have cumul := HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun a _ => each a)
  have result := (hasStrictFDerivAt_id (𝕜 := ℝ) U).sub (invMean.comp U cumul)
  have predicted := effective_fderiv p D U mass unitW hD hermU unitM
  exact result.congr_fderiv (result.hasFDerivAt.unique predicted)

/-- Strict Fréchet derivative of the coupled multivariate subordination residual. -/
theorem residual_strict_fderiv [DecidableEq I] [DecidableEq S]
    (p : S → A → ℝ) (D : S → A → Mat I) (Z : Mat I) (U : S → Mat I)
    (mass : ∀ s, ∑ a, p s a = 1) (unitW : ∀ s a, IsUnit (U s - D s a))
    (hD : ∀ s a, (D s a).IsHermitian) (hermU : ∀ s, (U s).IsHermitian)
    (unitM : ∀ s, IsUnit (cauchy (p s) (D s) (U s))) :
    HasStrictFDerivAt (residual p D Z) (LinearMap.toContinuousLinearMap
      (LinearMap.id - multiLinear (fun s => covariance (p s) (fun a =>
        ((U s-D s a)⁻¹-cauchy (p s) (D s) (U s))*(cauchy (p s) (D s) (U s))⁻¹)))) U := by
  apply hasStrictFDerivAt_pi''
  intro s
  have component (j : S) :=
    (effective_strict_fderiv (p j) (D j) (U j) (mass j) (unitW j) (hD j) (hermU j) (unitM j)).comp U
      (hasStrictFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : S => Mat I) j U)
  have sum := HasStrictFDerivAt.fun_sum (u := Finset.univ.erase s) (fun j _ => component j)
  have deriv :=
      ((hasStrictFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : S => Mat I) s U).sub_const Z).fun_add sum
  apply deriv.congr_fderiv
  apply ContinuousLinearMap.ext
  intro X
  simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    _root_.neg_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap',
    LinearMap.sub_apply, LinearMap.id_coe, id_eq, Pi.sub_apply, Finset.sum_neg_distrib,
        multiLinear]
  abel

/-- A finite-marginal residual with an invertible coupled derivative has an
actual local inverse around the specified matrix tuple. -/
theorem residual_local_inverse [DecidableEq I] [DecidableEq S]
    (p : S → A → ℝ) (D : S → A → Mat I) (Z : Mat I) (U : S → Mat I)
    (mass : ∀ s, ∑ a, p s a = 1) (unitW : ∀ s a, IsUnit (U s - D s a))
    (hD : ∀ s a, (D s a).IsHermitian) (hermU : ∀ s, (U s).IsHermitian)
    (unitM : ∀ s, IsUnit (cauchy (p s) (D s) (U s)))
    (regular : IsUnit ((LinearMap.id : Module.End ℝ (S → Mat I)) - multiLinear
        (fun s => covariance (p s) (fun a =>
      ((U s - D s a)⁻¹ - cauchy (p s) (D s) (U s)) * (cauchy (p s) (D s) (U s))⁻¹)))) :
    ∃ e : OpenPartialHomeomorph (S → Mat I)
        (S → Mat I), (e : (S → Mat I) → S → Mat I) = residual p D Z ∧ U ∈ e.source := by
  let F := residual p D Z
  let L : Module.End ℝ (S → Mat I) := LinearMap.id - multiLinear (fun s => covariance (p s)
      (fun a =>
      ((U s-D s a)⁻¹-cauchy (p s) (D s) (U s))*(cauchy (p s) (D s) (U s))⁻¹))
  let e : (S → Mat I) ≃L[ℝ] (S → Mat I) :=
      (LinearEquiv.ofBijective L ((Module.End.isUnit_iff L).mp regular)).toContinuousLinearEquiv
  have he : (e : (S → Mat I) →L[ℝ] (S → Mat I))=LinearMap.toContinuousLinearMap L := by
    apply ContinuousLinearMap.ext
    intro X
    rfl
  have hF : HasStrictFDerivAt F (e : (S → Mat I) →L[ℝ] (S → Mat I)) U := by
    rw [he]
    exact residual_strict_fderiv p D Z U mass unitW hD hermU unitM
  exact ⟨hF.toOpenPartialHomeomorph F, rfl, hF.mem_toOpenPartialHomeomorph_source⟩

/-- At every exposure fraction the diluted coupled residual has the same zero
and is locally invertible there, including along arbitrary complex matrix perturbations.
The given positive derivative tuple can be supplied by `differentiated_subordination`. -/
theorem simultaneous_dilution_local_inverse [DecidableEq I] [DecidableEq S]
    (p : S → A → ℝ) (D : S → A → Mat I) (Z : Mat I) (U M H : S → Mat I)
    (hp : ∀ s a, 0 ≤ p s a) (mass : ∀ s, ∑ a, p s a = 1)
    (unitW : ∀ s a, IsUnit (U s - D s a)) (hD : ∀ s a, (D s a).IsHermitian)
    (hermU : ∀ s, (U s).IsHermitian) (mean : ∀ s, cauchy (p s) (D s) (U s) = M s)
    (unitM : ∀ s, IsUnit (M s)) (hH : ∀ s, (H s).PosSemidef)
    (derivatives : ∀ s, H s = 1 + multi (fun j => covariance (p j)
        (fun a => ((U j - D j a)⁻¹ - M j) * (M j)⁻¹)) H s)
    (root : residual p D Z U = 0) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ e : OpenPartialHomeomorph (S → Mat I) (S → Mat I),
      (e : (S → Mat I) → S → Mat I) = residual (fun s => dilute t (p s))
        (fun s => effectiveAlphabet (U s) (M s) (D s)) Z ∧ U ∈ e.source ∧ e U=0 := by
  let p' (s : S) := dilute t (p s)
  let D' (s : S) := effectiveAlphabet (U s) (M s) (D s)
  let K (s : S) := covariance (p s) (fun a => ((U s-D s a)⁻¹-M s)*(M s)⁻¹)
  let L (s : S) := covariance (p' s)
      (fun a => ((U s-D' s a)⁻¹-cauchy (p' s) (D' s) (U s))*(cauchy (p' s) (D' s) (U s))⁻¹)
  have augMass (s : S) : ∑ a, p' s a=1 := by
    rw [Fintype.sum_option]
    simp only [p', dilute, ←Finset.mul_sum, mass, mul_one, sub_add_cancel]
  have augMean (s : S) : cauchy (p' s) (D' s) (U s)=M s :=
    effective_dilution_mean _ _ _ _ (mean s) (unitM s) t
  have hermM (s : S) : (M s).IsHermitian := by
    rw [←mean s]
    unfold Matrix.IsHermitian cauchy
    simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        fun a => ((hermU s).sub (hD s a)).inv.eq]
  have augHerm (s : S) (a : Option A) : (D' s a).IsHermitian := by
    cases a with
    | some a => exact hD s a
    | none => exact (hermU s).sub (hermM s).inv
  have augUnit (s : S) (a : Option A) : IsUnit (U s-D' s a) := by
    cases a with
    | some a => exact unitW s a
    | none =>
      change IsUnit (U s-(U s-(M s)⁻¹))
      rw [sub_sub_cancel]
      obtain ⟨u, hu⟩ := unitM s
      rw [←hu, ←Matrix.coe_units_inv]
      exact u⁻¹.isUnit
  have scaled (s : S) : L s = t • K s := by
    apply LinearMap.ext
    intro X
    simp only [L, K, LinearMap.smul_apply, augMean]
    exact effective_dilution_covariance _ _ _ _ _ (unitM s) t
  have mulScaled : multiLinear L=t • multiLinear K := by
    apply LinearMap.ext
    intro X
    funext s
    change (∑ j ∈ Finset.univ.erase s, L j (X j)) = t • ∑ j ∈ Finset.univ.erase s, K j (X j)
    simp only [scaled, LinearMap.smul_apply, Finset.smul_sum]
  have regular : IsUnit ((LinearMap.id : Module.End ℝ (S → Mat I))-multiLinear L) := by
    rw [mulScaled]
    exact finite_marginal_jacobian_isUnit p _ hp hH derivatives ht ht₁
  obtain ⟨e, he, heU⟩ := residual_local_inverse p' D' Z U augMass augUnit augHerm hermU
    (fun s => augMean s ▸ unitM s) regular
  refine ⟨e, he, heU, ?_⟩
  rw [show e U = residual p' D' Z U from congrFun he U, ←root]
  funext s
  simp only [residual, augMean, mean]

/-- Inverting the actual coupled covariance Jacobian preserves the positive cone.
For a perturbation by the identity every component of the derivative dominates the identity. -/
theorem positive_jacobian_inverse [DecidableEq S] [DecidableEq I]
    (p : S → A → ℝ) (B : S → A → Mat I) (hp : ∀ s a, 0 ≤ p s a)
    {H : S → Mat I} (hH : ∀ s, (H s).PosSemidef)
    (eq : ∀ s, H s = 1 + multi (fun j => covariance (p j) (B j)) H s)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (Z : S → Mat I) (hZ : ∀ s, (Z s).PosSemidef) :
    ∃! X : S → Mat I, (∀ s, X s = Z s + t • multi (fun j => covariance (p j) (B j)) X s) ∧
      ∀ s, (X s-Z s).PosSemidef := by
  let K (s : S) := covariance (p s) (B s)
  let T := t • multiLinear K
  let J := (LinearMap.id : Module.End ℝ (S → Mat I))-T
  have regular : IsUnit J := finite_marginal_jacobian_isUnit p B hp hH eq ht ht₁
  obtain ⟨oneToOne, onto⟩ := (Module.End.isUnit_iff J).mp regular
  obtain ⟨X, hX⟩ := onto Z
  have char (Y : S → Mat I) : J Y=Z ↔ ∀ s, Y s=Z s+t • multi K Y s := by
    constructor
    · intro h s
      have hj := congrFun h s
      change Y s - t • multi K Y s=Z s at hj
      rw [←hj]
      abel
    · intro h
      funext s
      change Y s - t • multi K Y s=Z s
      nth_rw 1 [h s]
      abel
  have sol := (char X).mp hX
  let Y := fun s => (X s)ᴴ
  have hy : J Y=Z := by
    apply (char Y).mpr
    intro s
    have z := congrArg Matrix.conjTranspose (sol s)
    simpa [Y, multi, K, covariance_adjoint, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_add, (hZ s).isHermitian.eq] using z
  have herm (s : S) : (X s).IsHermitian := congrFun (oneToOne (hy.trans hX.symm)) s
  have positive := positive_derivative_solution K (fun s _ hx => covariance_pos _ (hp s) _ hx)
    hH eq ht ht₁ herm hZ sol
  refine ⟨X, ⟨sol, fun s => ?_⟩, ?_⟩
  · have h := psd_real_smul (multi_pos K (fun s _ hx => covariance_pos _ (hp s) _ hx) positive s) ht
    have remove : X s-Z s = t • multi K X s := by nth_rw 1 [sol s]; abel
    rwa [remove]
  · intro V other
    exact oneToOne (((char V).mpr other.1).trans hX.symm)

/-- The centered two-resolvent identity applies also to distinct non-Hermitian arguments. -/
theorem center_mixed_moment (p : A → ℝ) (W V : A → Mat I) (M N X : Mat I)
    (mass : ∑ a, p a = 1) (meanW : ∑ a, p a • W a = M) (meanV : ∑ a, p a • V a = N) :
    ∑ a, p a • ((W a-M)*X*(V a-N)) = ∑ a, p a • (W a*X*V a) - M*X*N := by
  have first : ∑ a, p a • (M*X*V a) = M*X*N := by
    rw [←meanV, Matrix.mul_sum]
    simp [Matrix.mul_smul]
  have second : ∑ a, p a • (W a*X*N) = M*X*N := by
    rw [←meanW, Matrix.sum_mul, Matrix.sum_mul]
    simp [Matrix.smul_mul]
  have constant : ∑ a, p a • (M*X*N) = M*X*N := by simp [←Finset.sum_smul, mass]
  simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub, Finset.sum_sub_distrib,
      first, second, constant]
  abel

/-- A two-sided matrix inverse difference in the order used by subordination. -/
theorem inverse_gap_identity [DecidableEq I] (X Y : Mat I) (uX : IsUnit X) (uY : IsUnit Y) :
    Y⁻¹-X⁻¹=X⁻¹*(X-Y)*Y⁻¹ := by
  have xx := X.nonsing_inv_mul (X.isUnit_iff_isUnit_det.mp uX)
  have yy := Y.mul_nonsing_inv (Y.isUnit_iff_isUnit_det.mp uY)
  rw [Matrix.mul_sub, Matrix.sub_mul, xx, Matrix.one_mul, Matrix.mul_assoc, yy, Matrix.mul_one]

/-- Exact mixed two-point kernel for the reciprocal Cauchy transform, prior to
the row-column Cauchy--Schwarz estimate used for upper-half-plane uniqueness. -/
theorem reciprocal_two_point_kernel [DecidableEq I] (p : A → ℝ) (D : A → Mat I)
    (X Y M N : Mat I) (mass : ∑ a, p a = 1) (mx : cauchy p D X = M) (my : cauchy p D Y = N)
    (ux : ∀ a, IsUnit (X - D a)) (uy : ∀ a, IsUnit (Y - D a)) (um : IsUnit M) (un : IsUnit N) :
    (M⁻¹-X)-(N⁻¹-Y) =
      M⁻¹ * (∑ a, p a • (((X-D a)⁻¹-M)*(X-Y)*((Y-D a)⁻¹-N))) * N⁻¹ := by
  have diff (a : A) : (Y-D a)⁻¹-(X-D a)⁻¹=(X-D a)⁻¹*(X-Y)*(Y-D a)⁻¹ := by
    have h : X-D a-(Y-D a)=X-Y := by abel
    simpa only [h] using inverse_gap_identity _ _ (ux a) (uy a)
  have between : ∑ a, p a • ((X-D a)⁻¹*(X-Y)*(Y-D a)⁻¹) = N-M := by
    simp only [←diff, smul_sub, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) my mx
  have invdiff : M⁻¹*(N-M)*N⁻¹=M⁻¹-N⁻¹ := by
    have m := M.nonsing_inv_mul (M.isUnit_iff_isUnit_det.mp um)
    have n := N.mul_nonsing_inv (N.isUnit_iff_isUnit_det.mp un)
    rw [Matrix.mul_sub, Matrix.sub_mul, m, Matrix.one_mul, Matrix.mul_assoc, n, Matrix.mul_one]
  have cancellation : M⁻¹*(M*(X-Y)*N)*N⁻¹=X-Y := by
    calc
      _ = (M⁻¹*M)*(X-Y)*(N*N⁻¹) := by simp [Matrix.mul_assoc]
      _ = X-Y := by rw [M.nonsing_inv_mul (M.isUnit_iff_isUnit_det.mp um),
          N.mul_nonsing_inv (N.isUnit_iff_isUnit_det.mp un)]; simp
  rw [center_mixed_moment p _ _ M N (X-Y) mass mx my, between, Matrix.mul_sub, Matrix.sub_mul,
    invdiff, cancellation]
  abel

/-- A mixed covariance with independent left and right Kraus coefficients. -/
def mixed (p : A → ℝ) (L R : A → Mat I) (X : Mat I) :=
  ∑ a, p a • ((L a)ᴴ*X*R a)

private def doubled (X Y : Mat I) : Mat (I ⊕ I) := fromBlocks X 0 0 Y
private def off (X : Mat I) : Mat (I ⊕ I) := fromBlocks 0 X Xᴴ 0

open scoped MatrixOrder in
omit [Fintype I] in
private theorem double_psd [Finite I] {X Y : Mat I} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (doubled X Y).PosSemidef := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨F, hf⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  obtain ⟨G, hg⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.nonneg
  apply Matrix.nonneg_iff_posSemidef.mp
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr
  refine ⟨doubled F G, ?_⟩
  simp [doubled, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply, hf, hg]

private theorem covariance_doubled (p : A → ℝ) (L R : A → Mat I) (X Y : Mat I) :
    covariance p (fun a => doubled (L a) (R a)) (doubled X Y) =
      doubled (covariance p L X) (covariance p R Y) := by
  simp only [doubled, covariance, LinearMap.coe_mk, AddHom.coe_mk, fromBlocks_conjTranspose,
    fromBlocks_multiply, conjTranspose_zero, zero_mul, mul_zero, add_zero, zero_add]
  ext i j
  cases i <;> cases j <;> simp [Matrix.sum_apply, Matrix.smul_apply]

private theorem covariance_off (p : A → ℝ) (L R : A → Mat I) (X : Mat I) :
    covariance p (fun a => doubled (L a) (R a)) (off X) = off (mixed p L R X) := by
  simp only [doubled, off, covariance, mixed, LinearMap.coe_mk, AddHom.coe_mk,
      fromBlocks_conjTranspose,
    fromBlocks_multiply, conjTranspose_zero, zero_mul, mul_zero, add_zero, zero_add]
  ext i j
  cases i <;> cases j <;> simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A mixed two-solution kernel has no fixed vector if its left and right
positive covariance equations have order units with strict common slack.
This implements the doubled block proof of the upper-half-plane uniqueness test. -/
theorem mixed_fixed_point_zero [DecidableEq I] [DecidableEq S]
    (p : S → A → ℝ) (L R : S → A → Mat I) (hp : ∀ s a, 0 ≤ p s a)
    (H G D : S → Mat I) (hH : ∀ s, (H s).PosSemidef) (hG : ∀ s, (G s).PosSemidef)
    (eqH : ∀ s, H s = 1 + multi (fun j => covariance (p j) (L j)) H s)
    (eqG : ∀ s, G s = 1 + multi (fun j => covariance (p j) (R j)) G s)
    (fixed : ∀ s, D s = ∑ j ∈ Finset.univ.erase s, mixed (p j) (L j) (R j) (D j)) : D=0 := by
  let K (s : S) := covariance (p s) (fun a => doubled (L s a) (R s a))
  let W := fun s => doubled (H s) (G s)
  let X := fun s => off (D s)
  have heq (s : S) : W s=1+multi K W s := by
    change doubled (H s) (G s)=1+∑ j ∈ Finset.univ.erase s, K j (W j)
    have val (j : S) : K j (W j)=doubled (covariance (p j) (L j) (H j))
        (covariance (p j) (R j) (G j)) :=
      covariance_doubled _ _ _ _ _
    rw [congrArg₂ doubled (eqH s) (eqG s)]
    simp only [val, multi]
    ext i j
    cases i <;> cases j <;> simp [doubled, Matrix.sum_apply, Matrix.add_apply, Matrix.one_apply]
  have hx (s : S) : (X s).IsHermitian := by
    simp [X, off, Matrix.IsHermitian, fromBlocks_conjTranspose]
  have hf : (fun Y s => (1 : ℝ) • multi K Y s) X = X := by
    funext s
    change (1 : ℝ) • multi K X s = X s
    rw [one_smul]
    change (∑ j ∈ Finset.univ.erase s, K j (off (D j)))=off (D s)
    calc
      _ = ∑ j ∈ Finset.univ.erase s, off (mixed (p j) (L j) (R j) (D j)) := by
        exact Finset.sum_congr rfl (fun j _ => covariance_off _ _ _ _)
      _ = off (∑ j ∈ Finset.univ.erase s, mixed (p j) (L j) (R j) (D j)) := by
        ext i j
        cases i <;> cases j <;> simp [off, Matrix.sum_apply, Matrix.conjTranspose_sum]
      _ = off (D s) := congrArg off (fixed s).symm
  have z := homogeneous_derivative_unique K (fun s _ hit => covariance_pos _ (hp s) _ hit)
    (fun s => double_psd (hH s) (hG s)) heq (zero_le_one : (0 : ℝ) ≤ 1) (le_refl _) X hx hf
  funext s
  ext i j
  exact congrArg (fun A : Mat (I⊕I) => A (Sum.inl i) (Sum.inr j)) (congrFun z s)

/-- The left Kraus coefficient in the two-point resolvent identity. -/
def leftKraus [DecidableEq I] (D : A → Mat I) (Q M : Mat I) (a : A) :=
  (((Q - D a)⁻¹ - M)ᴴ) * (M⁻¹)ᴴ

/-- The right Kraus coefficient in the two-point resolvent identity. -/
def rightKraus [DecidableEq I] (D : A → Mat I) (Q M : Mat I) (a : A) :=
  ((Q - D a)⁻¹ - M) * M⁻¹

private theorem two_point_mixed [DecidableEq I] (p : A → ℝ) (D : A → Mat I)
    (X Y M N : Mat I) (mass : ∑ a, p a = 1) (mx : cauchy p D X = M) (my : cauchy p D Y = N)
    (ux : ∀ a, IsUnit (X - D a)) (uy : ∀ a, IsUnit (Y - D a)) (um : IsUnit M) (un : IsUnit N) :
    (M⁻¹-X)-(N⁻¹-Y)=mixed p (leftKraus D X M) (rightKraus D Y N) (X-Y) := by
  rw [reciprocal_two_point_kernel p D X Y M N mass mx my ux uy um un]
  simp [mixed, leftKraus, rightKraus, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_assoc]

/-- Two simultaneous regular solutions with the normalized positive left and
right imaginary-part identities must coincide. The matrix arguments themselves
need not commute or be Hermitian. -/
theorem two_point_solution_unique [DecidableEq I] [DecidableEq S]
    (p : S → A → ℝ) (D : S → A → Mat I) (Z : Mat I) (Q R M N H G : S → Mat I)
    (hp : ∀ s a, 0 ≤ p s a) (mass : ∀ s, ∑ a, p s a = 1)
    (mq : ∀ s, cauchy (p s) (D s) (Q s) = M s) (mr : ∀ s, cauchy (p s) (D s) (R s) = N s)
    (uq : ∀ s a, IsUnit (Q s - D s a)) (ur : ∀ s a, IsUnit (R s - D s a))
    (um : ∀ s, IsUnit (M s)) (un : ∀ s, IsUnit (N s))
    (solQ : ∀ s, Q s = Z + ∑ j ∈ Finset.univ.erase s, ((M j)⁻¹ - Q j))
    (solR : ∀ s, R s = Z + ∑ j ∈ Finset.univ.erase s, ((N j)⁻¹ - R j))
    (hH : ∀ s, (H s).PosSemidef) (hG : ∀ s, (G s).PosSemidef)
    (wardL : ∀ s, H s = 1 + multi (fun j => covariance (p j) (leftKraus (D j) (Q j) (M j))) H s)
    (wardR : ∀ s, G s = 1 + multi (fun j => covariance (p j) (rightKraus (D j) (R j) (N j))) G s) :
        Q=R := by
  have fixed (s : S) : (Q-R) s=∑ j ∈ Finset.univ.erase s,
      mixed (p j) (leftKraus (D j) (Q j) (M j)) (rightKraus (D j) (R j) (N j)) ((Q-R) j) := by
    change Q s-R s = _
    rw [solQ s, solR s, add_sub_add_left_eq_sub, ←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => two_point_mixed (p j) (D j) (Q j) (R j) (M j) (N j)
      (mass j) (mq j) (mr j) (uq j) (ur j) (um j) (un j))
  exact sub_eq_zero.mp (mixed_fixed_point_zero p _ _ hp H G (Q-R) hH hG wardL wardR fixed)

private theorem star_solution_data [DecidableEq I] (p : A → ℝ) (D : A → Mat I) (X M : Mat I)
    (hD : ∀ a, (D a).IsHermitian) (mean : cauchy p D X = M) (units : ∀ a, IsUnit (X - D a)) :
    cauchy p D Xᴴ=Mᴴ ∧ (∀ a, IsUnit (Xᴴ-D a)) ∧
      leftKraus D Xᴴ Mᴴ = rightKraus D X M ∧ rightKraus D Xᴴ Mᴴ = leftKraus D X M := by
  have swap (a : A) : Xᴴ-D a=(X-D a)ᴴ := by simp [Matrix.conjTranspose_sub, (hD a).eq]
  have w (a : A) : (Xᴴ-D a)⁻¹=((X-D a)⁻¹)ᴴ := by rw [swap, conjTranspose_nonsing_inv]
  constructor
  · rw [←mean]
    simp [cauchy, w, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  constructor
  · intro a
    rw [swap]
    exact isUnit_star.mpr (units a)
  constructor <;> funext a <;> simp [leftKraus, rightKraus, w, Matrix.conjTranspose_sub,
    ←Matrix.conjTranspose_nonsing_inv]

/-- Both normalized resolvent imaginary-part identities follow from the same
exact mixed difference kernel; positivity is only needed in the uniqueness step. -/
private theorem paired_ward [DecidableEq I] (p : A → ℝ) (D : A → Mat I) (Q M : Mat I)
    (mass : ∑ a, p a = 1) (hD : ∀ a, (D a).IsHermitian) (mean : cauchy p D Q = M)
    (units : ∀ a, IsUnit (Q - D a)) (um : IsUnit M) (z : ℂ) :
    z • ((M⁻¹-Q)-(M⁻¹-Q)ᴴ) = covariance p (leftKraus D Q M) (z • (Q-Qᴴ)) ∧
    z • ((M⁻¹-Q)-(M⁻¹-Q)ᴴ) = covariance p (rightKraus D Q M) (z • (Q-Qᴴ)) := by
  obtain ⟨ms, us, l, r⟩ := star_solution_data p D Q M hD mean units
  have mu : IsUnit Mᴴ := isUnit_star.mpr um
  have forward := two_point_mixed p D Q Qᴴ M Mᴴ mass mean ms units us um mu
  have back := two_point_mixed p D Qᴴ Q Mᴴ M mass ms mean us units mu um
  rw [r] at forward
  rw [l] at back
  have adj : (M⁻¹-Q)ᴴ=(Mᴴ)⁻¹-Qᴴ := by simp [conjTranspose_sub, conjTranspose_nonsing_inv]
  have a : (M⁻¹-Q)-(M⁻¹-Q)ᴴ = covariance p (leftKraus D Q M) (Q-Qᴴ) := adj ▸ forward
  have b : (M⁻¹-Q)ᴴ-(M⁻¹-Q) = covariance p (rightKraus D Q M) (Qᴴ-Q) := adj ▸ back
  rw [←neg_sub Q Qᴴ, map_neg] at b
  constructor
  · rw [covariance_complex_smul, a]
  · rw [covariance_complex_smul, ←neg_sub (M⁻¹-Q)ᴴ (M⁻¹-Q), b, neg_neg]

/-- Finite-dimensional uniqueness of the physical upper-half-plane solution of
simultaneous operator-valued additive subordination. In the usual scalar height
normalization `c = 1/(2 i η)`, the two positivity hypotheses state nonnegative
imaginary parts of the candidate solutions. -/
theorem upper_solution_unique [DecidableEq I] [DecidableEq S]
    (p : S → A → ℝ) (D : S → A → Mat I) (Z : Mat I) (Q R M N : S → Mat I) (c : ℂ)
    (hp : ∀ s a, 0 ≤ p s a) (mass : ∀ s, ∑ a, p s a = 1) (hD : ∀ s a, (D s a).IsHermitian)
    (mq : ∀ s, cauchy (p s) (D s) (Q s) = M s) (mr : ∀ s, cauchy (p s) (D s) (R s) = N s)
    (uq : ∀ s a, IsUnit (Q s - D s a)) (ur : ∀ s a, IsUnit (R s - D s a))
    (um : ∀ s, IsUnit (M s)) (un : ∀ s, IsUnit (N s))
    (solQ : ∀ s, Q s = Z + ∑ j ∈ Finset.univ.erase s, ((M j)⁻¹ - Q j))
    (solR : ∀ s, R s = Z + ∑ j ∈ Finset.univ.erase s, ((N j)⁻¹ - R j))
    (height : c • (Z - Zᴴ) = 1)
    (hQ : ∀ s, (c • (Q s - (Q s)ᴴ)).PosSemidef)
        (hR : ∀ s, (c • (R s - (R s)ᴴ)).PosSemidef) : Q=R := by
  have imaginary (V T : S → Mat I) (sol : ∀ s, V s=Z+∑ j ∈ Finset.univ.erase s, ((T j)⁻¹-V j))
      (s : S) :
      c • (V s-(V s)ᴴ) = 1 + ∑ j ∈ Finset.univ.erase s, c • (((T j)⁻¹-V j)-((T j)⁻¹-V j)ᴴ) := by
    nth_rw 1 [sol s]
    rw [(congrArg Matrix.conjTranspose (sol s)), Matrix.conjTranspose_add, Matrix.conjTranspose_sum]
    rw [add_sub_add_comm, smul_add, height, ←Finset.sum_sub_distrib, Finset.smul_sum]
  apply two_point_solution_unique p D Z Q R M N _ _ hp mass mq mr uq ur um un solQ solR hQ hR
  · intro s
    rw [imaginary Q M solQ s]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => (paired_ward (p j) (D j) _ _ (mass j)
        (hD j) (mq j) (uq j) (um j) c).1)
  · intro s
    rw [imaginary R N solR s]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => (paired_ward (p j) (D j) _ _ (mass j)
        (hD j) (mr j) (ur j) (un j) c).2)


end RandomColorSubordination

end

end Papers.fourier_ten_percent
