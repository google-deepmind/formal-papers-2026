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

public import Papers.fourier_ten_percent.FourierLogarithmicTail
public import Papers.fourier_ten_percent.FourierPavingReductionBlocks
public import Papers.fourier_ten_percent.FourierMatrixConcentrationHistory
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Logarithmic parameters for the two-basis revelation schedule. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierRevelationRates

open Filter FourierLogarithmicTail
open scoped Topology Matrix Matrix.Norms.L2Operator

/-- Natural logarithm of the matrix dimension. -/
@[expose] def L (n : ℕ) : ℝ := Real.log n
/-- Even moment order used in the revelation estimate. -/
@[expose] def momentOrder (n : ℕ) : ℕ := 2 * ⌈L n⌉₊
/-- Reciprocal of the specified power of the logarithm of the dimension. -/
@[expose] def invLog (e : ℕ) (n : ℕ) : ℝ := 1 / L n^e
/-- Number of revelation batches used at target decay exponent `A`. -/
@[expose] def batchCount (A : ℝ) (n : ℕ) : ℕ := ⌈(A+2)*L n^17⌉₊

/-- The dimension-prefactored finite product matrix concentration bound. -/
@[expose] def momentBound (n : ℕ) (v t : ℝ) : ℝ :=
  (n:ℝ) * (2*(momentOrder n:ℝ)*v)^(momentOrder n) / t^(2*momentOrder n)

theorem log_grows : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem parameters : ∀ᶠ n : ℕ in atTop,
    0 < invLog 16 n ∧ invLog 16 n ≤ 1 ∧ 0 < invLog 2 n ∧ 0 < momentOrder n ∧
    invLog 16 n * invLog 2 n = invLog 18 n := by
  filter_upwards [log_grows.eventually_ge_atTop 1] with n hn
  have h : 0 < L n := by linarith
  refine ⟨by dsimp [invLog]; positivity, ?_, by dsimp [invLog]; positivity, ?_, ?_⟩
  · exact (div_le_one (pow_pos h 16)).mpr (one_le_pow₀ hn)
  · unfold momentOrder
    exact Nat.mul_pos (by decide) (Nat.ceil_pos.mpr h)
  · dsimp [invLog]; field_simp

private theorem absorb {n : ℕ} (hn : 0 < (n : ℝ)) (A B : ℝ) :
    (n:ℝ)^B * (n:ℝ)^(-(A+B)) = (n:ℝ)^(-A) := by
  rw [← Real.rpow_add hn]; congr 1; ring

private theorem log_power_le_nat (e : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C*(L n)^e ≤ n := by
  have little := (isLittleO_log_rpow_rpow_atTop (e:ℝ) (s := 1) zero_lt_one).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [little.bound (by positivity : 0 < 1/(C+1)), log_grows.eventually_ge_atTop 1]
    with n h hn
  have hp : 0 ≤ Real.log n := (by linarith : 0≤L n)
  have small : (L n)^e ≤ (1/(C+1))*(n:ℝ) := by
    simpa only [L, Function.comp_apply, Real.rpow_one,Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hp e),abs_of_nonneg (show 0≤(n:ℝ) from Nat.cast_nonneg _)] using h
  have val := mul_le_mul_of_nonneg_left small (show 0 ≤ C+1 by linarith)
  have eq : (C+1) * (1/(C+1)*(n:ℝ)) = n := by field_simp
  rw [eq] at val
  exact (mul_le_mul_of_nonneg_right (by linarith : C≤C+1) (pow_nonneg hp _)).trans val

/-- The grid length is at most n eventually even after choosing the exponent
in its prefactor to give an arbitrary power of decay for unrevealed sites. -/
theorem batchCount_le (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, (batchCount A n : ℝ) ≤ n := by
  filter_upwards [log_power_le_nat 17 (by linarith : 0≤2*(A+2)),
    log_grows.eventually_ge_atTop 1, eventually_ge_atTop (2:ℕ)] with n h hn hn2
  have real2 : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hp : 0 ≤ L n := by linarith
  have hr := Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0≤A+2) (pow_nonneg hp 17))
  change (⌈(A+2)*L n^17⌉₊:ℝ) ≤ n
  linarith

/-- The numerical upper bound for the probability of any missing site after the final stage. -/
theorem missing_rate (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*(1-invLog 16 n)^(batchCount A n) ≤ (n:ℝ)^(-(A+1)) := by
  filter_upwards [parameters, log_grows.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with n h hn hn'
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lp : 0 < L n := by linarith
  have base : 1-invLog 16 n ≤ Real.exp (-invLog 16 n) := by
    linarith [Real.add_one_le_exp (-invLog 16 n)]
  have jobs := Nat.le_ceil ((A+2)*L n^17)
  change (A+2)*L n^17 ≤ (batchCount A n : ℝ) at jobs
  have total := mul_le_mul_of_nonneg_right jobs h.1.le
  have cancel : (A+2)*L n^17*invLog 16 n = (A+2)*L n := by
    dsimp [invLog]; field_simp
  rw [cancel] at total
  calc
    _ ≤ (n:ℝ) * (Real.exp (-invLog 16 n))^(batchCount A n) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h.2.1) base _) npos.le
    _ = (n:ℝ) * Real.exp ((batchCount A n:ℝ)*(-invLog 16 n)) := by rw [Real.exp_nat_mul]
    _ ≤ (n:ℝ)*(n:ℝ)^(-(A+2)) := by
      apply mul_le_mul_of_nonneg_left _ npos.le
      rw [Real.rpow_def_of_pos npos]
      apply Real.exp_le_exp.mpr
      change (batchCount A n:ℝ)*(-invLog 16 n) ≤ L n * -(A+2)
      linarith
    _ = _ := by simpa only [Real.rpow_one,show A+1+1=A+2 by ring] using absorb npos (A+1) 1

/-- Any inverse-logarithmic variance bound with two spare powers of log
gives arbitrary polynomial decay at the indicated threshold. -/
theorem moment_rate (v : ℕ → ℝ) (e : ℕ) {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (nonneg : ∀ᶠ n in atTop, 0 ≤ v n)
    (var : ∀ᶠ n in atTop, v n ≤ C * invLog (2 * e + 2) n) :
    ∀ᶠ n : ℕ in atTop, momentBound n (v n) (invLog e n) ≤ (n:ℝ)^(-A) := by
  let q n := 2*(momentOrder n:ℝ)*v n / (invLog e n)^2
  have tends : Tendsto q atTop (𝓝 0) := by
    apply variance_ratio_tendsto_zero v (invLog e) e hC nonneg
    · simpa [invLog,L,div_eq_mul_inv] using var
    · exact Eventually.of_forall (fun _ => le_rfl)
  have pos : ∀ᶠ n in atTop, 0 ≤ q n := by
    filter_upwards [nonneg] with n hn
    dsimp [q]; positivity
  have h := dimension_power_tail (fun n => (n:ℝ)) q (C := 1) (A := A) zero_le_one hA
    (Eventually.of_forall (fun n => by simp)) pos tends
  filter_upwards [h] with n hn
  have eq : momentBound n (v n) (invLog e n) = (n:ℝ) * (q n)^(momentOrder n) := by
    simp only [momentBound, q, div_pow, ← pow_mul]
    ring
  rw [eq]
  simpa only [momentOrder,L,one_mul] using hn

private theorem invLog_anti {a b n : ℕ} (h : a ≤ b) (hL : 1 ≤ L n) :
    invLog b n ≤ invLog a n := by
  exact one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hL h)

/-- Both the signed two-basis drift at θε and the positive capture at θ have
arbitrary polynomial tail bounds for leverage (log n)^(-80). -/
theorem window_rates (A C : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop,
      momentBound n ((2*C)^2*(2*invLog 80 n)*2) (invLog 18 n) ≤ (n:ℝ)^(-A) ∧
      momentBound n (4*(2*invLog 80 n)*2) (invLog 16 n) ≤ (n:ℝ)^(-A) := by
  have rate (e : ℕ) (he : 2*e+2 ≤ 80) (D : ℝ) (hD : 0 ≤ D) :=
    moment_rate (fun n => D*invLog 80 n) e (C := D) (A := A) hD hA
      (by filter_upwards [log_grows.eventually_ge_atTop 1] with n hn
          dsimp [invLog]; positivity)
      (by filter_upwards [log_grows.eventually_ge_atTop 1] with n hn
          exact mul_le_mul_of_nonneg_left (invLog_anti he hn) hD)
  filter_upwards [rate 18 (by decide) (4*(2*C)^2) (by positivity),
    rate 16 (by decide) 16 (by norm_num)] with n drift capture
  constructor
  · convert drift using 2; ring
  · convert capture using 2; ring

/-- The two variance proxies for same-selector paving with the uniform caps
K = log n and μ = (log n)^(-20), and the probability prefactor 8K/ε. -/
@[expose] def pavingBound (n : ℕ) : ℝ :=
  8*L n * (momentBound n (4*(invLog 16 n*(L n)^2+invLog 14 n)*(L n)^2) (invLog 5 n)
    + momentBound n (4*(invLog 20 n)^2*(L n)^2) (invLog 14 n)) / invLog 2 n

theorem paving_parameters : ∀ᶠ n : ℕ in atTop,
    invLog 16 n*(L n)^2 + invLog 5 n ≤ (invLog 2 n/8)^2 := by
  filter_upwards [log_grows.eventually_ge_atTop 128] with n hn
  have hp : 0 < L n := by linarith
  have small : invLog 14 n ≤ invLog 5 n := invLog_anti (by decide) (by linarith)
  have c : invLog 16 n*(L n)^2 = invLog 14 n := by dsimp [invLog]; field_simp
  rw [c]
  apply le_trans (add_le_add small (le_refl (invLog 5 n)))
  calc
    _ = 2 / L n^5 := by dsimp [invLog]; ring
    _ ≤ 1 / ((L n)^2*8)^2 := by
      apply (div_le_div_iff₀ (pow_pos hp _) (by positivity)).mpr
      nlinarith [mul_nonneg (by linarith : 0 ≤ L n-128) (pow_nonneg hp.le 4)]
    _ = _ := by dsimp [invLog]; ring

/-- Independent column concentration and conditional Gram concentration both give
arbitrary polynomial decay at the ε=(log n)^(-2) paving threshold. -/
theorem paving_rate (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, pavingBound n ≤ (n:ℝ)^(-A) := by
  have hU (e : ℕ) (C : ℝ) (hC : 0 ≤ C) :=
    moment_rate (fun n => C*invLog (2*e+2) n) e (C := C) (A := A+1)
      hC (by linarith) (by filter_upwards [log_grows.eventually_ge_atTop 1] with n hn
                           dsimp [invLog]; positivity) (Eventually.of_forall (fun _ => le_rfl))
  filter_upwards [hU 5 8 (by norm_num), hU 14 4 (by norm_num),log_grows.eventually_ge_atTop 1,
    log_power_le_nat 3 (C := 16) (by norm_num), eventually_ge_atTop (1:ℕ)]
    with n hcol hrow hn pref hn'
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < L n := by linarith
  have col : 4*(invLog 16 n*(L n)^2+invLog 14 n)*(L n)^2 = 8*invLog 12 n := by
    dsimp [invLog]; field_simp; ring
  have row : 4*(invLog 20 n)^2*(L n)^2 = 4*invLog 38 n := by
    dsimp [invLog]; field_simp
  have r : 4*invLog 38 n ≤ 4*invLog 30 n :=
    mul_le_mul_of_nonneg_left (invLog_anti (by decide) hn) (by norm_num)
  have mono : momentBound n (4*invLog 38 n) (invLog 14 n) ≤
      momentBound n (4*invLog 30 n) (invLog 14 n) := by
    dsimp [momentBound]
    apply div_le_div_of_nonneg_right _ (by dsimp [invLog]; positivity)
    apply mul_le_mul_of_nonneg_left _ npos.le
    apply pow_le_pow_left₀ (by dsimp [invLog]; positivity)
    exact mul_le_mul_of_nonneg_left r (by positivity)
  change momentBound n (8*invLog 12 n) (invLog 5 n) ≤ _ at hcol
  change momentBound n (4*invLog 30 n) (invLog 14 n) ≤ _ at hrow
  rw [pavingBound, col, row]
  calc
    _ ≤ 8*L n * ((n:ℝ)^(-(A+1)) + (n:ℝ)^(-(A+1))) / invLog 2 n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hcol (mono.trans hrow))
        (by positivity)) (by dsimp [invLog]; positivity)
    _ = (16*L n^3)*(n:ℝ)^(-(A+1)) := by dsimp [invLog]; field_simp; ring
    _ ≤ (n:ℝ)*(n:ℝ)^(-(A+1)) := mul_le_mul_of_nonneg_right pref (Real.rpow_nonneg npos.le _)
    _ = _ := by simpa only [Real.rpow_one] using absorb npos A 1

/-- Union over every stage of the actual polylogarithmic-length schedule. -/
theorem grid_union_rate (A : ℝ) (hA : 0 ≤ A) (f : (n : ℕ) → Fin (batchCount A n) → ℝ)
    (single : ∀ᶠ n : ℕ in atTop, ∀ j, f n j ≤ (n : ℝ) ^ (-(A + 1))) :
    ∀ᶠ n : ℕ in atTop, ∑ j, f n j ≤ (n:ℝ)^(-A) := by
  filter_upwards [batchCount_le A hA, single,eventually_ge_atTop (1:ℕ)] with n size h hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  calc
    _ ≤ ∑ _j : Fin (batchCount A n), (n:ℝ)^(-(A+1)) := Finset.sum_le_sum (fun j _ => h j)
    _ = (batchCount A n:ℝ)*(n:ℝ)^(-(A+1)) := by simp
    _ ≤ (n:ℝ)*(n:ℝ)^(-(A+1)) := mul_le_mul_of_nonneg_right size (Real.rpow_nonneg hp.le _)
    _ = _ := by simpa only [Real.rpow_one] using absorb hp A 1

/-- The failure probability for the actual principal Bernoulli restriction at
the logarithmic parameters, uniformly over the admissible finite matrices. -/
theorem principal_paving_rate (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Matrix (Fin n) (Fin n) ℂ)
      (hθ : 0 ≤ invLog 16 n) (hθ' : invLog 16 n ≤ 1),
      (∀ i, A i i = 0) → (∀ i j, ‖A i j‖ ≤ invLog 20 n) →
      (‖A‖ ≤ L n) →
      FourierPavingReduction.mean (FourierMatrixConcentrationSites.selectorLaw (Fin n) hθ hθ')
        (fun x => FourierPavingReduction.tail (invLog 2 n)
          ‖FourierPavingReduction.restrict A x x‖) ≤ (n:ℝ)^(-B) := by
  filter_upwards [paving_rate B hB, parameters, paving_parameters,
    log_grows.eventually_ge_atTop 1] with n rate num threshold hn
  intro A hθ hθ' hdiag entries hA
  have lp : 0 < L n := by linarith
  have h := FourierPavingReductionBernoulli.principal_paving A hdiag entries hA hθ hθ' num.2.2.1
    (by dsimp [invLog]; positivity : 0 < invLog 14 n) (by dsimp [invLog]; positivity)
    threshold (momentOrder n) num.2.2.2.1
  apply h.trans (le_trans _ rate)
  simp only [pavingBound,momentBound,Fintype.card_fin,mul_div_assoc]
  gcongr
  dsimp [invLog]; positivity

/-- A polynomial bound on each off-site matrix entry implies the logarithmic
entry cap used in the preceding finite paving estimate. -/
theorem polynomial_to_entry_cap {δ : ℝ} (hδ : 0 < δ) (e : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-δ) ≤ invLog e n := by
  have little := (isLittleO_log_rpow_rpow_atTop (e:ℝ) hδ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [little.bound zero_lt_one, log_grows.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with n h hn hn'
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have lp : 0 < L n := by linarith
  have small : (L n)^e ≤ (n:ℝ)^δ := by
    simpa only [L, Function.comp_apply,Real.rpow_natCast,Real.norm_eq_abs,one_mul,
      abs_of_nonneg (pow_nonneg (show 0≤Real.log n from lp.le) e),
      abs_of_nonneg (Real.rpow_nonneg npos.le _)] using h
  rw [Real.rpow_neg npos.le,←one_div]
  exact one_div_le_one_div_of_le (pow_pos lp e) small

/-- The polynomial operator norm cap of order sqrt(log log n) is eventually
bounded by the log n cap used in same-selector paving. -/
theorem polynomial_op_cap (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*Real.sqrt (Real.log (L n)) ≤ L n := by
  filter_upwards [log_grows.eventually_ge_atTop (max 1 (C^2))] with n h
  have one : 1 ≤ L n := (le_max_left _ _).trans h
  have hc : C^2 ≤ L n := (le_max_right _ _).trans h
  have hl : 0 ≤ Real.log (L n) := Real.log_nonneg one
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0<L n)
  have square := Real.sq_sqrt hl
  have pos : 0 ≤ L n := by linarith
  have sq : (C*Real.sqrt (Real.log (L n)))^2 ≤ (L n)^2 := by
    rw [mul_pow,square,pow_two (L n)]
    exact mul_le_mul hc (by linarith) hl pos
  nlinarith

/-- A single Bernoulli draw restricts all four blocks of the two-factor
scalar pencil. The operator threshold is four times the scalar tolerance. -/
theorem two_block_paving (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
      (hθ : 0 ≤ invLog 16 n) (hθ' : invLog 16 n ≤ 1),
      (∀ a b i, A (a,i) (b,i) = 0) →
      (∀ a b i j, ‖A (a,i) (b,j)‖ ≤ invLog 20 n) → (‖A‖ ≤ L n) →
      FourierPavingReduction.mean (FourierMatrixConcentrationSites.selectorLaw (Fin n) hθ hθ')
        (fun x => FourierPavingReduction.tail (4*invLog 2 n)
          ‖FourierPavingReductionBlocks.siteRestrict A x‖) ≤ (n:ℝ)^(-B) := by
  filter_upwards [principal_paving_rate (B+1) (by linarith), eventually_ge_atTop (4:ℕ)]
    with n rate hn
  intro A hθ hθ' zeroSite entries hA
  have cap (a b : Fin 2) := rate (FourierPavingReductionBlocks.block A a b) hθ hθ'
    (zeroSite a b) (entries a b) ((FourierPavingReductionBlocks.norm_block_le A a b).trans hA)
  have bound := FourierPavingReductionBlocks.shared_selector_tail
    (FourierMatrixConcentrationSites.selectorLaw (Fin n) hθ hθ') A
    (fun _ _ => (n:ℝ)^(-(B+1))) cap
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  have uniform : 4*(n:ℝ)^(-(B+1)) ≤ (n:ℝ)^(-B) := by
    apply (mul_le_mul_of_nonneg_right hn4 (Real.rpow_nonneg hpos.le _)).trans
    simpa only [Real.rpow_one] using (absorb hpos B 1).le
  apply le_trans _ uniform
  simpa only [Fintype.card_fin, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, show (2:ℝ)^2=4 by norm_num, ←mul_assoc, show (2:ℝ)*2=4 by norm_num] using bound

/-- The complete numerical budget for the two window estimates, the four
coefficient paving events per stage, and the final missing-site event on the shared clock. -/
theorem schedule_rate (A C : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop,
      (batchCount A n : ℝ) *
        (momentBound n ((2*C)^2*(2*invLog 80 n)*2) (invLog 18 n) +
         momentBound n (4*(2*invLog 80 n)*2) (invLog 16 n) + 4*pavingBound n) +
      (n:ℝ)*(1-invLog 16 n)^(batchCount A n) ≤ (n:ℝ)^(-A) := by
  filter_upwards [window_rates (A+2) C (by linarith), paving_rate (A+2) (by linarith),
    batchCount_le A hA, missing_rate A, eventually_ge_atTop (7:ℕ)] with n win pav count miss hn
  have hn4 : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have one := Real.rpow_nonneg hp.le (-(A+2))
  have sum := add_le_add (add_le_add win.1 win.2)
      (mul_le_mul_of_nonneg_left pav (by norm_num : 0≤(4:ℝ)))
  have eq1 : (n:ℝ)*(n:ℝ)^(-(A+2)) = (n:ℝ)^(-(A+1)) := by
    simpa only [Real.rpow_one,show A+1+1=A+2 by ring] using absorb hp (A+1) 1
  have eq2 : (n:ℝ)*(n:ℝ)^(-(A+1)) = (n:ℝ)^(-A) := by
    simpa only [Real.rpow_one] using absorb hp A 1
  have upper := mul_le_mul count sum (by
    dsimp [momentBound,pavingBound,invLog,L]
    positivity) (by positivity : 0≤(n:ℝ))
  have ratio := mul_le_mul_of_nonneg_right hn4 (Real.rpow_nonneg hp.le (-(A+1)))
  nlinarith

end FourierRevelationRates

end

end Papers.fourier_ten_percent
