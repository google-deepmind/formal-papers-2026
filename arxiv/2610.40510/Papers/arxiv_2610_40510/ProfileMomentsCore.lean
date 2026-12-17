module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Section 5.1 (Proposition 5.3(1)) and Appendix D.3 (Uniform Stirling
bounds and complex modulus rate function `Ψ_z`).
-/

public import Papers.arxiv_2610_40510.MomentBoundsRateCore
public import Papers.arxiv_2610_40510.PairingCombinatorics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# First-Moment Profile Bounds Core (Uniform Stirling Bounds and Proposition 5.3(1))

Core uniform Stirling bounds, profile-weight identities, complex modulus rate `Ψ_z(ρ, Q)`, and
Proposition 5.3(1) (`prop:profile-moments`) for Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2).

## Main declarations

* `profileVertexDensity`, `profileEdgeDensity`, `profileEntropicRate`,
  `stirling_expected_profile_assignments_le`: uniform Stirling upper bound on the expected number
  of spin assignments realizing a feasible profile `(vCount, E)` under `cmMeasure d n`.
* `profileComplexWeight`, `normConfigWeightPairing_eq_profileComplexWeight`,
  `expectedProfileContrib`, `expectedProfileAbsContrib`, `complexProfileModRate`,
  `complexProfileModRateEReal`, `expectedProfileAbsContrib_le_exp`, `prop_profile_moments_part1`:
  complex profile weight identity, modulus rate function `Ψ_z(ρ, Q)`, uniform complex Stirling
  upper bound, and Proposition 5.3(1).
-/

public section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset Matrix Nat

namespace Papers.arxiv_2610_40510

/-! ### 1. Uniform Stirling Bounds and Profile-Weight Identities -/

section StirlingAndWeights

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) h2

private lemma log_two_pi_lt_three : Real.log (2 * Real.pi) < 3 := by
  have h2pi_lt : 2 * Real.pi < Real.exp 3 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      have hpow : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      exact hpow
    linarith [Real.pi_lt_four]
  simpa [Real.log_exp] using Real.log_lt_log (by positivity) h2pi_lt

private lemma factorial_log_ge (k : ℕ) :
    (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) ≤ Real.log (k ! : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    have hrob := Real.one_div_twelve_mul_add_one_lt_robbinsRem hn
    rw [Real.robbinsRem_def] at hrob
    have hpos1 : (0 : ℝ) < 1 / (12 * (n : ℝ) + 1) := by positivity
    have h2pin : (1 : ℝ) ≤ 2 * Real.pi * (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_gt_three]
    have hlog_nn : 0 ≤ Real.log (2 * Real.pi * (n : ℝ)) / 2 :=
      div_nonneg (Real.log_nonneg h2pin) (by norm_num)
    linarith

private lemma factorial_log_le (k : ℕ) :
    Real.log (k ! : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + Real.log ((k : ℝ) + 1) + 2 := by
  cases k with
  | zero => simp
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrob := Real.robbinsRem_lt_one_div_twelve_mul hn
    rw [Real.robbinsRem_def] at hrob
    have h12 : 1 / (12 * (n : ℝ)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsplit : Real.log (2 * Real.pi * (n : ℝ)) = Real.log (2 * Real.pi) + Real.log (n : ℝ) :=
      Real.log_mul (by positivity) (by positivity)
    have hlog_le : Real.log (n : ℝ) / 2 ≤ Real.log ((n : ℝ) + 1) := by
      have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
      have h2 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith
    linarith [log_two_pi_lt_three]

private lemma doubleFactorial_two_mul (k : ℕ) : (2 * k)‼ = 2 ^ k * k ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.doubleFactorial_add_two, ih, pow_succ,
      Nat.factorial_succ]
    ring

private lemma factorial_two_mul_eq (k : ℕ) : (2 * k)! = (2 * k)‼ * (2 * k - 1)‼ := by
  cases k with
  | zero => simp
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_eq_mul_doubleFactorial]
    simp

private lemma doubleFactorial_even_log_ge {e : ℕ} (he : Even e) :
    ((e : ℝ) / 2) * Real.log (e : ℝ) - (e : ℝ) / 2 ≤ Real.log ((e‼ : ℕ) : ℝ) := by
  rcases he with ⟨k, rfl⟩
  have h2k : k + k = 2 * k := by omega
  rw [h2k, doubleFactorial_two_mul k]
  cases k with
  | zero => simp
  | succ m =>
    set n := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hcast : (((2 ^ n * n ! : ℕ) : ℝ)) = (2 : ℝ) ^ n * (n ! : ℝ) := by push_cast; rfl
    rw [hcast, Real.log_mul (by positivity) hfac_pos.ne', Real.log_pow,
      show (((2 * n : ℕ) : ℝ) / 2) = (n : ℝ) by push_cast; ring,
      show ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) by push_cast; ring,
      Real.log_mul (by norm_num) hn_pos.ne']
    linarith [factorial_log_ge n]

private lemma doubleFactorial_odd_pred_log_ge {N : ℕ} (hN_even : Even N) (hN_pos : 0 < N) :
    ((N : ℝ) / 2) * Real.log (N : ℝ) - (N : ℝ) / 2 ≤ Real.log (((N - 1)‼ : ℕ) : ℝ) := by
  rcases hN_even with ⟨k, hk⟩
  have hN : N = 2 * k := by omega
  subst hN
  have hk_ge : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge
  have h2k_ge : 1 ≤ 2 * k := by omega
  have hfac_eq : ((2 * k)! : ℝ) = ((2 : ℝ) ^ k * (k ! : ℝ)) * (((2 * k - 1)‼ : ℕ) : ℝ) := by
    have hnat := factorial_two_mul_eq k
    rw [doubleFactorial_two_mul k] at hnat
    exact_mod_cast hnat
  have hdf_pos : (0 : ℝ) < (((2 * k - 1)‼ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have hlog_eq : Real.log (((2 * k - 1)‼ : ℕ) : ℝ) =
      Real.log ((2 * k)! : ℝ) - (k : ℝ) * Real.log 2 - Real.log (k ! : ℝ) := by
    have hmul := congrArg Real.log hfac_eq
    rw [Real.log_mul (by positivity) hdf_pos.ne',
      Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne',
      Real.log_pow] at hmul
    linarith
  have hlow := Real.one_div_twelve_mul_add_one_lt_robbinsRem h2k_ge
  have hhi := Real.robbinsRem_lt_one_div_twelve_mul hk_ge
  rw [Real.robbinsRem_def] at hlow hhi
  have hlow_pos : (0 : ℝ) < 1 / (12 * ((2 * k : ℕ) : ℝ) + 1) := by positivity
  have hhi_12 : 1 / (12 * (k : ℝ)) ≤ 1 / 12 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlog_4pi : Real.log (2 * Real.pi * ((2 * k : ℕ) : ℝ)) =
      Real.log 2 + Real.log (2 * Real.pi * (k : ℝ)) := by
    rw [show 2 * Real.pi * ((2 * k : ℕ) : ℝ) = 2 * (2 * Real.pi * (k : ℝ)) by push_cast; ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hlog_2k : Real.log ((2 * k : ℕ) : ℝ) = Real.log 2 + Real.log (k : ℝ) := by
    rw [show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; ring,
      Real.log_mul (by norm_num) hk_pos.ne']
  have hN_half : (((2 * k : ℕ) : ℝ) / 2) = (k : ℝ) := by push_cast; ring
  have h2k_cast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hlog_eq, hN_half, hlog_2k]
  rw [hlog_4pi, hlog_2k, h2k_cast] at hlow
  rw [h2k_cast] at hlow_pos
  linarith [half_le_log_two]

/-- Empirical vertex density `ρ_a = vCount a / n` associated to an integer profile. -/
@[expose] noncomputable def profileVertexDensity (n m : ℕ) (vCount : Fin m → ℕ) (a : Fin m) : ℝ :=
  (vCount a : ℝ) / (n : ℝ)

/-- Empirical edge density `Q_{ab} = E_{ab} / (d n)` associated to an integer profile. -/
@[expose] noncomputable def profileEdgeDensity (n d m : ℕ) (E : Fin m → Fin m → ℕ)
    (a b : Fin m) : ℝ :=
  (E a b : ℝ) / ((d : ℝ) * (n : ℝ))

/-- Every feasible integer profile `(vCount, E)` induces a valid edge marginal `(ρ, Q)`. -/
theorem isEdgeMarginal_of_isFeasibleProfile {n d m : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {vCount : Fin m → ℕ} {E : Fin m → Fin m → ℕ} (hfeas : IsFeasibleProfile n d m vCount E) :
    IsEdgeMarginal (profileVertexDensity n m vCount) (profileEdgeDensity n d m E) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun a ↦ by unfold profileVertexDensity; positivity, ?_,
    fun a b ↦ by unfold profileEdgeDensity; positivity,
    fun a b ↦ by simp only [profileEdgeDensity, hfeas.2.1 a b], fun a ↦ ?_⟩
  · simp only [profileVertexDensity, ← Finset.sum_div, ← Nat.cast_sum, hfeas.1, div_self hn0]
  · simp only [profileEdgeDensity, profileVertexDensity, ← Finset.sum_div, ← Nat.cast_sum,
      hfeas.2.2.1 a, Nat.cast_mul]
    field_simp [hd0, hn0]

/-- Pure entropic part of the Bethe profile rate:
`(d - 1) ∑_a ρ_a log ρ_a - (d / 2) ∑_{a,b} Q_{ab} log Q_{ab}`. -/
@[expose] noncomputable def profileEntropicRate {Ω : Type*} [Fintype Ω] (d : ℕ)
    (ρ : Ω → ℝ) (Q : Ω → Ω → ℝ) : ℝ :=
  ((d : ℝ) - 1) * (∑ a : Ω, ρ a * Real.log (ρ a)) -
    ((d : ℝ) / 2) * (∑ a : Ω, ∑ b : Ω, Q a b * Real.log (Q a b))

private lemma sum_symm_split_real {m : ℕ} (f : Fin m → Fin m → ℝ) (hf : ∀ a b, f a b = f b a) :
    (∑ a : Fin m, ∑ b : Fin m, f a b) =
      2 * (∑ p ∈ strictUpperPairs m, f p.1 p.2) + ∑ a : Fin m, f a a := by
  rw [← Fintype.sum_prod_type',
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin m × Fin m ↦ p.1 ≠ p.2),
    ← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin m × Fin m ↦ p.1 < p.2),
    show ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).filter fun p ↦ p.1 < p.2) =
        strictUpperPairs m by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, strictUpperPairs]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne_of_lt h, h⟩⟩,
    show ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).filter fun p ↦ ¬ p.1 < p.2) =
        (strictUpperPairs m).image Prod.swap by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        strictUpperPairs, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun ⟨hne, hnl⟩ ↦ ⟨b, a, by omega, rfl, rfl⟩,
        by rintro ⟨x, y, hxy, rfl, rfl⟩; omega⟩,
    Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h),
    show (∑ p ∈ strictUpperPairs m, f (Prod.swap p).1 (Prod.swap p).2) =
        ∑ p ∈ strictUpperPairs m, f p.1 p.2 from
      Finset.sum_congr rfl fun p _ ↦ hf p.2 p.1,
    show (Finset.univ.filter fun p : Fin m × Fin m ↦ ¬ p.1 ≠ p.2) =
        Finset.univ.image (fun a : Fin m ↦ (a, a)) by ext ⟨a, b⟩; simp [eq_comm],
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
  ring

private lemma nat_mul_log_scale {k : ℕ} {S : ℝ} (hS : 0 < S) :
    (k : ℝ) * Real.log (k : ℝ) =
      (k : ℝ) * Real.log S + S * (((k : ℝ) / S) * Real.log ((k : ℝ) / S)) := by
  cases k with
  | zero => simp
  | succ r =>
    have hk : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
    rw [Real.log_div hk.ne' hS.ne']
    field_simp [hS.ne']
    ring

private noncomputable def factErr (n : ℕ) : ℝ :=
  Real.log (n ! : ℝ) - ((n : ℝ) * Real.log n - n)

private noncomputable def diagErr (n : ℕ) : ℝ :=
  Real.log (n‼ : ℝ) - ((n : ℝ) / 2 * Real.log n - n / 2)

private noncomputable def matchingErr (n : ℕ) : ℝ :=
  Real.log ((n - 1)‼ : ℝ) - ((n : ℝ) / 2 * Real.log n - n / 2)

private lemma double_err_sum {n : ℕ} (hn : Even n) : matchingErr n + diagErr n = factErr n := by
  have heq : (n ! : ℝ) = (n‼ : ℝ) * ((n - 1)‼ : ℝ) := by
    obtain ⟨k, hk⟩ := hn
    rw [show n = 2 * k by omega]
    exact_mod_cast factorial_two_mul_eq k
  unfold matchingErr diagErr factErr
  rw [heq, Real.log_mul (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)).ne'
    (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)).ne']
  ring

private lemma profile_expansion {n d m : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hS : Even (d * n)) {vCount : Fin m → ℕ} {E : Fin m → Fin m → ℕ}
    (hfeas : IsFeasibleProfile n d m vCount E) :
    let ρ := profileVertexDensity n m vCount
    let Q := profileEdgeDensity n d m E
    let X := ∫ g, (#(Finset.univ.filter fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)) : ℝ)
      ∂cmMeasure d n
    0 < X ∧ Real.log X = (n : ℝ) * profileEntropicRate d ρ Q +
      (factErr n + ∑ a, factErr (d * vCount a)) -
        (matchingErr (d * n) + ∑ a, factErr (vCount a) +
          ((∑ p ∈ strictUpperPairs m, factErr (E p.1 p.2)) + ∑ a, diagErr (E a a))) := by
  intro ρ Q
  dsimp only
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdn_pos : (0 : ℝ) < (d : ℝ) * (n : ℝ) := mul_pos hd_pos hn_pos
  rw [cmMeasure, expected_profile_assignments_eq hS vCount E hfeas]
  have hnum_pos : (0 : ℝ) < (n ! : ℝ) * ∏ a : Fin m, ((d * vCount a)! : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hden_pos : (0 : ℝ) < (((d * n - 1)‼ : ℝ) * ∏ a : Fin m, ((vCount a)! : ℝ)) *
      ((∏ p ∈ strictUpperPairs m, ((E p.1 p.2)! : ℝ)) * ∏ a : Fin m, ((E a a)‼ : ℝ)) :=
    mul_pos
      (mul_pos (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
        (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)))
      (mul_pos (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)))
  refine ⟨div_pos hnum_pos hden_pos, ?_⟩
  rw [Real.log_div hnum_pos.ne' hden_pos.ne',
    Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
      (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
    Real.log_prod fun _ _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
    Real.log_mul
      (mul_pos (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
        (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
      (mul_pos (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))).ne',
    Real.log_mul (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)).ne'
      (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
    Real.log_mul (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)).ne',
    Real.log_prod fun _ _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
    Real.log_prod fun _ _ ↦ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
    Real.log_prod fun _ _ ↦ (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)).ne']
  have hE_symm : ∀ a b : Fin m, (E a b : ℝ) * Real.log (E a b : ℝ) - (E a b : ℝ) =
      (E b a : ℝ) * Real.log (E b a : ℝ) - (E b a : ℝ) := fun a b ↦ by rw [hfeas.2.1 a b]
  have hE_comb : (1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m,
        ((E a b : ℝ) * Real.log (E a b : ℝ) - (E a b : ℝ)) =
      (∑ p ∈ strictUpperPairs m, ((E p.1 p.2 : ℝ) * Real.log (E p.1 p.2 : ℝ) - (E p.1 p.2 : ℝ))) +
        ∑ a : Fin m, (((E a a : ℝ) / 2) * Real.log (E a a : ℝ) - (E a a : ℝ) / 2) := by
    rw [sum_symm_split_real _ hE_symm]
    have hdiag : (1 / 2 : ℝ) * ∑ a : Fin m, ((E a a : ℝ) * Real.log (E a a : ℝ) - (E a a : ℝ)) =
        ∑ a : Fin m, (((E a a : ℝ) / 2) * Real.log (E a a : ℝ) - (E a a : ℝ) / 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  -- Sum identities for vertex and edge counts.
  have hsum_v : ∑ a : Fin m, (vCount a : ℝ) = (n : ℝ) := by exact_mod_cast hfeas.1
  have hsum_dv : ∑ a : Fin m, ((d * vCount a : ℕ) : ℝ) = (d : ℝ) * (n : ℝ) := by
    simp_rw [Nat.cast_mul, ← Finset.mul_sum, hsum_v]
  have hsum_E : ∑ a : Fin m, ∑ b : Fin m, (E a b : ℝ) = (d : ℝ) * (n : ℝ) := by
    have hrow : ∀ a : Fin m, ∑ b : Fin m, (E a b : ℝ) = (d : ℝ) * (vCount a : ℝ) := fun a ↦ by
      exact_mod_cast hfeas.2.2.1 a
    simp_rw [hrow, ← Finset.mul_sum, hsum_v]
  -- Rescale `x log x` sums into `ρ` and `Q`.
  have hscale_dv : ∑ a : Fin m, ((d * vCount a : ℕ) : ℝ) * Real.log ((d * vCount a : ℕ) : ℝ) =
      ((d : ℝ) * (n : ℝ)) * Real.log ((d : ℝ) * (n : ℝ)) +
        ((d : ℝ) * (n : ℝ)) * ∑ a : Fin m, ρ a * Real.log (ρ a) := by
    have hpt : ∀ a : Fin m, ((d * vCount a : ℕ) : ℝ) * Real.log ((d * vCount a : ℕ) : ℝ) =
        ((d * vCount a : ℕ) : ℝ) * Real.log ((d : ℝ) * (n : ℝ)) +
          ((d : ℝ) * (n : ℝ)) * (ρ a * Real.log (ρ a)) := fun a ↦ by
      have hratio : ((d * vCount a : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ)) = ρ a := by
        simp only [ρ, profileVertexDensity, Nat.cast_mul]; field_simp [hd_pos.ne', hn_pos.ne']
      simpa only [hratio] using nat_mul_log_scale (k := d * vCount a) hdn_pos
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_dv]
  have hscale_v : ∑ a : Fin m, (vCount a : ℝ) * Real.log (vCount a : ℝ) =
      (n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * ∑ a : Fin m, ρ a * Real.log (ρ a) := by
    have hpt : ∀ a : Fin m, (vCount a : ℝ) * Real.log (vCount a : ℝ) =
        (vCount a : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (ρ a * Real.log (ρ a)) := fun a ↦
      nat_mul_log_scale (k := vCount a) hn_pos
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_v]
  have hscale_E : ∑ a : Fin m, ∑ b : Fin m, (E a b : ℝ) * Real.log (E a b : ℝ) =
      ((d : ℝ) * (n : ℝ)) * Real.log ((d : ℝ) * (n : ℝ)) +
        ((d : ℝ) * (n : ℝ)) * ∑ a : Fin m, ∑ b : Fin m, Q a b * Real.log (Q a b) := by
    have hpt : ∀ a b : Fin m, (E a b : ℝ) * Real.log (E a b : ℝ) =
        (E a b : ℝ) * Real.log ((d : ℝ) * (n : ℝ)) +
          ((d : ℝ) * (n : ℝ)) * (Q a b * Real.log (Q a b)) := fun a b ↦
      nat_mul_log_scale (k := E a b) hdn_pos
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_E]
  unfold profileEntropicRate factErr matchingErr diagErr
  simp only [Finset.sum_sub_distrib] at hE_comb ⊢
  rw [hsum_E, hscale_E] at hE_comb
  rw [hsum_v, hsum_dv, hscale_dv, hscale_v, Nat.cast_mul]
  linarith only [hE_comb]

/-- Every feasible profile has a strictly positive expected number of assignments. -/
theorem expected_profile_assignments_pos {n d m : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hS : Even (d * n)) {vCount : Fin m → ℕ} {E : Fin m → Fin m → ℕ}
    (hfeas : IsFeasibleProfile n d m vCount E) :
    0 < ∫ g, (#(Finset.univ.filter fun σ : Fin n → Fin m ↦
        spinProfile σ g = (vCount, E)) : ℝ) ∂cmMeasure d n :=
  (profile_expansion hd hn hS hfeas).1

/-- **Uniform Stirling upper bound** on the expected number of spin assignments realizing a
feasible integer profile `(vCount, E)` under `cmMeasure d n` (Lemma C.2 + Robbins). -/
theorem stirling_expected_profile_assignments_le {n d m : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hS : Even (d * n)) {vCount : Fin m → ℕ} {E : Fin m → Fin m → ℕ}
    (hfeas : IsFeasibleProfile n d m vCount E) :
    let ρ := profileVertexDensity n m vCount
    let Q := profileEdgeDensity n d m E
    let C : ℝ := ((m : ℝ) + 1) + 2 * (m : ℝ) * Real.log (d : ℝ) + 4 * ((m : ℝ) + 1)
    ∫ g, (#(Finset.univ.filter fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)) : ℝ)
        ∂cmMeasure d n ≤
      Real.exp ((n : ℝ) * profileEntropicRate d ρ Q + C * Real.log ((n : ℝ) + 1)) := by
  intro ρ Q C
  obtain ⟨hp, he⟩ := profile_expansion hd hn hS hfeas
  rw [← Real.log_le_iff_le_exp hp, he]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : factErr n ≤ Real.log ((n : ℝ) + 1) + 2 := by
    unfold factErr
    linarith [factorial_log_le n]
  have h2 : ∑ a : Fin m, factErr (d * vCount a) ≤
      ∑ _ : Fin m, (Real.log (d : ℝ) + Real.log ((n : ℝ) + 1) + 2) := by
    unfold factErr
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hva_le : vCount a ≤ n := hfeas.1 ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    have hle1 : ((d * vCount a : ℕ) : ℝ) + 1 ≤ (d : ℝ) * ((n : ℝ) + 1) := by
      have h1' : (vCount a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hva_le
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      push_cast; nlinarith
    have hlog_le : Real.log (((d * vCount a : ℕ) : ℝ) + 1) ≤
        Real.log (d : ℝ) + Real.log ((n : ℝ) + 1) := by
      rw [← Real.log_mul hd_pos.ne' (by positivity)]
      exact Real.log_le_log (by positivity) hle1
    linarith [factorial_log_le (d * vCount a)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : 0 ≤ matchingErr (d * n) := sub_nonneg.mpr
    (doubleFactorial_odd_pred_log_ge hS (Nat.mul_pos (by omega) (by omega)))
  have h4 : 0 ≤ ∑ a : Fin m, factErr (vCount a) :=
    Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (factorial_log_ge _)
  have h5 : 0 ≤ ∑ p ∈ strictUpperPairs m, factErr (E p.1 p.2) :=
    Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (factorial_log_ge _)
  have h6 : 0 ≤ ∑ a : Fin m, diagErr (E a a) :=
    Finset.sum_nonneg fun a _ ↦ sub_nonneg.mpr (doubleFactorial_even_log_ge (hfeas.2.2.2 a))
  -- Simplify error bound using `1 / 2 ≤ log 2 ≤ log (n + 1)`.
  have hlog_n1 : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact half_le_log_two.trans (Real.log_le_log (by norm_num) h2le)
  have hlog_d_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have herr : ((m : ℝ) + 1) * Real.log ((n : ℝ) + 1) + (m : ℝ) * Real.log (d : ℝ) +
      2 * ((m : ℝ) + 1) ≤ C * Real.log ((n : ℝ) + 1) := by
    have hmd_nn : 0 ≤ (m : ℝ) * Real.log (d : ℝ) := mul_nonneg (Nat.cast_nonneg m) hlog_d_nn
    dsimp only [C]
    nlinarith [Nat.cast_nonneg (α := ℝ) m, hmd_nn]
  linarith

/-- The lower Stirling bound, uniform also at profiles with zero diagonal entries.
Together with the upper bound, this determines the exponential rate of a profile. -/
theorem stirling_expected_profile_assignments_ge {n d m : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hS : Even (d * n)) {vCount : Fin m → ℕ} {E : Fin m → Fin m → ℕ}
    (hfeas : IsFeasibleProfile n d m vCount E) :
    let ρ := profileVertexDensity n m vCount
    let Q := profileEdgeDensity n d m E
    (n : ℝ) * profileEntropicRate d ρ Q -
        (1 + 2 * m + ((m : ℝ) ^ 2)) * (Real.log (((d * n : ℕ) : ℝ) + 1) + 2) ≤
      Real.log (∫ g, (#(Finset.univ.filter fun σ : Fin n → Fin m ↦
        spinProfile σ g = (vCount, E)) : ℝ) ∂cmMeasure d n) := by
  intro ρ Q
  obtain ⟨_, he⟩ := profile_expansion hd hn hS hfeas
  rw [he]
  let B := Real.log (((d * n : ℕ) : ℝ) + 1) + 2
  have hf {k : ℕ} (hk : k ≤ d * n) : factErr k ≤ B := by
    have h := Real.log_le_log (by positivity : 0 < (k : ℝ) + 1)
      (add_le_add_left (Nat.cast_le.mpr hk) 1)
    unfold factErr
    dsimp only [B]
    linarith [factorial_log_le k]
  have hv (a) : vCount a ≤ n := hfeas.1 ▸
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  have hE (a b) : E a b ≤ d * n := calc
    _ ≤ ∑ c, E a c := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    _ = d * vCount a := hfeas.2.2.1 a
    _ ≤ _ := Nat.mul_le_mul_left d (hv a)
  have h1 : 0 ≤ factErr n := sub_nonneg.mpr (factorial_log_ge _)
  have h2 : 0 ≤ ∑ a : Fin m, factErr (d * vCount a) :=
    Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (factorial_log_ge _)
  have h3 : matchingErr (d * n) ≤ B := by
    have := double_err_sum hS
    have hnn : 0 ≤ diagErr (d * n) := sub_nonneg.mpr (doubleFactorial_even_log_ge hS)
    linarith [hf (le_refl (d * n))]
  have h4 : ∑ a : Fin m, factErr (vCount a) ≤ (m : ℝ) * B := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun a _ => hf ((hv a).trans (Nat.le_mul_of_pos_left _ hd)))
  have h5 : ∑ p ∈ strictUpperPairs m, factErr (E p.1 p.2) ≤ (m : ℝ) ^ 2 * B := by
    have hle := Finset.sum_le_sum (s := strictUpperPairs m) (fun p _ => hf (hE p.1 p.2))
    have hnn : 0 ≤ B := (sub_nonneg.mpr (factorial_log_ge _)).trans (hf (le_refl (d * n)))
    refine hle.trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, sq] using
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (strictUpperPairs m))
        (f := fun _ => B) (fun _ _ _ => hnn)
  have h6 : ∑ a : Fin m, diagErr (E a a) ≤ (m : ℝ) * B := by
    have hdiag (a) : diagErr (E a a) ≤ B := by
      by_cases hz : E a a = 0
      · rw [hz]
        simpa [diagErr, factErr] using hf (Nat.zero_le (d * n))
      have := double_err_sum (hfeas.2.2.2 a)
      have hnn : 0 ≤ matchingErr (E a a) := sub_nonneg.mpr
        (doubleFactorial_odd_pred_log_ge (hfeas.2.2.2 a) (Nat.pos_of_ne_zero hz))
      linarith [hf (hE a a)]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => hdiag a)
  change (n : ℝ) * profileEntropicRate d ρ Q - (1 + 2 * m + ((m : ℝ) ^ 2)) * B ≤ _
  linarith only [h1, h2, h3, h4, h5, h6]

/-- Complex configuration weight of any spin assignment with feasible profile `(vCount, E)`. -/
@[expose] noncomputable def profileComplexWeight {m : ℕ} (bk : BetheKernel (Fin m)) (z : ℂ)
    (vCount : Fin m → ℕ) (E : Fin m → Fin m → ℕ) : ℂ :=
  (∏ a : Fin m, bk.π z a ^ vCount a) *
    ((∏ p ∈ strictUpperPairs m, bk.M z p.1 p.2 ^ E p.1 p.2) *
      ∏ a : Fin m, bk.M z a a ^ (E a a / 2))

/-- On any valid pairing `g`, `normConfigWeightPairing bk g z σ` depends only on `spinProfile σ g`
and equals `profileComplexWeight bk z vCount E`. -/
theorem normConfigWeightPairing_eq_profileComplexWeight {d n m : ℕ} (bk : BetheKernel (Fin m))
    {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) (z : ℂ) (σ : Fin n → Fin m) :
    normConfigWeightPairing bk g z σ =
      profileComplexWeight bk z (vertexSpinCount σ) (halfEdgeEdgeCount (fun h ↦ σ h.1) g) := by
  classical
  unfold normConfigWeightPairing profileComplexWeight
  congr 1
  · rw [← Finset.prod_fiberwise_of_maps_to (g := σ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [vertexSpinCount, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
  · let u : Sym2 (RegHalfEdge d n) → Fin m × Fin m :=
      Sym2.lift ⟨fun x y ↦ if σ x.1 ≤ σ y.1 then (σ x.1, σ y.1) else (σ y.1, σ x.1),
        fun x y ↦ by
          dsimp only
          split_ifs with h1 h2 h3
          · have h : σ x.1 = σ y.1 := le_antisymm h1 h2; simp [h]
          · rfl
          · rfl
          · exact absurd (le_of_lt (lt_of_not_ge h1)) h3⟩
    let U : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≤ p.2
    rw [← Finset.prod_fiberwise_of_maps_to (g := u) (t := U) fun e _ ↦ by
          induction e using Sym2.ind with | _ x y =>
            simp only [U, u, Sym2.lift_mk, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with h
            · exact h
            · exact le_of_lt (lt_of_not_ge h),
      ← Finset.prod_filter_mul_prod_filter_not U (fun p : Fin m × Fin m ↦ p.1 < p.2)]
    congr 1
    · rw [show U.filter (fun p ↦ p.1 < p.2) = strictUpperPairs m by
        ext ⟨a, b⟩; simp only [U, strictUpperPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨le_of_lt h, h⟩⟩]
      refine Finset.prod_congr rfl fun ⟨a, b⟩ hab ↦ ?_
      have hlt : a < b := (Finset.mem_filter.mp hab).2
      have hcard : #((pairingEdges g).filter fun e ↦ u e = (a, b)) =
          halfEdgeEdgeCount (fun h ↦ σ h.1) g a b := by
        unfold halfEdgeEdgeCount
        refine (Finset.card_bij (fun x _ ↦ s(x, g x)) ?_ ?_ ?_).symm
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨hx1, hx2⟩
          refine Finset.mem_filter.mpr ⟨mem_pairingEdges_iff.mpr ⟨x, rfl⟩, ?_⟩
          simp [u, hx1, hx2, le_of_lt hlt]
        · intro x hx y hy hxy
          rcases (Finset.mem_filter.mp hx).2 with ⟨hx1, hx2⟩
          rcases (Finset.mem_filter.mp hy).2 with ⟨hy1, hy2⟩
          rcases Sym2.eq_iff.mp hxy with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exact absurd (hx1.symm.trans ((congrArg (fun z : RegHalfEdge d n ↦ σ z.1) h1).trans
              hy2)) (ne_of_lt hlt)
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heE, heu⟩
          rcases mem_pairingEdges_iff.mp heE with ⟨x, rfl⟩
          simp only [u, Sym2.lift_mk] at heu
          split_ifs at heu with hle
          · rcases Prod.mk.inj heu with ⟨h1, h2⟩
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
          · rcases Prod.mk.inj heu with ⟨h1, h2⟩
            exact ⟨g x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by
              rw [hg.apply_apply]; exact h2⟩, by rw [hg.apply_apply, Sym2.eq_swap]⟩
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have heu := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with | _ x y =>
        simp only [u, Sym2.lift_mk] at heu ⊢
        split_ifs at heu with hle
        · rcases Prod.mk.inj heu with ⟨h1, h2⟩; rw [h1, h2]
        · rcases Prod.mk.inj heu with ⟨h1, h2⟩; rw [h1, h2, bk.M_symm]
    · rw [show U.filter (fun p ↦ ¬ p.1 < p.2) = Finset.univ.image (fun a : Fin m ↦ (a, a)) by
            ext ⟨a, b⟩
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Prod.mk.injEq]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨a, rfl, le_antisymm h1 (not_lt.mp h2)⟩,
              by rintro ⟨z, rfl, rfl⟩; simp⟩,
          Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have h2card : 2 * #((pairingEdges g).filter fun e ↦ u e = (a, a)) =
          halfEdgeEdgeCount (fun h ↦ σ h.1) g a a := by
        unfold halfEdgeEdgeCount
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a ∧ σ (g x).1 = a)
          (t := (pairingEdges g).filter fun e ↦ u e = (a, a))
          (f := fun x : RegHalfEdge d n ↦ s(x, g x)) fun x hx ↦ by
            rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨mem_pairingEdges_iff.mpr ⟨x, rfl⟩, by simp [u, h1, h2]⟩
        have h2 : ∀ e ∈ (pairingEdges g).filter (fun e ↦ u e = (a, a)),
            #((Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a ∧ σ (g x).1 = a).filter
              fun x ↦ s(x, g x) = e) = 2 := fun e he ↦ by
          rcases Finset.mem_filter.mp he with ⟨heE, heu⟩
          rcases mem_pairingEdges_iff.mp heE with ⟨x, rfl⟩
          simp only [u, Sym2.lift_mk] at heu
          have hxa : σ x.1 = a ∧ σ (g x).1 = a := by
            split_ifs at heu
            · exact Prod.mk.inj heu
            · exact (Prod.mk.inj heu).symm
          have hset : ((Finset.univ.filter fun y : RegHalfEdge d n ↦
              σ y.1 = a ∧ σ (g y).1 = a).filter fun y ↦ s(y, g y) = s(x, g x)) = {x, g x} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Sym2.eq_iff]
            exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ .inl h1) (fun ⟨h1, _⟩ ↦ .inr h1),
              fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hxa, .inl ⟨h1, by rw [h1]⟩⟩)
                (fun h1 ↦ ⟨⟨h1 ▸ hxa.2, by rw [h1, hg.apply_apply]; exact hxa.1⟩,
                  .inr ⟨h1, by rw [h1, hg.apply_apply]⟩⟩)⟩
          rw [hset, Finset.card_pair (hg.apply_ne x).symm]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
        exact hfib.symm
      have hcard_div : #((pairingEdges g).filter fun e ↦ u e = (a, a)) =
          halfEdgeEdgeCount (fun h ↦ σ h.1) g a a / 2 := by omega
      rw [← hcard_div, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have heu := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with | _ x y =>
        simp only [u, Sym2.lift_mk] at heu ⊢
        split_ifs at heu with hle <;> rcases Prod.mk.inj heu with ⟨h1, h2⟩ <;> rw [h1, h2]

/-- Expected complex contribution to `cmFirstMoment d n bk z` from spin assignments realizing a
profile `(vCount, E)`. -/
@[expose] noncomputable def expectedProfileContrib (d n m : ℕ) (bk : BetheKernel (Fin m)) (z : ℂ)
    (vCount : Fin m → ℕ) (E : Fin m → Fin m → ℕ) : ℂ :=
  let _ := instMeasurableSpaceRegPairing d n
  ∫ g, (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)),
    normConfigWeightPairing bk g z σ) ∂cmMeasure d n

/-- Expected absolute contribution to `cmFirstMoment d n bk z` from spin assignments realizing a
profile `(vCount, E)`. -/
@[expose] noncomputable def expectedProfileAbsContrib (d n m : ℕ) (bk : BetheKernel (Fin m))
    (z : ℂ) (vCount : Fin m → ℕ) (E : Fin m → Fin m → ℕ) : ℝ :=
  let _ := instMeasurableSpaceRegPairing d n
  ∫ g, (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)),
    ‖normConfigWeightPairing bk g z σ‖) ∂cmMeasure d n

theorem expectedProfileContrib_eq_weight_mul_count (d n m : ℕ) (bk : BetheKernel (Fin m)) (z : ℂ)
    (vCount : Fin m → ℕ) (E : Fin m → Fin m → ℕ) :
    expectedProfileContrib d n m bk z vCount E =
      profileComplexWeight bk z vCount E *
        ((∫ g, (#(Finset.univ.filter fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)) : ℝ)
          ∂cmMeasure d n : ℝ) : ℂ) := by
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  let P_all : Finset (RegPairing d n) := SimpleGraph.pairingFinset (RegHalfEdge d n)
  unfold expectedProfileContrib
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    Finset.integral_uniformOn_finset]
  have hsum : ∑ g ∈ P_all,
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)),
          normConfigWeightPairing bk g z σ =
      profileComplexWeight bk z vCount E *
        ∑ g ∈ P_all,
          (#(Finset.univ.filter fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hgP := SimpleGraph.mem_pairingFinset.mp hg
    have hpt : ∀ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)),
        normConfigWeightPairing bk g z σ = profileComplexWeight bk z vCount E := fun σ hσ ↦ by
      have hsp := (Finset.mem_filter.mp hσ).2
      rw [normConfigWeightPairing_eq_profileComplexWeight bk hgP z σ]
      rcases Prod.mk.inj hsp with ⟨h1, h2⟩
      rw [h1, h2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum]
  simp only [Complex.ofReal_natCast]
  ring

theorem expectedProfileAbsContrib_eq_norm_weight_mul_count (d n m : ℕ) (bk : BetheKernel (Fin m))
    (z : ℂ) (vCount : Fin m → ℕ) (E : Fin m → Fin m → ℕ) :
    expectedProfileAbsContrib d n m bk z vCount E =
      ‖profileComplexWeight bk z vCount E‖ *
        ∫ g, (#(Finset.univ.filter fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)) : ℝ)
          ∂cmMeasure d n := by
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  let P_all : Finset (RegPairing d n) := SimpleGraph.pairingFinset (RegHalfEdge d n)
  unfold expectedProfileAbsContrib
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    Finset.integral_uniformOn_finset, smul_eq_mul, smul_eq_mul]
  have hsum : ∑ g ∈ P_all,
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)),
          ‖normConfigWeightPairing bk g z σ‖ =
      ‖profileComplexWeight bk z vCount E‖ *
        ∑ g ∈ P_all,
          (#(Finset.univ.filter fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hgP := SimpleGraph.mem_pairingFinset.mp hg
    have hpt : ∀ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)),
        ‖normConfigWeightPairing bk g z σ‖ = ‖profileComplexWeight bk z vCount E‖ := fun σ hσ ↦ by
      have hsp := (Finset.mem_filter.mp hσ).2
      rw [normConfigWeightPairing_eq_profileComplexWeight bk hgP z σ]
      rcases Prod.mk.inj hsp with ⟨h1, h2⟩
      rw [h1, h2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum]; ring

theorem norm_expectedProfileContrib_le_abs (d n m : ℕ) (bk : BetheKernel (Fin m)) (z : ℂ)
    (vCount : Fin m → ℕ) (E : Fin m → Fin m → ℕ) :
    ‖expectedProfileContrib d n m bk z vCount E‖ ≤
      expectedProfileAbsContrib d n m bk z vCount E := by
  rw [expectedProfileContrib_eq_weight_mul_count,
    expectedProfileAbsContrib_eq_norm_weight_mul_count,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg]
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

end StirlingAndWeights

/-! ### 2. Complex Modulus Rate `Ψ_z(ρ, Q)` and Proposition 5.3(1) -/

section ComplexModRateAndProp53Part1

/-- Complex modulus profile rate `Ψ_z(ρ, Q)` (Appendix D.3, Proof of Lemma 5.5(1)):
`Ψ_z(ρ, Q) = (d - 1) ∑_a ρ_a log ρ_a - (d / 2) ∑_{a,b} Q_{ab} log Q_{ab}`
`  + ∑_a ρ_a log |π_a(z)| + (d / 2) ∑_{a,b} Q_{ab} log |M_{ab}(z)|`. -/
@[expose] noncomputable def complexProfileModRate {Ω : Type*} [Fintype Ω] (d : ℕ)
    (bk : BetheKernel Ω) (z : ℂ) (ρ : Ω → ℝ) (Q : Ω → Ω → ℝ) : ℝ :=
  profileEntropicRate d ρ Q + (∑ a : Ω, ρ a * Real.log ‖bk.π z a‖) +
    ((d : ℝ) / 2) * (∑ a : Ω, ∑ b : Ω, Q a b * Real.log ‖bk.M z a b‖)

/-- Extended-real complex modulus profile rate `Ψ_z(ρ, Q) ∈ EReal`, equal to `⊥` (`-∞`) whenever
`ρ` charges a zero of `π(z)` or `Q` charges a zero of `M(z)`. -/
@[expose] noncomputable def complexProfileModRateEReal {Ω : Type*} [Fintype Ω] (d : ℕ)
    (bk : BetheKernel Ω) (z : ℂ) (ρ : Ω → ℝ) (Q : Ω → Ω → ℝ) : EReal :=
  open scoped Classical in
  if (∀ a : Ω, bk.π z a = 0 → ρ a = 0) ∧ (∀ a b : Ω, bk.M z a b = 0 → Q a b = 0) then
    (complexProfileModRate d bk z ρ Q : EReal)
  else ⊥

/-- At real `s` with real nonnegative `P(s) = P₀` and positive marginal `π₀`, `Ψ_s(ρ, Q)`
coincides with `profileBetheRate d π₀ P₀ ρ Q` whenever `Q ≪ P₀`. -/
theorem complexProfileModRate_eq_profileBetheRate {Ω : Type*} [Fintype Ω] (d : ℕ)
    {bk : BetheKernel Ω} {s : ℝ} {π₀ : Ω → ℝ} {P₀ : Ω → Ω → ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Ω, 0 ≤ P₀ a b) (hπ_pos : ∀ a : Ω, 0 < π₀ a)
    (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a)
    {ρ : Ω → ℝ} {Q : Ω → Ω → ℝ} (hmarg : IsEdgeMarginal ρ Q)
    (hsupp : ∀ a b : Ω, P₀ a b = 0 → Q a b = 0) :
    complexProfileModRate d bk (s : ℂ) ρ Q = profileBetheRate d π₀ P₀ ρ Q := by
  have hπC : ∀ a : Ω, bk.π (s : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
    simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
  have hπ_norm : ∀ a : Ω, ‖bk.π (s : ℂ) a‖ = π₀ a := fun a ↦ by
    rw [hπC a, Complex.norm_real, Real.norm_of_nonneg (hπ_pos a).le]
  have hM_norm : ∀ a b : Ω, ‖bk.M (s : ℂ) a b‖ = P₀ a b / (π₀ a * π₀ b) := fun a b ↦ by
    rw [BetheKernel.M, hP_eq a b, hπC a, hπC b, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hP_nn a b) (mul_pos (hπ_pos a)
        (hπ_pos b)).le)]
  have hKL1 : finKLDivergence ρ π₀ =
      (∑ a : Ω, ρ a * Real.log (ρ a)) - ∑ a : Ω, ρ a * Real.log (π₀ a) := by
    simp only [finKLDivergence, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hρ : ρ a = 0
    · simp [hρ]
    · rw [Real.log_div hρ (hπ_pos a).ne', mul_sub]
  have hKL2 : finKLDivergence (Function.uncurry Q) (Function.uncurry P₀) =
      (∑ a : Ω, ∑ b : Ω, Q a b * Real.log (Q a b)) -
        ∑ a : Ω, ∑ b : Ω, Q a b * Real.log (P₀ a b) := by
    simp only [finKLDivergence, Fintype.sum_prod_type, Function.uncurry, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hQ : Q a b = 0
    · simp [hQ]
    · have hPne : P₀ a b ≠ 0 := fun h ↦ hQ (hsupp a b h)
      rw [Real.log_div hQ hPne, mul_sub]
  have hM_sum : ∑ a : Ω, ∑ b : Ω, Q a b * Real.log ‖bk.M (s : ℂ) a b‖ =
      (∑ a : Ω, ∑ b : Ω, Q a b * Real.log (P₀ a b)) - 2 * ∑ a : Ω, ρ a * Real.log (π₀ a) := by
    have hpt : ∀ a b : Ω, Q a b * Real.log ‖bk.M (s : ℂ) a b‖ =
        Q a b * Real.log (P₀ a b) - Q a b * Real.log (π₀ a) - Q a b * Real.log (π₀ b) := by
      intro a b
      by_cases hQ : Q a b = 0
      · simp [hQ]
      · have hPne : P₀ a b ≠ 0 := fun h ↦ hQ (hsupp a b h)
        rw [hM_norm a b, Real.log_div hPne (mul_pos (hπ_pos a) (hπ_pos b)).ne',
          Real.log_mul (hπ_pos a).ne' (hπ_pos b).ne']
        ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have hA : ∑ a : Ω, ∑ b : Ω, Q a b * Real.log (π₀ a) = ∑ a : Ω, ρ a * Real.log (π₀ a) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, hmarg.2.2.2.2 a]
    have hB : ∑ a : Ω, ∑ b : Ω, Q a b * Real.log (π₀ b) = ∑ a : Ω, ρ a * Real.log (π₀ a) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by
        simp_rw [hmarg.2.2.2.1 _ b, ← Finset.sum_mul, hmarg.2.2.2.2 b]
    linarith
  unfold complexProfileModRate profileEntropicRate profileBetheRate
  simp_rw [hπ_norm]
  rw [hM_sum, hKL1, hKL2]
  ring

/-- Uniform complex Stirling upper bound on `expectedProfileAbsContrib` (Appendix D.3):
either `Ψ_z(ρ, Q) = ⊥` and the expected contribution vanishes identically, or it is bounded by
`exp(n * Ψ_z(ρ, Q) + C * log(n + 1))` with `C` depending only on `d` and `m`. -/
theorem expectedProfileAbsContrib_le_exp {n d m : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hS : Even (d * n))
    (bk : BetheKernel (Fin m)) (z : ℂ) {vCount : Fin m → ℕ} {E : Fin m → Fin m → ℕ}
    (hfeas : IsFeasibleProfile n d m vCount E) :
    let ρ := profileVertexDensity n m vCount
    let Q := profileEdgeDensity n d m E
    let C : ℝ := ((m : ℝ) + 1) + 2 * (m : ℝ) * Real.log (d : ℝ) + 4 * ((m : ℝ) + 1)
    (complexProfileModRateEReal d bk z ρ Q = ⊥ →
      expectedProfileAbsContrib d n m bk z vCount E = 0 ∧
      expectedProfileContrib d n m bk z vCount E = 0) ∧
    (complexProfileModRateEReal d bk z ρ Q ≠ ⊥ →
      expectedProfileAbsContrib d n m bk z vCount E ≤
        Real.exp ((n : ℝ) * complexProfileModRate d bk z ρ Q + C * Real.log ((n : ℝ) + 1))) := by
  intro ρ Q C
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdn_pos : (0 : ℝ) < (d : ℝ) * (n : ℝ) := mul_pos hd_pos hn_pos
  have hcond_iff : ((∀ a : Fin m, bk.π z a = 0 → ρ a = 0) ∧
      (∀ a b : Fin m, bk.M z a b = 0 → Q a b = 0)) ↔
      ((∀ a : Fin m, bk.π z a = 0 → vCount a = 0) ∧
      (∀ a b : Fin m, bk.M z a b = 0 → E a b = 0)) := by
    simp only [ρ, Q, profileVertexDensity, profileEdgeDensity, div_eq_zero_iff, hn_pos.ne',
      hdn_pos.ne', or_false, Nat.cast_eq_zero]
  have hnorm_w : ‖profileComplexWeight bk z vCount E‖ =
      (∏ a : Fin m, ‖bk.π z a‖ ^ vCount a) *
        ((∏ p ∈ strictUpperPairs m, ‖bk.M z p.1 p.2‖ ^ E p.1 p.2) *
          ∏ a : Fin m, ‖bk.M z a a‖ ^ (E a a / 2)) := by
    simp only [profileComplexWeight, norm_mul, norm_prod, norm_pow]
  constructor
  · intro hbot
    have hnot : ¬ ((∀ a : Fin m, bk.π z a = 0 → ρ a = 0) ∧
        (∀ a b : Fin m, bk.M z a b = 0 → Q a b = 0)) := by
      intro hok
      have hne : complexProfileModRateEReal d bk z ρ Q ≠ ⊥ := by
        rw [complexProfileModRateEReal, ite_eq_left hok]
        exact EReal.coe_ne_bot _
      exact hne hbot
    rw [hcond_iff] at hnot
    have hw0 : profileComplexWeight bk z vCount E = 0 := by
      by_cases h1 : ∀ a : Fin m, bk.π z a = 0 → vCount a = 0
      · have h2 : ¬ ∀ a b : Fin m, bk.M z a b = 0 → E a b = 0 := fun h2 ↦ hnot ⟨h1, h2⟩
        push Not at h2
        rcases h2 with ⟨a, b, hM0, hEne⟩
        unfold profileComplexWeight
        refine mul_eq_zero_of_right _ ?_
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := (a, b))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) ?_) _
          simp [hM0, zero_pow hEne]
        · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) ?_)
          rcases hfeas.2.2.2 a with ⟨k, hk⟩
          have hk0 : E a a / 2 ≠ 0 := by omega
          simp [hM0, zero_pow hk0]
        · refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := (b, a))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) ?_) _
          rw [bk.M_symm z b a, hfeas.2.1 b a, hM0, zero_pow hEne]
      · push Not at h1
        rcases h1 with ⟨a, hπ0, hvne⟩
        unfold profileComplexWeight
        exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ a)
          (by simp [hπ0, zero_pow hvne])) _
    rw [expectedProfileAbsContrib_eq_norm_weight_mul_count,
      expectedProfileContrib_eq_weight_mul_count, hw0, norm_zero, zero_mul, zero_mul]
    exact ⟨rfl, rfl⟩
  · intro hne_bot
    have hok : (∀ a : Fin m, bk.π z a = 0 → vCount a = 0) ∧
        (∀ a b : Fin m, bk.M z a b = 0 → E a b = 0) := by
      rw [← hcond_iff]
      by_contra hnot
      have : complexProfileModRateEReal d bk z ρ Q = ⊥ := by
        rw [complexProfileModRateEReal, ite_eq_right hnot]
      exact hne_bot this
    have hp1 : ∀ a : Fin m, 0 < ‖bk.π z a‖ ^ vCount a := fun a ↦ by
      by_cases hv : vCount a = 0
      · simp [hv]
      · exact pow_pos (norm_pos_iff.mpr fun h0 ↦ hv (hok.1 a h0)) _
    have hp2 : ∀ p ∈ strictUpperPairs m, 0 < ‖bk.M z p.1 p.2‖ ^ E p.1 p.2 := fun p _ ↦ by
      by_cases hE : E p.1 p.2 = 0
      · simp [hE]
      · exact pow_pos (norm_pos_iff.mpr fun h0 ↦ hE (hok.2 p.1 p.2 h0)) _
    have hp3 : ∀ a : Fin m, 0 < ‖bk.M z a a‖ ^ (E a a / 2) := fun a ↦ by
      by_cases hE : E a a / 2 = 0
      · simp [hE]
      · exact pow_pos (norm_pos_iff.mpr fun h0 ↦ hE (by rw [hok.2 a a h0])) _
    have hw_pos : 0 < ‖profileComplexWeight bk z vCount E‖ := by
      rw [hnorm_w]
      exact mul_pos (Finset.prod_pos fun a _ ↦ hp1 a)
        (mul_pos (Finset.prod_pos hp2) (Finset.prod_pos fun a _ ↦ hp3 a))
    have hlog_w : Real.log ‖profileComplexWeight bk z vCount E‖ =
        (n : ℝ) * ((∑ a : Fin m, ρ a * Real.log ‖bk.π z a‖) +
          ((d : ℝ) / 2) * ∑ a : Fin m, ∑ b : Fin m, Q a b * Real.log ‖bk.M z a b‖) := by
      rw [hnorm_w, Real.log_mul (Finset.prod_pos fun a _ ↦ hp1 a).ne'
          (mul_pos (Finset.prod_pos hp2) (Finset.prod_pos fun a _ ↦ hp3 a)).ne',
        Real.log_mul (Finset.prod_pos hp2).ne' (Finset.prod_pos fun a _ ↦ hp3 a).ne',
        Real.log_prod fun a _ ↦ (hp1 a).ne',
        Real.log_prod fun p hp ↦ (hp2 p hp).ne',
        Real.log_prod fun a _ ↦ (hp3 a).ne']
      simp_rw [Real.log_pow]
      have h1 : ∑ a : Fin m, (vCount a : ℝ) * Real.log ‖bk.π z a‖ =
          (n : ℝ) * ∑ a : Fin m, ρ a * Real.log ‖bk.π z a‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [ρ, profileVertexDensity]; field_simp [hn_pos.ne']
      have h2 : (∑ p ∈ strictUpperPairs m, (E p.1 p.2 : ℝ) * Real.log ‖bk.M z p.1 p.2‖) +
            (∑ a : Fin m, ((E a a / 2 : ℕ) : ℝ) * Real.log ‖bk.M z a a‖) =
          (n : ℝ) * (((d : ℝ) / 2) * ∑ a : Fin m, ∑ b : Fin m, Q a b * Real.log ‖bk.M z a b‖) := by
        have hdiag : ∀ a : Fin m, ((E a a / 2 : ℕ) : ℝ) = (E a a : ℝ) / 2 := fun a ↦ by
          rcases hfeas.2.2.2 a with ⟨k, hk⟩
          have : E a a / 2 = k := by omega
          rw [this, show E a a = 2 * k by omega]; push_cast; ring
        have hsym : ∀ a b : Fin m, (E a b : ℝ) * Real.log ‖bk.M z a b‖ =
            (E b a : ℝ) * Real.log ‖bk.M z b a‖ := fun a b ↦ by
          rw [hfeas.2.1 a b, bk.M_symm z a b]
        have hsplit := sum_symm_split_real (fun a b ↦ (E a b : ℝ) * Real.log ‖bk.M z a b‖) hsym
        have hQ : ∑ a : Fin m, ∑ b : Fin m, (E a b : ℝ) * Real.log ‖bk.M z a b‖ =
            ((d : ℝ) * (n : ℝ)) * ∑ a : Fin m, ∑ b : Fin m, Q a b * Real.log ‖bk.M z a b‖ := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [Q, profileEdgeDensity]; field_simp [hd_pos.ne', hn_pos.ne']
        simp_rw [hdiag, div_mul_eq_mul_div, ← Finset.sum_div]
        linarith
      rw [h1, h2]; ring
    rw [expectedProfileAbsContrib_eq_norm_weight_mul_count]
    have hst := stirling_expected_profile_assignments_le hd hn hS hfeas
    calc ‖profileComplexWeight bk z vCount E‖ *
          ∫ g, (#(Finset.univ.filter fun σ : Fin n → Fin m ↦ spinProfile σ g = (vCount, E)) : ℝ)
            ∂cmMeasure d n
        ≤ Real.exp (Real.log ‖profileComplexWeight bk z vCount E‖) *
            Real.exp ((n : ℝ) * profileEntropicRate d ρ Q + C * Real.log ((n : ℝ) + 1)) := by
          rw [Real.exp_log hw_pos]
          exact mul_le_mul_of_nonneg_left hst hw_pos.le
      _ = Real.exp ((n : ℝ) * complexProfileModRate d bk z ρ Q + C * Real.log ((n : ℝ) + 1)) := by
          rw [← Real.exp_add, hlog_w]; congr 1; unfold complexProfileModRate; ring

/-- **Proposition 5.3, Part 1 (`prop:profile-moments`)**: at any real parameter `s` with real
nonnegative `P(s) = P₀` and positive marginal `π₀`, uniformly over all feasible profiles
`(vCount, E)`, the expected contribution to `𝒵_G(s)` is real nonnegative and bounded above by
`exp(n * Φ_s(ρ, Q) + C * log(n + 1))` (and equals `0` whenever `Q` charges a zero of `P₀`). -/
theorem prop_profile_moments_part1 {n d m : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hS : Even (d * n))
    {bk : BetheKernel (Fin m)} {s : ℝ} {π₀ : Fin m → ℝ} {P₀ : Fin m → Fin m → ℝ}
    (hP_eq : ∀ a b : Fin m, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hP_nn : ∀ a b : Fin m, 0 ≤ P₀ a b) (hπ_pos : ∀ a : Fin m, 0 < π₀ a)
    (hrow : ∀ a : Fin m, ∑ b : Fin m, P₀ a b = π₀ a)
    {vCount : Fin m → ℕ} {E : Fin m → Fin m → ℕ} (hfeas : IsFeasibleProfile n d m vCount E) :
    let ρ := profileVertexDensity n m vCount
    let Q := profileEdgeDensity n d m E
    let C : ℝ := ((m : ℝ) + 1) + 2 * (m : ℝ) * Real.log (d : ℝ) + 4 * ((m : ℝ) + 1)
    (expectedProfileContrib d n m bk (s : ℂ) vCount E).im = 0 ∧
    0 ≤ (expectedProfileContrib d n m bk (s : ℂ) vCount E).re ∧
    (profileBetheRateEReal d π₀ P₀ ρ Q = ⊥ →
      expectedProfileContrib d n m bk (s : ℂ) vCount E = 0) ∧
    (profileBetheRateEReal d π₀ P₀ ρ Q ≠ ⊥ →
      (expectedProfileContrib d n m bk (s : ℂ) vCount E).re ≤
        Real.exp ((n : ℝ) * profileBetheRate d π₀ P₀ ρ Q + C * Real.log ((n : ℝ) + 1))) := by
  intro ρ Q C
  have hπC : ∀ a : Fin m, bk.π (s : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
    simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
  have hMC : ∀ a b : Fin m, bk.M (s : ℂ) a b = ((P₀ a b / (π₀ a * π₀ b) : ℝ) : ℂ) := fun a b ↦ by
    rw [BetheKernel.M, hP_eq a b, hπC a, hπC b, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  have hw_real : ∃ r : ℝ, 0 ≤ r ∧ profileComplexWeight bk (s : ℂ) vCount E = (r : ℂ) := by
    refine ⟨(∏ a : Fin m, π₀ a ^ vCount a) *
      ((∏ p ∈ strictUpperPairs m, (P₀ p.1 p.2 / (π₀ p.1 * π₀ p.2)) ^ E p.1 p.2) *
        ∏ a : Fin m, (P₀ a a / (π₀ a * π₀ a)) ^ (E a a / 2)), ?_, ?_⟩
    · exact mul_nonneg (Finset.prod_nonneg fun a _ ↦ pow_nonneg (hπ_pos a).le _)
        (mul_nonneg (Finset.prod_nonneg fun p _ ↦ pow_nonneg
            (div_nonneg (hP_nn p.1 p.2) (mul_pos (hπ_pos p.1) (hπ_pos p.2)).le) _)
          (Finset.prod_nonneg fun a _ ↦ pow_nonneg
            (div_nonneg (hP_nn a a) (mul_pos (hπ_pos a) (hπ_pos a)).le) _))
    · simp only [profileComplexWeight, hπC, hMC, Complex.ofReal_mul, Complex.ofReal_prod,
        Complex.ofReal_pow]
  rcases hw_real with ⟨r, hr_nn, hr_eq⟩
  have hcontrib_re : expectedProfileContrib d n m bk (s : ℂ) vCount E =
      ((expectedProfileAbsContrib d n m bk (s : ℂ) vCount E : ℝ) : ℂ) := by
    rw [expectedProfileContrib_eq_weight_mul_count,
      expectedProfileAbsContrib_eq_norm_weight_mul_count,
      hr_eq, Complex.norm_real, Real.norm_of_nonneg hr_nn, Complex.ofReal_mul]
  have habs_nn : 0 ≤ expectedProfileAbsContrib d n m bk (s : ℂ) vCount E := by
    rw [expectedProfileAbsContrib_eq_norm_weight_mul_count]
    let _ := instMeasurableSpaceRegPairing d n
    let _ := instDiscreteMeasurableSpaceRegPairing d n
    exact mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  have hEReal_eq : complexProfileModRateEReal d bk (s : ℂ) ρ Q =
      profileBetheRateEReal d π₀ P₀ ρ Q := by
    have hπ_ne : ∀ a : Fin m, bk.π (s : ℂ) a ≠ 0 := fun a ↦ by
      rw [hπC a]; exact Complex.ofReal_ne_zero.mpr (hπ_pos a).ne'
    have hM_iff : ∀ a b : Fin m, bk.M (s : ℂ) a b = 0 ↔ P₀ a b = 0 := fun a b ↦ by
      rw [hMC a b, Complex.ofReal_eq_zero, div_eq_zero_iff]
      exact ⟨fun h ↦ h.resolve_right (mul_pos (hπ_pos a) (hπ_pos b)).ne', Or.inl⟩
    have hsupp_iff : ((∀ a : Fin m, bk.π (s : ℂ) a = 0 → ρ a = 0) ∧
        (∀ a b : Fin m, bk.M (s : ℂ) a b = 0 → Q a b = 0)) ↔
        ∀ a b : Fin m, P₀ a b = 0 → Q a b = 0 :=
      ⟨fun ⟨_, h2⟩ a b hP ↦ h2 a b ((hM_iff a b).mpr hP),
        fun h ↦ ⟨fun a h0 ↦ absurd h0 (hπ_ne a), fun a b hM ↦ h a b ((hM_iff a b).mp hM)⟩⟩
    by_cases hsupp : ∀ a b : Fin m, P₀ a b = 0 → Q a b = 0
    · have hsupp' := hsupp_iff.mpr hsupp
      rw [complexProfileModRateEReal, profileBetheRateEReal, ite_eq_left hsupp', ite_eq_left hsupp,
        complexProfileModRate_eq_profileBetheRate d hP_eq hP_nn hπ_pos hrow
          (isEdgeMarginal_of_isFeasibleProfile hd hn hfeas) hsupp]
    · have hsupp' : ¬ ((∀ a : Fin m, bk.π (s : ℂ) a = 0 → ρ a = 0) ∧
          (∀ a b : Fin m, bk.M (s : ℂ) a b = 0 → Q a b = 0)) := fun h ↦ hsupp (hsupp_iff.mp h)
      rw [complexProfileModRateEReal, profileBetheRateEReal, ite_eq_right hsupp',
        ite_eq_right hsupp]
  have hmain := expectedProfileAbsContrib_le_exp hd hn hS bk (s : ℂ) hfeas
  refine ⟨by rw [hcontrib_re, Complex.ofReal_im],
    by rw [hcontrib_re, Complex.ofReal_re]; exact habs_nn,
    fun hbot ↦ (hmain.1 (hEReal_eq.trans hbot)).2, fun hne ↦ ?_⟩
  have hsupp : ∀ a b : Fin m, P₀ a b = 0 → Q a b = 0 := by
    by_contra hnot
    exact hne (by rw [profileBetheRateEReal, ite_eq_right hnot])
  rw [hcontrib_re, Complex.ofReal_re,
    ← complexProfileModRate_eq_profileBetheRate d hP_eq hP_nn hπ_pos hrow
      (isEdgeMarginal_of_isFeasibleProfile hd hn hfeas) hsupp]
  exact hmain.2 (hEReal_eq.symm ▸ hne)

end ComplexModRateAndProp53Part1

end Papers.arxiv_2610_40510
