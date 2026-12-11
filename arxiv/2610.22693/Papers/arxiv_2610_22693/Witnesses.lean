/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Main
public import Papers.arxiv_2610_22693.Rate
public import Papers.arxiv_2610_22693.Regression
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Non-vacuity witnesses (arXiv:2610.22693v1, Theorems 3.1–3.4)

This file checks that the hypotheses and the conclusions of the headline theorems are not
vacuous.

Theorem 3.1 (`Papers.arxiv_2610_22693.approximation`):
* `holderClass_nonconstant` : the non-constant function `x ↦ x₀ / 2` lies in the Hölder ball
  `𝓗₁^s([0,1]^D)` for every `s > 0` and `D ≥ 1`;
* `exists_nonconstant_mem_holderClass` : the Hölder ball contains a non-constant function;
* `approxRate_lt_one` (in `Rate.lean`) : the rate `ε_{N,L}` is `< 1` for `N ≥ 2`, `L ≥ 1`;
* `tendsto_approxRate_atTop` : `ε_{N,L} → 0` as `N → ∞`;
* `approximation_nonvacuous` : Theorem 3.1 applied to the witness `x ↦ x₀ / 2`.

Theorem 3.2 (`Papers.arxiv_2610_22693.lowerBound`):
* `zero_mem_netFns` : the zero function lies in `𝓕_{D,1}(N, L, B)` for every `B ≥ 0`;
* `approxError_holderClass_netFns_le_one` : the approximation error bounded from below in
  Theorem 3.2 is at most `1` (in particular it is not `⊤`).

Corollary 3.3 (`Papers.arxiv_2610_22693.entropyOptimality`):
* `exists_mul_approxRate_lt` : for every constant `C` there are `N ≥ 2`, `L ≥ 1` with
  `C ε_{N,L} < 1/4`.

Theorem 3.4 (`Papers.arxiv_2610_22693.regression`):
* `exists_balanced` : the balance condition `n^{D/(2s+D)} ≤ N² L² log N ≤ K n^{D/(2s+D)}` holds
  for suitable `N ≥ 2`, `L ≥ 1` with `K = 8`, for every `n ≥ 1`;
* `clippedNetFns_nonempty`, `exists_approxERM`, `exists_regression_estimator` : approximate
  empirical risk minimizers over the clipped network class exist;
* `isProbabilityMeasure_sampleLaw`, `isProbabilityMeasure_uniformCube`,
  `uniformCube_unitCube_compl` : the sample law is a probability measure, and the uniform
  distribution on `[0,1]^D` is a design law concentrated on `[0,1]^D`;
* `regression_nonvacuous` : Theorem 3.4 applied to the witness `f₀(x) = x₀ / 2`, the uniform
  design law on `[0,1]^D`, and the networks and estimators above, so that all of its hypotheses
  hold jointly.
-/

public section

noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_22693

/-- The continuous linear functional `x ↦ x i / 2`. -/
private def halfProj {D : ℕ} (i : Fin D) : (Fin D → ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousLinearMap.proj i

private lemma halfProj_apply {D : ℕ} (i : Fin D) (x : Fin D → ℝ) : halfProj i x = x i / 2 := by
  simp only [halfProj, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  ring

private lemma norm_halfProj_le {D : ℕ} (i : Fin D) : ‖halfProj i‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have h := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at h
  rw [halfProj_apply, Real.norm_eq_abs, abs_div, abs_two]
  linarith

private lemma fderiv_halfProj {D : ℕ} (i : Fin D) :
    fderiv ℝ (halfProj i) = fun _ ↦ halfProj i :=
  funext fun _ ↦ (halfProj i).fderiv

/-- The derivatives of positive order of `halfProj i` do not depend on the base point. -/
private lemma iteratedFDeriv_halfProj_succ {D : ℕ} (i : Fin D) (n : ℕ) (x y : Fin D → ℝ) :
    iteratedFDeriv ℝ (n + 1) (halfProj i) x = iteratedFDeriv ℝ (n + 1) (halfProj i) y := by
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    Function.comp_apply, fderiv_halfProj]
  rcases n with _ | n
  · congr 1
  · rw [iteratedFDeriv_const_of_ne n.succ_ne_zero, Pi.zero_apply, Pi.zero_apply]

private lemma norm_iteratedFDeriv_halfProj_succ_le {D : ℕ} (i : Fin D) (n : ℕ)
    (x : Fin D → ℝ) : ‖iteratedFDeriv ℝ (n + 1) (halfProj i) x‖ ≤ 1 / 2 := by
  rw [← norm_iteratedFDeriv_fderiv, fderiv_halfProj]
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_zero]
    exact norm_halfProj_le i
  · rw [iteratedFDeriv_const_of_ne n.succ_ne_zero, Pi.zero_apply, norm_zero]
    norm_num

private lemma iteratedFDeriv_halfProj_of_eq_zero {D : ℕ} (i : Fin D) {k : ℕ} (hk : k = 0)
    (x : Fin D → ℝ) (v : Fin k → Fin D → ℝ) :
    iteratedFDeriv ℝ k (halfProj i) x v = x i / 2 := by
  subst hk
  rw [iteratedFDeriv_zero_apply, halfProj_apply]

private lemma iteratedFDeriv_halfProj_of_ne_zero {D : ℕ} (i : Fin D) {k : ℕ} (hk : k ≠ 0)
    (x y : Fin D → ℝ) (v : Fin k → Fin D → ℝ) :
    iteratedFDeriv ℝ k (halfProj i) x v = iteratedFDeriv ℝ k (halfProj i) y v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [iteratedFDeriv_halfProj_succ i n x y]

private lemma abs_iteratedFDeriv_halfProj_le {D : ℕ} (i : Fin D) (k : ℕ) {x : Fin D → ℝ}
    (hx : x ∈ unitCube D) (v : Fin k → Fin D → ℝ) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |iteratedFDeriv ℝ k (halfProj i) x v| ≤ 1 := by
  rcases k with _ | k
  · have h0 := hx.1 i
    have h1 := hx.2 i
    rw [Pi.zero_apply] at h0
    rw [Pi.one_apply] at h1
    rw [iteratedFDeriv_halfProj_of_eq_zero i rfl, abs_div, abs_two, abs_of_nonneg h0]
    linarith
  · have hprod : ∏ j, ‖v j‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hv j
    calc |iteratedFDeriv ℝ (k + 1) (halfProj i) x v|
        ≤ ‖iteratedFDeriv ℝ (k + 1) (halfProj i) x‖ * ∏ j, ‖v j‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ 1 / 2 * 1 :=
          mul_le_mul (norm_iteratedFDeriv_halfProj_succ_le i k x) hprod
            (Finset.prod_nonneg fun j _ ↦ norm_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num

/-- **Non-constant Hölder witness.** For every smoothness `s` (in particular every `s > 0`) and
dimension `D ≥ 1`, the non-constant linear function `x ↦ x₀ / 2` belongs to the Hölder ball
`𝓗₁^s([0,1]^D)`, so the hypothesis `f ∈ holderClass s 1 0 1` of Theorem 3.1 is satisfiable by a
non-trivial `f`. -/
theorem holderClass_nonconstant (s : ℝ) (D : ℕ) (hD : 1 ≤ D) :
    (fun x : Fin D → ℝ ↦ x ⟨0, hD⟩ / 2) ∈ holderClass s 1 (0 : Fin D → ℝ) 1 := by
  set i : Fin D := ⟨0, hD⟩
  have hf : (fun x : Fin D → ℝ ↦ x i / 2) = halfProj i :=
    funext fun x ↦ (halfProj_apply i x).symm
  have hP : ∀ (α : Fin D → ℕ) (x : Fin D → ℝ), x ∈ unitCube D →
      multiIndexPartial α (fun x ↦ x i / 2) (Set.Icc 0 1) x =
        iteratedFDeriv ℝ (multiIndexDirs α).length (halfProj i) x
          (fun k ↦ Pi.single ((multiIndexDirs α).get k) 1) := by
    intro α x hx
    rw [multiIndexPartial, hf, iteratedFDerivWithin_eq_iteratedFDeriv
      (uniqueDiffOn_unitCube D) (halfProj i).contDiff.contDiffAt hx]
  refine ⟨?_, ?_, ?_⟩
  · rw [hf]
    exact (halfProj i).contDiff.contDiffOn
  · intro α _ x hx
    rw [hP α x hx]
    refine abs_iteratedFDeriv_halfProj_le i _ hx _ fun j ↦ ?_
    rw [Pi.norm_single, norm_one]
  · intro α hα x hx y hy hxy
    rw [hP α x hx, hP α y hy]
    obtain hm | hm := Nat.eq_zero_or_pos (⌈s⌉₊ - 1)
    · have hl : (multiIndexDirs α).length = 0 := by rw [length_multiIndexDirs, hα, hm]
      rw [iteratedFDeriv_halfProj_of_eq_zero i hl, iteratedFDeriv_halfProj_of_eq_zero i hl, hm,
        Nat.cast_zero, sub_zero]
      have hs1 : s ≤ 1 := by
        have h : ⌈s⌉₊ ≤ 1 := by omega
        exact_mod_cast Nat.ceil_le.mp h
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hle1 : ‖x - y‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
        have hx0 := hx.1 j
        have hx1 := hx.2 j
        have hy0 := hy.1 j
        have hy1 := hy.2 j
        rw [Pi.zero_apply] at hx0 hy0
        rw [Pi.one_apply] at hx1 hy1
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have hcoord : |x i - y i| ≤ ‖x - y‖ := by
        have h := norm_le_pi_norm (x - y) i
        rwa [Pi.sub_apply, Real.norm_eq_abs] at h
      have hrp : ‖x - y‖ ≤ ‖x - y‖ ^ s := Real.self_le_rpow_of_le_one hpos.le hle1 hs1
      rw [div_le_one (Real.rpow_pos_of_pos hpos _), ← sub_div, abs_div, abs_two]
      linarith [abs_nonneg (x i - y i)]
    · have hl : (multiIndexDirs α).length ≠ 0 := by
        rw [length_multiIndexDirs, hα]
        omega
      rw [iteratedFDeriv_halfProj_of_ne_zero i hl x y, sub_self, abs_zero, zero_div]
      exact zero_le_one

/-- The Hölder ball `𝓗₁^s([0,1]^D)` of Theorem 3.1 contains a function that is not constant on
the unit cube. -/
theorem exists_nonconstant_mem_holderClass (s : ℝ) (D : ℕ) (hD : 1 ≤ D) :
    ∃ f ∈ holderClass s 1 (0 : Fin D → ℝ) 1, f 0 ≠ f 1 := by
  refine ⟨_, holderClass_nonconstant s D hD, ?_⟩
  simp only [Pi.zero_apply, Pi.one_apply]
  norm_num

/-- **The rate vanishes.** For `s > 0`, `D ≥ 1`, `L ≥ 1`, the rate `ε_{N,L}` of Theorem 3.1
tends to `0` as the width parameter `N → ∞`. -/
theorem tendsto_approxRate_atTop (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) (L : ℕ)
    (hL : 1 ≤ L) : Tendsto (fun N : ℕ ↦ approxRate s D N L) atTop (𝓝 0) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hL' : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  have hbase : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) atTop atTop :=
    (((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      hL').atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ((tendsto_rpow_neg_atTop (div_pos hs hD')).comp hbase).congr fun N ↦ ?_
  simp only [Function.comp_apply, approxRate, neg_div]

/-- **Non-vacuous instance of Theorem 3.1.** For every `s > 0` and `D ≥ 1` there are constants
`A ≥ 1`, `C ≥ 1` such that for all `N ≥ 2`, `L ≥ 1` the non-constant Hölder function
`x ↦ x₀ / 2` is approximated on `[0,1]^D` by a network `φ ∈ 𝓕_{D,1}(AN, AL, 1)` within
`C ε_{N,L}`, where `ε_{N,L} < 1`. -/
theorem approximation_nonvacuous (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) :
    ∃ (A : ℕ) (C : ℝ), 0 < A ∧ 1 ≤ C ∧ ∀ N L : ℕ, 2 ≤ N → 1 ≤ L →
      approxRate s D N L < 1 ∧
      ∃ φ ∈ fnnClass D 1 (A * N) (A * L) 1,
        ∀ x ∈ unitCube D, |x ⟨0, hD⟩ / 2 - φ x 0| ≤ C * approxRate s D N L := by
  obtain ⟨A, C, hA, hC, h⟩ := approximation s hs D hD
  exact ⟨A, C, hA, hC, fun N L hN hL ↦ ⟨approxRate_lt_one s hs D hD N L hN hL,
    h N L hN hL _ (holderClass_nonconstant s D hD)⟩⟩

/-! ### Theorem 3.2: the approximation error is finite -/

/-- The zero function is a network in `𝓕_{D,1}(N, L, B)` for every `B ≥ 0`; in particular the
class `netFns D N L B` is nonempty. -/
theorem zero_mem_netFns (D N L : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (fun _ ↦ 0 : (Fin D → ℝ) → ℝ) ∈ netFns D N L B := by
  classical
  let p : Fin (L + 2) → ℕ := fun i ↦ if i = 0 then D else if i = Fin.last (L + 1) then 1 else 0
  have hl : Fin.last (L + 1) ≠ 0 := Fin.last_pos.ne'
  have h₁ : p (Fin.last (L + 1)) = 1 := by simp [p, hl]
  refine ⟨_, ⟨p, by simp [p], h₁, ReluNetwork.zeroParams L p, 0,
    fun i hi hi' ↦ by simp [p, hi, hi'], ReluNetwork.isWeightBounded_zeroParams hB,
    fun _ ↦ by simpa using hB, rfl⟩, fun x ↦ ?_⟩
  simp

/-- **Theorem 3.2 is not trivially true.** For every `B ≥ 0` (in particular `B = N^b`), the
approximation error of the Hölder ball `𝓗₁^s([0,1]^D)` by `𝓕_{D,1}(N, L, B)` is at most `1`
(witnessed by the zero network). So it is not `⊤`, and the lower bound `c ε_{N,L}` of
`lowerBound` is a genuine constraint. -/
theorem approxError_holderClass_netFns_le_one (s : ℝ) (D N L : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    approxError (holderClass s 1 (0 : Fin D → ℝ) 1) (netFns D N L B) ≤ 1 := by
  unfold approxError
  refine iSup₂_le fun f hf ↦ (iInf₂_le _ (zero_mem_netFns D N L hB)).trans ?_
  unfold cubeDist
  refine iSup₂_le fun x hx ↦ ?_
  rw [sub_zero]
  exact ENNReal.ofReal_le_one.2 (abs_le_one_of_holder hf hx)

/-! ### Corollary 3.3: the accuracy condition is satisfiable -/

/-- **The hypothesis of Corollary 3.3 is satisfiable.** For `s > 0`, `D ≥ 1` and every constant
`C` there are `N ≥ 2` and `L ≥ 1` with `C ε_{N,L} < 1/4`. -/
theorem exists_mul_approxRate_lt (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) (C : ℝ) :
    ∃ N L : ℕ, 2 ≤ N ∧ 1 ≤ L ∧ C * approxRate s D N L < 1 / 4 := by
  have h := (tendsto_approxRate_atTop s hs D hD 1 le_rfl).const_mul C
  rw [mul_zero] at h
  obtain ⟨N, hN, h2⟩ :=
    ((h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).and (eventually_ge_atTop 2)).exists
  exact ⟨N, 1, h2, le_rfl, hN⟩

/-! ### Theorem 3.4: the balance condition and the estimator are realizable -/

/-- **The balance condition of Theorem 3.4 is satisfiable with `K = 8`.** For `s > 0` and every
`n ≥ 1` there are `N ≥ 2` and `L ≥ 1` (indeed `L = 1`) with
`n^{D/(2s+D)} ≤ N² L² log N ≤ 8 n^{D/(2s+D)}`. -/
theorem exists_balanced (s : ℝ) (hs : 0 < s) (D n : ℕ) (hn : 1 ≤ n) :
    ∃ N L : ℕ, 2 ≤ N ∧ 1 ≤ L ∧
      (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) ≤ (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N ∧
      (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N ≤ 8 * (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) := by
  classical
  set q : ℝ := (n : ℝ) ^ ((D : ℝ) / (2 * s + D))
  have hq1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hex : ∃ N : ℕ, 2 ≤ N ∧ q ≤ (N : ℝ) ^ 2 * Real.log N := by
    refine ⟨max 3 ⌈q⌉₊, le_max_of_le_left (by norm_num), ?_⟩
    have hM3 : (3 : ℝ) ≤ (max 3 ⌈q⌉₊ : ℕ) := by exact_mod_cast le_max_left 3 ⌈q⌉₊
    have hqM : q ≤ (max 3 ⌈q⌉₊ : ℕ) :=
      (Nat.le_ceil q).trans (by exact_mod_cast le_max_right 3 ⌈q⌉₊)
    have hlog : 1 ≤ Real.log (max 3 ⌈q⌉₊ : ℕ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hM3
    nlinarith
  obtain ⟨N, hNdef⟩ : ∃ N, N = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨hN2, hqN⟩ : 2 ≤ N ∧ q ≤ (N : ℝ) ^ 2 * Real.log N := hNdef ▸ Nat.find_spec hex
  refine ⟨N, 1, hN2, le_rfl, by simpa using hqN, ?_⟩
  simp only [Nat.cast_one, one_pow, mul_one]
  rcases hN2.eq_or_lt with hN | hN
  · subst hN
    have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    nlinarith
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hfail : ¬ (2 ≤ M ∧ q ≤ (M : ℝ) ^ 2 * Real.log M) :=
      Nat.find_min hex (by omega : M < Nat.find hex)
    have hlt : (M : ℝ) ^ 2 * Real.log M < q := by
      by_contra h
      exact hfail ⟨by omega, not_lt.1 h⟩
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
    have hlog2 : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM2
    have hlogM1 : Real.log ((M : ℝ) + 1) ≤ 2 * Real.log M := by
      calc Real.log ((M : ℝ) + 1) ≤ Real.log (2 * M) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log M := by linarith
    have hsq : ((M : ℝ) + 1) ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by nlinarith
    have hlogM1' : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg (by linarith)
    push_cast
    calc ((M : ℝ) + 1) ^ 2 * Real.log ((M : ℝ) + 1)
        ≤ 4 * (M : ℝ) ^ 2 * (2 * Real.log M) := by gcongr
      _ = 8 * ((M : ℝ) ^ 2 * Real.log M) := by ring
      _ ≤ 8 * q := by linarith

/-- The clipped network class `𝓖 = {clip_{[-1,1]} ∘ f : f ∈ 𝓕_{D,1}(N, L, 1)}` of Theorem 3.4 is
nonempty (it contains the zero function). -/
theorem clippedNetFns_nonempty (D N L : ℕ) : (clippedNetFns D N L).Nonempty :=
  ⟨_, _, zero_mem_netFns D N L zero_le_one, rfl⟩

/-- **Approximate empirical risk minimizers exist.** For every nonempty class `𝓖`, regression
function `f₀`, sample size `n` and tolerance `Δ > 0` there is an estimator `f̂` with values in
`𝓖` whose empirical risk is, on every sample, within `Δ` of that of every `g ∈ 𝓖`. -/
theorem exists_approxERM {D n : ℕ} {G : Set ((Fin D → ℝ) → ℝ)} (hG : G.Nonempty)
    (f₀ : (Fin D → ℝ) → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ fhat : Sample D n → (Fin D → ℝ) → ℝ, (∀ ω, fhat ω ∈ G) ∧
      ∀ ω, ∀ g ∈ G, empRisk f₀ (fhat ω) ω ≤ empRisk f₀ g ω + Δ := by
  have key : ∀ ω : Sample D n, ∃ h ∈ G, ∀ g ∈ G, empRisk f₀ h ω ≤ empRisk f₀ g ω + Δ := by
    intro ω
    have hbdd : BddBelow ((fun g ↦ empRisk f₀ g ω) '' G) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨g, -, rfl⟩
      unfold empRisk
      exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
    obtain ⟨_, ⟨h, hh, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hG.image _)
      (lt_add_of_pos_right (sInf ((fun g ↦ empRisk f₀ g ω) '' G)) hΔ)
    exact ⟨h, hh, fun g hg ↦ hlt.le.trans (by gcongr; exact csInf_le hbdd ⟨g, hg, rfl⟩)⟩
  choose fhat hfhat using key
  exact ⟨fhat, fun ω ↦ (hfhat ω).1, fun ω ↦ (hfhat ω).2⟩

/-- **The estimator hypotheses of Theorem 3.4 are satisfiable.** For every `n ≥ 1`, `N`, `L`
and `f₀` there is an estimator `f̂` with values in the clipped network class that minimizes the
empirical risk up to `r_n²` on every sample (hence almost surely, for every design law and
noise level). -/
theorem exists_regression_estimator (s : ℝ) {D : ℕ} (n N L : ℕ) (hn : 1 ≤ n)
    (f₀ : (Fin D → ℝ) → ℝ) :
    ∃ fhat : Sample D n → (Fin D → ℝ) → ℝ, (∀ ω, fhat ω ∈ clippedNetFns D N L) ∧
      ∀ ω, ∀ g ∈ clippedNetFns D N L,
        empRisk f₀ (fhat ω) ω ≤ empRisk f₀ g ω + regRate s D n ^ 2 :=
  exists_approxERM (clippedNetFns_nonempty D N L) f₀ (pow_pos (regRate_pos hn) 2)

/-- **The sample law is a probability measure.** If the design law `P` and the noise law `ν`
are probability measures, so is `sampleLaw P ν n = Pⁿ ⊗ νⁿ`; in particular the expectations in
`oracleInequality` and `regression` are not taken with respect to the zero measure. -/
theorem isProbabilityMeasure_sampleLaw {D : ℕ} (P : Measure (Fin D → ℝ))
    [IsProbabilityMeasure P] (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (sampleLaw P ν n) := by
  unfold sampleLaw
  infer_instance

/-- The uniform distribution on `[0,1]^D` (Lebesgue measure restricted to the cube) is a
probability measure. -/
theorem isProbabilityMeasure_uniformCube (D : ℕ) :
    IsProbabilityMeasure (volume.restrict (unitCube D)) :=
  ⟨by simp [Real.volume_Icc_pi]⟩

/-- The uniform distribution on `[0,1]^D` is concentrated on `[0,1]^D`. -/
theorem uniformCube_unitCube_compl (D : ℕ) : volume.restrict (unitCube D) (unitCube D)ᶜ = 0 := by
  rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]


/-- **Non-vacuous instance of Theorem 3.4.** For every `s > 0` and `D ≥ 1` there is `A ≥ 1` such
that for every noise level `γ` there is `C` with the following property: for every `n ≥ 1` there
are `N ≥ 2`, `L ≥ 1` satisfying the balance condition with `K = 8`, and an approximate empirical
risk minimizer `f̂` over `𝓖_n = clippedNetFns D (AN) (AL)`, such that for the non-constant Hölder
function `f₀(x) = x₀ / 2` and the uniform design law on `[0,1]^D` the conclusion of `regression`
holds. -/
theorem regression_nonvacuous (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) :
    ∃ A : ℕ, 0 < A ∧ ∀ γ : ℝ≥0, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∃ (N L : ℕ) (fhat : Sample D n → (Fin D → ℝ) → ℝ), 2 ≤ N ∧ 1 ≤ L ∧
        (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) ≤ (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N ∧
        (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N ≤ 8 * (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) ∧
        (∀ ω, fhat ω ∈ clippedNetFns D (A * N) (A * L)) ∧
        ∃ U : Sample D n → ℝ≥0∞, Measurable U ∧
          (∀ᵐ ω ∂sampleLaw (volume.restrict (unitCube D))
              (ProbabilityTheory.gaussianReal 0 (γ ^ 2)) n,
            l2DistSq (volume.restrict (unitCube D)) (fhat ω) (fun x ↦ x ⟨0, hD⟩ / 2) ≤ U ω) ∧
          ∫⁻ ω, U ω ∂sampleLaw (volume.restrict (unitCube D))
              (ProbabilityTheory.gaussianReal 0 (γ ^ 2)) n ≤
            ENNReal.ofReal (C * regRate s D n ^ 2) := by
  obtain ⟨A, hA, h⟩ := regression s hs D hD
  refine ⟨A, hA, fun γ ↦ ?_⟩
  obtain ⟨C, hC⟩ := h γ 8
  refine ⟨C, fun n hn ↦ ?_⟩
  obtain ⟨N, L, hN, hL, hlow, hup⟩ := exists_balanced s hs D n hn
  obtain ⟨fhat, hmem, herm⟩ := exists_regression_estimator s n (A * N) (A * L) hn
    (fun x : Fin D → ℝ ↦ x ⟨0, hD⟩ / 2)
  have := isProbabilityMeasure_uniformCube D
  exact ⟨N, L, fhat, hN, hL, hlow, hup, hmem, hC n N L hn hN hL hlow hup
    (volume.restrict (unitCube D)) (uniformCube_unitCube_compl D) _ (holderClass_nonconstant s D hD)
    fhat hmem
    (ae_of_all _ herm)⟩

end Papers.arxiv_2610_22693
