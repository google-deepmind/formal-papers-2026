/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.CovarianceFamilyChecks
import Mathlib.Analysis.PSeries

/-! # Two further families in the remark after Corollary 5.6 -/

@[expose] public section

open Matrix Filter
open scoped Topology

namespace Papers.arxiv_2612_42617

variable {p : ℕ} {d : Fin p → ℝ}

/-- The scalar argument of a profile is the rank, starting at one. -/
def HasProfileBounds (d : Fin p → ℝ) (w : ℝ → ℝ) (L U : ℝ) : Prop :=
  ∀ i, L * w ((i.val+1 : ℕ) : ℝ) ≤ d i ∧ d i ≤ U * w ((i.val+1 : ℕ) : ℝ)

/-- A uniform comparison across two ranks, with an exponent above one. -/
def HasSummableRatio (w : ℝ → ℝ) (s K : ℝ) : Prop :=
  ∀ x y : ℝ, 1 ≤ x → x ≤ y → w y * y^s ≤ K * (w x * x^s)

/-- Exponential decay with scale η and exponent κ, evaluated at rank x. -/
noncomputable def generalExponentialProfile (η κ x : ℝ) : ℝ :=
  Real.exp (-η * x^κ)

/-- The shift makes the first rank well-defined for all real b. -/
noncomputable def logPolynomialProfile (a b x : ℝ) : ℝ :=
  x^(-a) * (1 + Real.log x)^(-b)

private theorem affine_log_bound {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : ℝ, 0 < x → B * Real.log x ≤ δ * x + C := by
  refine ⟨-B * (1 + Real.log (δ/B)), ?_⟩
  intro x hx
  have h := Real.log_le_sub_one_of_pos (mul_pos (div_pos hδ hB) hx)
  rw [Real.log_mul (div_pos hδ hB).ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hB.le
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hB.ne'] at h'
  linarith

/-- Works for every positive shape parameter, including stretched exponentials.
The comparison uses the ratio of two ranks. -/
theorem generalExponential_ratio {η κ s : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ HasSummableRatio (generalExponentialProfile η κ) s K := by
  obtain ⟨C, hC⟩ := affine_log_bound (div_pos hs hκ) hη
  refine ⟨Real.exp (η+C), Real.exp_pos _, ?_⟩
  intro x y hx hxy
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := hx₀.trans_le hxy
  have hX := Real.one_le_rpow hx hκ.le
  have hp := Real.rpow_pos_of_pos hx₀ κ
  have hq := Real.rpow_pos_of_pos hy₀ κ
  have hratio : y^κ / x^κ ≤ y^κ - x^κ + 1 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx₀.le hxy hκ.le))
      (sub_nonneg.mpr hX)]
  have he := (hC _ (div_pos hq hp)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hratio hη.le) _)
  rw [Real.log_div hq.ne' hp.ne', Real.log_rpow hy₀, Real.log_rpow hx₀,
    ← mul_sub, ← mul_assoc, div_mul_cancel₀ _ hκ.ne'] at he
  unfold generalExponentialProfile
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp, Real.log_exp,
    Real.log_rpow hy₀, Real.log_rpow hx₀]
  linarith

theorem logPolynomialProfile_pos (a b : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    0 < logPolynomialProfile a b x :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hx)) _)

private theorem logPolynomialProfile_log (a b : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log (logPolynomialProfile a b x) = -a * Real.log x - b * Real.log (1 + Real.log x) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hl := add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hx)
  rw [logPolynomialProfile, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hx₀, Real.log_rpow hl]
  ring

/-- Every exponent strictly below a absorbs the logarithmic factor uniformly
over both ranks, even when a negative b increases the profile near the origin. -/
theorem logPolynomial_ratio {a s : ℝ} (b : ℝ) (hs : s < a) :
    ∃ K : ℝ, 0 < K ∧ HasSummableRatio (logPolynomialProfile a b) s K := by
  have hb : 0 < |b| + 1 := by positivity
  obtain ⟨C, hC⟩ := affine_log_bound hb (sub_pos.mpr hs)
  refine ⟨Real.exp (a-s+C), Real.exp_pos _, ?_⟩
  intro x y hx hxy
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := hx₀.trans_le hxy
  have hl := Real.log_nonneg hx
  have hxy' := Real.log_le_log hx₀ hxy
  have hp : 0 < 1 + Real.log x := by linarith
  have hq : 0 < 1 + Real.log y := by linarith
  have hu := div_pos hq hp
  have hratio : (1 + Real.log y) / (1 + Real.log x) ≤ 1 + (Real.log y - Real.log x) := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg hl (sub_nonneg.mpr hxy')]
  have hlog := Real.log_nonneg ((one_le_div hp).mpr (by linarith : 1 + Real.log x ≤ 1 + Real.log y))
  have he := (mul_le_mul_of_nonneg_right
    ((neg_le_abs b).trans (le_add_of_nonneg_right zero_le_one)) hlog).trans
    ((hC _ hu).trans (add_le_add_left (mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hs.le)) _))
  rw [Real.log_div hq.ne' hp.ne'] at he
  have hxw := logPolynomialProfile_pos a b hx
  have hyw := logPolynomialProfile_pos a b (hx.trans hxy)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, logPolynomialProfile_log a b hx,
    logPolynomialProfile_log a b (hx.trans hxy), Real.log_rpow hy₀, Real.log_rpow hx₀]
  linarith

variable {w : ℝ → ℝ} {s K L U t : ℝ}

private theorem profile_nonneg (hw : ∀ x, 1 ≤ x → 0 < w x) (hL : 0 < L)
    (h : HasProfileBounds d w L U) (i : Fin p) : 0 ≤ d i :=
  (mul_pos hL (hw _
    (by exact_mod_cast Nat.succ_pos i.val))).le.trans (h i).1
/-- Comparing every index to the first gives a summable majorant. -/
theorem profile_trace_bound (hw : ∀ x, 1 ≤ x → 0 < w x) (hs : 1 < s)
    (hK : 0 < K) (hr : HasSummableRatio w s K) (hU : 0 < U)
    (h : HasProfileBounds d w L U) :
    ∑ i, d i ≤ U * K * w 1 * ∑' j : ℕ, ((j+1 : ℕ) : ℝ)^(-s) := by
  let f (j : ℕ) := ((j+1 : ℕ) : ℝ)^(-s)
  have hf : Summable f := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith))
  have hterm (i : Fin p) : d i ≤ U * K * w 1 * f i.val := by
    have hj : 1 ≤ ((i.val+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.val
    have hp := hr 1 _ le_rfl hj
    rw [Real.one_rpow, mul_one] at hp
    refine (h i).2.trans ?_
    dsimp only [f]
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      mul_assoc, mul_assoc U]
    exact mul_le_mul_of_nonneg_left hp hU.le
  have hw₁ := hw 1 le_rfl
  calc
    _ ≤ ∑ i : Fin p, U * K * w 1 * f i.val := Finset.sum_le_sum fun i _ => hterm i
    _ = U * K * w 1 * ∑ j ∈ Finset.range p, f j := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range f]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun j _ => by dsimp [f]; positivity))
      (by positivity)

/-- The first rank below t is at most twice the inclusive count.
No ordering of the entries inside the two envelopes is required. -/
private theorem first_below_count (hd : ∀ i : Fin p, i.val = 0 → t ≤ d i)
    {i : Fin p} (hi : d i < t) (hfirst : ∀ j : Fin p, d j < t → i.val ≤ j.val) :
    ((i.val + 1 : ℕ) : ℝ) ≤ 2 * (eigenvalueCountAt d t : ℝ) := by
  have hpos : i.val ≠ 0 := fun hz => hi.not_ge (hd i hz)
  let active := (Finset.univ.filter fun j => t ≤ d j).map Fin.valEmbedding
  have hsub : Finset.range i.val ⊆ active := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    let j : Fin p := ⟨k, hk'.trans i.isLt⟩
    have hj : t ≤ d j := le_of_not_gt fun hlt => hk'.not_ge (hfirst j hlt)
    exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  have hcard : i.val ≤ eigenvalueCountAt d t := by
    simpa [active, eigenvalueCountAt] using Finset.card_le_card hsub
  exact_mod_cast (show i.val + 1 ≤ 2 * eigenvalueCountAt d t by
    omega)
private theorem shrinkage_after_cutoff (hK : 0 < K) (hr : HasSummableRatio w s K)
    (hL : 0 < L) (hU : 0 < U) (h : HasProfileBounds d w L U)
    (hd : ∀ i, 0 ≤ d i) (ht : 0 < t) {i : Fin p} (hi : d i < t)
    (j : Fin p) (hij : i.val ≤ j.val) :
    d j / (d j + t) ≤ (U * K / L) * ((i.val+1 : ℕ) : ℝ)^s * ((j.val+1 : ℕ) : ℝ)^(-s) := by
  let x := ((i.val+1 : ℕ) : ℝ)
  let y := ((j.val+1 : ℕ) : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast Nat.succ_pos i.val
  have hy : x ≤ y := by dsimp [x, y]; exact_mod_cast Nat.succ_le_succ hij
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := hx₀.trans_le hy
  have hlow : w x ≤ t / L := (le_div_iff₀' hL).mpr ((h i).1.trans hi.le)
  have he : d j * y^s ≤ U * (K * (t / L * x^s)) := by
    calc
      _ ≤ U * (w y * y^s) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h j).2 (by positivity)
      _ ≤ U * (K * (w x * x^s)) := mul_le_mul_of_nonneg_left (hr x y hx hy) hU.le
      _ ≤ _ := by gcongr
  refine (div_le_div_of_nonneg_left (hd j) ht (le_add_of_nonneg_left (hd j))).trans ?_
  change d j / t ≤ U * K / L * x^s * y^(-s)
  rw [Real.rpow_neg hy₀.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ ht]
  exact he.trans (le_of_eq
    (by ring))
/-- Split after the first rank below t. Each term up to that rank costs at most one.
A polynomial tail relative to that rank bounds the remaining shrinkage. -/
theorem profile_effectiveDimension (hw : ∀ x, 1 ≤ x → 0 < w x) (hs : 1 < s)
    (hK : 0 < K) (hr : HasSummableRatio w s K) (hL : 0 < L) (hU : 0 < U)
    (h : HasProfileBounds d w L U) (ht : 0 < t) (ht₁ : t ≤ L * w 1) :
    effectiveDimension (diagonal d) t ≤
      2 * (1 + U * K / L / (s-1)) * eigenvalueCountAt d t := by
  have hd := profile_nonneg hw hL h
  let A := U * K / L
  have hA : 0 < A := by unfold A; positivity
  have hs₁ := sub_pos.mpr hs
  have hc : 1 ≤ 1 + A / (s-1) := le_add_of_nonneg_right (by positivity)
  rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) ht,
    trace_whitenedPopulation_diagonal d hd ht]
  let f (j : ℕ) := if hj : j < p then d ⟨j,hj⟩ / (d ⟨j,hj⟩ + t) else 0
  have hf (i : Fin p) : f i.val = d i / (d i + t) := by simp [f]
  have hhead (k : ℕ) : ∑ j ∈ Finset.range k, f j ≤ (k : ℝ) := by
    have hf₁ (j : ℕ) : f j ≤ 1 := by
      dsimp only [f]
      split
      · exact (div_le_one (add_pos_of_nonneg_of_pos (hd _) ht)).mpr (by linarith)
      · exact zero_le_one
    simpa using Finset.sum_le_sum (s := Finset.range k) fun j _ => hf₁ j
  simp_rw [← hf, Fin.sum_univ_eq_sum_range f]
  let below := Finset.univ.filter fun i => d i < t
  by_cases hbelow : below.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image below Fin.val hbelow
    have hi' := (Finset.mem_filter.mp hi).2
    have hfirst (j : Fin p) (hj : d j < t) : i.val ≤ j.val :=
      hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    have hd₀ (j : Fin p) (hj : j.val = 0) : t ≤ d j := by
      apply le_trans _ (h j).1
      simpa only [hj, zero_add, Nat.cast_one] using ht₁
    let m := i.val + 1
    have hmp : m ≤ p := i.isLt
    have hm : 0 < m := Nat.succ_pos _
    have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hcount : (m : ℝ) ≤ 2 * eigenvalueCountAt d t := first_below_count hd₀ hi' hfirst
    have htail : ∑ j ∈ Finset.Ico m p, f j ≤ (A * (m:ℝ)^s) * ((m:ℝ)^(1-s)/(s-1)) := by
      calc
        _ ≤ ∑ j ∈ Finset.Ico m p, A * (m:ℝ)^s * ((j+1 : ℕ):ℝ)^(-s) := by
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
          rw [show f j = _ from hf ⟨j,hj₂⟩]
          exact shrinkage_after_cutoff hK hr hL hU h hd ht hi' ⟨j,hj₂⟩
            ((Nat.le_succ i.val).trans hj₁)
        _ = A * (m:ℝ)^s * ∑ j ∈ Finset.Ico m p, ((j+1 : ℕ):ℝ)^(-s) := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (polynomial_tail_sum hs hm hmp) (by positivity)
    have hpow : (m:ℝ)^s * (m:ℝ)^(1-s) = m := by
      rw [← Real.rpow_add hm₀, show s+(1-s)=1 by ring, Real.rpow_one]
    rw [← Finset.sum_range_add_sum_Ico f hmp]
    calc
      _ ≤ (m:ℝ) + (A * (m:ℝ)^s) * ((m:ℝ)^(1-s)/(s-1)) := add_le_add (hhead m) htail
      _ = (1 + A / (s-1)) * m := by
        rw [← mul_div_assoc, mul_assoc A, hpow]
        ring
      _ ≤ (1 + A / (s-1)) * (2 * eigenvalueCountAt d t) :=
        mul_le_mul_of_nonneg_left hcount (zero_le_one.trans hc)
      _ = _ := by unfold A; ring
  · have hall : ∀ i, t ≤ d i := fun i => le_of_not_gt fun hi =>
      hbelow ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hcount : eigenvalueCountAt d t = p := by simp [eigenvalueCountAt, hall]
    rw [hcount]
    exact (hhead p).trans (le_mul_of_one_le_left (by positivity)
      (by change 1 ≤ 2*(1+A/(s-1)); linarith))

/-- Uniform constants for the whole envelope. The trace is bounded before either
normalization, and effective dimension is controlled down to arbitrarily small t. -/
def ProfileCovarianceBounds (w : ℝ → ℝ) (L U : ℝ) : Prop :=
  ∃ B E t₁ : ℝ, 0 < E ∧ 0 < t₁ ∧ ∀ {p : ℕ} (S : Set (Fin p → ℝ)),
    (∀ d ∈ S, HasProfileBounds d w L U) →
    (∀ d ∈ S, (∀ i, 0 < d i) ∧ ∑ i, d i ≤ B) ∧
      HasEffectiveDimensionBound S E t₁ ∧ HasScaleRegularity S (2*E) t₁

theorem profile_covariance_bounds (hw : ∀ x, 1 ≤ x → 0 < w x) (hs : 1 < s)
    (hK : 0 < K) (hr : HasSummableRatio w s K) (hL : 0 < L) (hU : 0 < U) :
    ProfileCovarianceBounds w L U := by
  have hs' := sub_pos.mpr hs
  refine ⟨U * K * w 1 * ∑' j : ℕ, ((j+1 : ℕ) : ℝ)^(-s), 2 * (1 + U*K/L/(s-1)),
    L * w 1, by positivity, mul_pos hL (hw 1 le_rfl), ?_⟩
  intro p S hS
  have he : HasEffectiveDimensionBound S (2 * (1 + U*K/L/(s-1))) (L * w 1) :=
    fun d hd _ ht ht₁ => profile_effectiveDimension hw hs hK hr hL hU (hS d hd) ht ht₁
  refine ⟨?_, he, scaleRegularity_of_effectiveDimension
    (fun d hd => profile_nonneg hw hL (hS d hd)) he⟩
  intro d hd
  refine ⟨?_, profile_trace_bound hw hs hK hr hU (hS d hd)⟩
  intro i
  exact (mul_pos hL (hw _
    (by exact_mod_cast Nat.succ_pos i.val))).trans_le (hS d hd i).1
/-- The two manuscript assumptions and the normalization by n used in the risk theorems. -/
theorem profile_covariance_assumptions {dim : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (dim n) → ℝ)}
    (hb : ProfileCovarianceBounds w L U) (hp : Tendsto dim atTop atTop)
    (h : ∀ n, ∀ d ∈ S n, HasProfileBounds d w L U) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d ∈ S n, (∑ i, d i) / (dim n : ℝ) ≤ ε) ∧
      HasVanishingTrace S ∧ ∃ E t₁ : ℝ, 0 < E ∧ 0 < t₁ ∧
        ∀ n, HasEffectiveDimensionBound (S n) E t₁ := by
  obtain ⟨B,E,t₁,hE,ht,hb'⟩ := hb
  have htr : ∀ n, ∀ d ∈ S n, ∑ i, d i ≤ B :=
    fun n d hd => ((hb' (S n) (h n)).1 d hd).2
  obtain ⟨hp', hn⟩ := trace_limits_of_uniform_bound hp htr
  exact ⟨hp', hn, E, t₁, hE, ht, fun n => (hb' (S n) (h n)).2.1⟩

/-- The remark after Corollary 5.6 for exp(-η j^κ) with arbitrary κ > 0. -/
theorem generalExponential_covariance_bounds {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hL : 0 < L) (hU : 0 < U) :
    ProfileCovarianceBounds (generalExponentialProfile η κ) L U := by
  obtain ⟨K,hK,hr⟩ := generalExponential_ratio hη hκ (s := 2) (by norm_num)
  exact profile_covariance_bounds (fun _ _ => Real.exp_pos _) (by norm_num : (1:ℝ) < 2)
    hK hr hL hU

/-- The remark after Corollary 5.6 for j^(-a) (1 + log j)^(-b), allowing either sign of b. -/
theorem logPolynomial_covariance_bounds {a : ℝ} (ha : 1 < a) (b : ℝ)
    (hL : 0 < L) (hU : 0 < U) :
    ProfileCovarianceBounds (logPolynomialProfile a b) L U := by
  obtain ⟨K,hK,hr⟩ := logPolynomial_ratio b (by linarith : (a+1)/2 < a)
  exact profile_covariance_bounds (fun _ hx => logPolynomialProfile_pos a b hx)
    (by
      linarith : 1 < (a+1)/2) hK hr hL hU
/-- The profile agrees with the alternative log(e j) notation for every rank. -/
theorem logPolynomialProfile_eq (a b : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    logPolynomialProfile a b x = x^(-a) * (Real.log (Real.exp 1 * x))^(-b) := by
  rw [logPolynomialProfile, Real.log_mul (Real.exp_pos 1).ne' (zero_lt_one.trans_le hx).ne',
    Real.log_exp]

/-- Starting at rank two the shifted and unshifted envelopes are equivalent
with one constant for both comparisons. -/
theorem logPolynomial_tail_comparison (b : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a x : ℝ, 2 ≤ x →
      logPolynomialProfile a b x ≤ C * (x^(-a) * (Real.log x)^(-b)) ∧
      x^(-a) * (Real.log x)^(-b) ≤ C * logPolynomialProfile a b x := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let M := 1 + (Real.log 2)⁻¹
  have hm : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨M^|b|, Real.one_le_rpow hm (abs_nonneg _), ?_⟩
  intro a x hx
  have hx₀ : 0 < x := by linarith
  have hl := Real.log_le_log (by norm_num) hx
  have hp := h₂.trans_le hl
  let z := 1 + (Real.log x)⁻¹
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  have hzm : z ≤ M := by
    dsimp only [z, M]
    gcongr
  have hpow (r : ℝ) (hr : r ≤ |b|) : z^r ≤ M^|b| :=
    (Real.rpow_le_rpow_of_exponent_le hz hr).trans
      (Real.rpow_le_rpow (zero_le_one.trans hz) hzm (abs_nonneg _))
  have hfactor : logPolynomialProfile a b x = z^(-b) * (x^(-a) * Real.log x^(-b)) := by
    have he : 1 + Real.log x = z * Real.log x := by
      dsimp [z]
      rw [add_mul, inv_mul_cancel₀ hp.ne', one_mul, add_comm]
    rw [logPolynomialProfile, he, Real.mul_rpow (zero_le_one.trans hz) hp.le]
    ring
  have hpos := logPolynomialProfile_pos a b (by linarith : 1 ≤ x)
  constructor
  · rw [hfactor]
    exact mul_le_mul_of_nonneg_right (hpow _ (neg_le_abs b)) (by positivity)
  · refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (hpow _ (le_abs_self b)) hpos.le)
    rw [hfactor, ← mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hz), add_neg_cancel,
      Real.rpow_zero, one_mul]

/-- A separate first eigenvalue and the literal unshifted tail from the manuscript. -/
noncomputable def logPolynomialTail (a b x : ℝ) : ℝ :=
  if x = 1 then 1 else x^(-a) * (Real.log x)^(-b)

/-- The alternative convention permits any first eigenvalue between L and U.
The rest of the envelope uses log j starting at rank two. -/
theorem logPolynomialTail_covariance_bounds {a : ℝ} (ha : 1 < a) (b : ℝ)
    (hL : 0 < L) (hU : 0 < U) :
    ProfileCovarianceBounds (logPolynomialTail a b) L U := by
  obtain ⟨C,hC,hcomp⟩ := logPolynomial_tail_comparison b
  have hc := zero_lt_one.trans_le hC
  obtain ⟨B,E,t₁,hE,ht,hb⟩ := logPolynomial_covariance_bounds ha b (div_pos hL hc) (mul_pos hU hc)
  refine ⟨B,E,t₁,hE,ht,?_⟩
  intro p S hs
  apply hb S
  intro d hd i
  have hi := hs d hd i
  let x := ((i.val+1 : ℕ) : ℝ)
  have he : logPolynomialProfile a b x ≤ C * logPolynomialTail a b x ∧
      logPolynomialTail a b x ≤ C * logPolynomialProfile a b x := by
    by_cases hz : i.val = 0
    · have hx : x = 1 := by simp [x, hz]
      simp [hx, logPolynomialProfile, logPolynomialTail, hC]
    have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast (show 2 ≤ i.val + 1 by omega)
    rw [logPolynomialTail, ite_eq_right (by linarith : x ≠ 1)]
    exact hcomp a x hx
  constructor
  · refine le_trans ?_ hi.1
    calc
      _ ≤ L / C * (C * logPolynomialTail a b x) :=
        mul_le_mul_of_nonneg_left he.1 (div_pos hL hc).le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
  · refine hi.2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he.2 hU.le

end Papers.arxiv_2612_42617
