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

public import Papers.arxiv_2612_42617.RankTraceInequality

/-! # Total variation of the thresholded response (Lemma E.9) -/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2612_42617

/-- A nondecreasing gain between zero and one times a nonincreasing multiplier
between zero and C has total variation at most 2C. The partition need not avoid jumps. -/
theorem variation_monotone_mul_antitone {s : Set ℝ} {a b : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha : MonotoneOn a s) (hb : AntitoneOn b s)
    (ha' : ∀ x ∈ s, 0 ≤ a x ∧ a x ≤ 1) (hb' : ∀ x ∈ s, 0 ≤ b x ∧ b x ≤ C) :
    eVariationOn (fun x => a x * b x) s ≤ ENNReal.ofReal (2 * C) := by
  let w (x : ℝ) := C * a x - b x
  have hstep (x y : ℝ) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
      |a y * b y - a x * b x| ≤ w y - w x := by
    have h₁ := sub_nonneg.mpr (ha hx hy hxy)
    have h₂ := sub_nonneg.mpr (hb hx hy hxy)
    have hp := mul_nonneg (sub_nonneg.mpr (hb' y hy).2) h₁
    have hn := mul_nonneg (sub_nonneg.mpr (ha' x hx).2) h₂
    unfold w
    rw [abs_le]
    constructor
    · nlinarith only [hn, mul_nonneg (add_nonneg hC (hb' y hy).1) h₁]
    · nlinarith only [hp, mul_nonneg (add_nonneg zero_le_one (ha' x hx).1) h₂]
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hus⟩⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.sum_le_sum (fun i _ => hstep (u i) (u (i+1)) (hus i) (hus (i+1))
    (hu (Nat.le_succ i)))).trans ?_
  rw [Finset.sum_range_sub (fun i => w (u i))]
  unfold w
  nlinarith only [mul_le_mul_of_nonneg_left (ha' _ (hus n)).2 hC,
    mul_nonneg hC (ha' _ (hus 0)).1, (hb' _ (hus n)).1, (hb' _ (hus 0)).2]

/-- The gain, with the cutoff included as in the paper. -/
noncomputable def cutoffGain (q : ℕ) (r t x : ℝ) : ℝ :=
  if t ≤ x then iteratedTikhonovResponse q r x else 0

/-- A geometric sum extends H(x)/x across zero. This auxiliary multiplier has
value q/r there, while the actual thresholded variance is zero. -/
noncomputable def tikhonovQuotient (q : ℕ) (r x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range q, (r / (x + r)) ^ k) / (x + r)

theorem tikhonovQuotient_zero (q : ℕ) {r : ℝ} (hr : 0 < r) :
    tikhonovQuotient q r 0 = q / r := by
  simp [tikhonovQuotient, hr.ne']

theorem mul_tikhonovQuotient (q : ℕ) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    x * tikhonovQuotient q r x = iteratedTikhonovResponse q r x := by
  have hp : 0 < x + r := by positivity
  have h : 1 - r / (x + r) = x / (x + r) := by field_simp; ring
  unfold iteratedTikhonovResponse tikhonovQuotient
  rw [← geom_sum_mul_neg, h]
  ring

/-- The scalar variance in the matrix trace is exactly the paper's response,
including the point x = 0 by the convention for division in ℝ. -/
theorem tikhonovVariance_eq_response (q : ℕ) (r t x : ℝ) :
    tikhonovVariance q r t x =
      if t ≤ x then (iteratedTikhonovResponse q r x)^2 / x else 0 := by
  by_cases hx : x = 0
  · simp [hx, tikhonovVariance]
  unfold tikhonovVariance thresholdTikhonov
  split
  · field_simp
  · simp

theorem tikhonovVariance_factorization (q : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    tikhonovVariance q r t x = cutoffGain q r t x * tikhonovQuotient q r x := by
  rw [tikhonovVariance_eq_response, cutoffGain, ← mul_tikhonovQuotient q hr hx]
  split
  · rcases hx.eq_or_lt with h | h
    · simp [← h]
    · field_simp
  · simp

/-- On the nonnegative half line, the thresholded gain is nondecreasing and
takes values in the unit interval. This includes a possible upward jump at t. -/
theorem cutoffGain_monotone (q : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    MonotoneOn (cutoffGain q r t) (Set.Ici 0) ∧
    ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ cutoffGain q r t x ∧ cutoffGain q r t x ≤ 1 := by
  have hn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ iteratedTikhonovResponse q r x :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)))
  constructor
  · intro x hx y hy hxy
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    unfold cutoffGain
    by_cases ht : t ≤ x
    · rw [ite_eq_left ht, ite_eq_left (ht.trans hxy)]
      exact sub_le_sub_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hr.le (by positivity : 0 < x + r)
          (by linarith : x + r ≤ y + r)) q) _
    · rw [ite_eq_right ht]
      split
      · exact hn y hy
      · exact le_rfl
  · intro x hx
    change 0 ≤ x at hx
    unfold cutoffGain
    split
    · exact ⟨hn x hx, sub_le_self _ (by positivity)⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- Each term in the geometric sum decreases, including from its value at zero. -/
theorem tikhonovQuotient_antitone (q : ℕ) {r : ℝ} (hr : 0 < r) :
    AntitoneOn (tikhonovQuotient q r) (Set.Ici 0) ∧
    ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ tikhonovQuotient q r x ∧ tikhonovQuotient q r x ≤ q / r := by
  have hm : AntitoneOn (tikhonovQuotient q r) (Set.Ici 0) := by
    intro x hx y _ hxy
    change 0 ≤ x at hx
    have hd : x + r ≤ y + r := by linarith
    have hp : 0 < x + r := by positivity
    have hp' := hp.trans_le hd
    unfold tikhonovQuotient
    apply div_le_div₀ (by positivity) _ hp hd
    exact Finset.sum_le_sum (fun k _ =>
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hr.le hp hd) k)
  refine ⟨hm, ?_⟩
  intro x hx
  refine ⟨?_, (hm (Set.mem_Ici.mpr le_rfl) hx (Set.mem_Ici.mp hx)).trans_eq
    (tikhonovQuotient_zero q hr)⟩
  change 0 ≤ x at hx
  unfold tikhonovQuotient
  positivity

/-- Lemma E.9 with explicit constant 2q, uniform in the cutoff, including t = 0. -/
theorem tikhonovVariance_variation (q : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    BoundedVariationOn (tikhonovVariance q r t) (Set.Ici 0) ∧
    (eVariationOn (tikhonovVariance q r t) (Set.Ici 0)).toReal ≤ 2 * q / r := by
  obtain ⟨ha, ha'⟩ := cutoffGain_monotone q hr t
  obtain ⟨hb, hb'⟩ := tikhonovQuotient_antitone q hr
  have h := variation_monotone_mul_antitone (by positivity : 0 ≤ (q : ℝ) / r) ha hb ha' hb'
  have he : Set.EqOn (tikhonovVariance q r t)
      (fun x => cutoffGain q r t x * tikhonovQuotient q r x) (Set.Ici 0) :=
    fun _ hx => tikhonovVariance_factorization q hr t hx
  rw [← eVariationOn.congr he, ← mul_div_assoc] at h
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h,
    ENNReal.toReal_le_of_le_ofReal (by positivity) h⟩

/-- Pair the k-th and (q-k)-th powers. Their normalized sum is one minus a
nonincreasing quantity. -/
private theorem normalized_pair_mono (q k : ℕ) (hk : k ≤ q) :
    MonotoneOn (fun z : ℝ => (z^k + z^(q-k)) / (1 + z^q)) (Set.Icc 0 1) := by
  have he (z : ℝ) (hz : 0 ≤ z) : (z^k + z^(q-k)) / (1 + z^q) =
      1 - (1 - z^k) * (1 - z^(q-k)) / (1 + z^q) := by
    have hp : z^k * z^(q-k) = z^q := by rw [← pow_add, Nat.add_sub_of_le hk]
    have hd : 0 < 1 + z^q := by positivity
    field_simp
    nlinarith only [hp]
  intro u hu v hv huv
  dsimp only
  rw [he u hu.1, he v hv.1]
  have h₀ (k : ℕ) := sub_nonneg.mpr (pow_le_one₀ hu.1 hu.2 (n := k))
  have h₁ (k : ℕ) := sub_nonneg.mpr (pow_le_one₀ hv.1 hv.2 (n := k))
  have hm (k : ℕ) := pow_le_pow_left₀ hu.1 huv k
  apply sub_le_sub_left
  exact div_le_div₀ (mul_nonneg (h₀ k) (h₀ _))
    (mul_le_mul (sub_le_sub_left (hm k) _) (sub_le_sub_left (hm _) _) (h₁ _) (h₀ _))
    (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hu.1 _)) (add_le_add le_rfl (hm q))

/-- Including the constant term makes the finite sum symmetric. Removing it
subtracts 1/(1+z^q), which is itself nonincreasing in z. -/
private theorem normalized_geometric_mono (q : ℕ) :
    MonotoneOn (fun z : ℝ => (∑ k ∈ Finset.range q, z^(k+1)) / (1 + z^q))
      (Set.Icc 0 1) := by
  have hp (z : ℝ) :
      (∑ k ∈ Finset.range (q+1), (z^k + z^(q-k)) / (1 + z^q)) =
      2 * (((∑ k ∈ Finset.range q, z^(k+1)) / (1 + z^q)) + 1 / (1 + z^q)) := by
    have he : (∑ k ∈ Finset.range (q+1), z^(q-k)) =
        ∑ k ∈ Finset.range (q+1), z^k := by
      simpa only [Nat.add_sub_cancel] using
        Finset.sum_range_reflect (fun k => z^k) (q+1)
    rw [← Finset.sum_div, Finset.sum_add_distrib, he, Finset.sum_range_succ', pow_zero]
    ring
  intro u hu v hv huv
  have hstep := Finset.sum_le_sum (s := Finset.range (q+1)) (fun k hk =>
    normalized_pair_mono q k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hu hv huv)
  rw [hp u, hp v] at hstep
  have hdec : 1 / (1 + v^q) ≤ 1 / (1 + u^q) :=
    div_le_div_of_nonneg_left zero_le_one (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hu.1 q))
      (add_le_add le_rfl (pow_le_pow_left₀ hu.1 huv q))
  linarith only [hstep, hdec]

/-- The normalized quotient is nonincreasing from q/(2r). -/
theorem normalizedQuotient_antitone (q : ℕ) {r : ℝ} (hr : 0 < r) :
    let b := fun x => tikhonovQuotient q r x / (1 + (r / (x+r))^q)
    AntitoneOn b (Set.Ici 0) ∧ ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ b x ∧ b x ≤ q / r / 2 := by
  intro b
  let z := fun x => r / (x+r)
  have hmem (x : ℝ) (hx : 0 ≤ x) : z x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr.le (by positivity), div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have he (x : ℝ) : b x = ((∑ k ∈ Finset.range q, z x ^ (k+1)) / (1 + (z x)^q)) / r := by
    simp_rw [pow_succ]
    rw [← Finset.sum_mul]
    unfold b z tikhonovQuotient
    symm
    rw [div_eq_iff hr.ne']
    ring
  have hb : AntitoneOn b (Set.Ici 0) := by
    intro x hx y hy hxy
    change 0 ≤ x at hx
    have hz : z y ≤ z x := div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    rw [he x, he y]
    exact div_le_div_of_nonneg_right (normalized_geometric_mono q (hmem y hy) (hmem x hx) hz) hr.le
  refine ⟨hb, ?_⟩
  intro x hx
  have hzero : b 0 = q / r / 2 := by
    simp [b, tikhonovQuotient_zero q hr, hr.ne', one_add_one_eq_two]
  refine ⟨?_, (hb (Set.mem_Ici.mpr le_rfl) hx (Set.mem_Ici.mp hx)).trans_eq hzero⟩
  exact div_nonneg ((tikhonovQuotient_antitone q hr).2 x hx).1
    (add_nonneg zero_le_one (pow_nonneg (hmem x hx).1 q))

/-- Pairing powers in the quotient halves the variation bound. The new gain uses
2q iterations and absorbs the factor 1 + (r/(x+r))^q. -/
theorem tikhonovVariance_variation_le (q : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    BoundedVariationOn (tikhonovVariance q r t) (Set.Ici 0) ∧
    (eVariationOn (tikhonovVariance q r t) (Set.Ici 0)).toReal ≤ q / r := by
  let b := fun x => tikhonovQuotient q r x / (1 + (r / (x+r))^q)
  obtain ⟨ha, ha'⟩ := cutoffGain_monotone (q * 2) hr t
  obtain ⟨hb, hb'⟩ := normalizedQuotient_antitone q hr
  have h := variation_monotone_mul_antitone (by positivity : 0 ≤ (q : ℝ) / r / 2) ha hb ha' hb'
  have he : Set.EqOn (tikhonovVariance q r t)
      (fun x => cutoffGain (q * 2) r t x * b x) (Set.Ici 0) := by
    intro x hx
    change 0 ≤ x at hx
    have hp : 0 < 1 + (r / (x+r))^q := by positivity
    dsimp only [b]
    rw [tikhonovVariance_factorization q hr t hx, cutoffGain, cutoffGain]
    split
    · unfold iteratedTikhonovResponse
      rw [pow_mul]
      field_simp
      ring
    · simp
  rw [← eVariationOn.congr he, show 2 * ((q : ℝ) / r / 2) = q / r by ring] at h
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h,
    ENNReal.toReal_le_of_le_ofReal (by positivity) h⟩

/-- Combining E.8 and E.9 for any pair of positive semidefinite matrices, including
a threshold that coincides with a repeated eigenvalue of either matrix. -/
theorem tikhonovVariance_rank_trace {p : ℕ} {A B : Covariance p}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (q : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |(cfc (tikhonovVariance q r t) A).trace - (cfc (tikhonovVariance q r t) B).trace| ≤
      (A - B).rank * ((q : ℝ) / r) := by
  obtain ⟨hg, htv⟩ := tikhonovVariance_variation_le q hr t
  exact (rank_trace_inequality hA hB hg).trans
    (mul_le_mul_of_nonneg_left htv (Nat.cast_nonneg _))

end Papers.arxiv_2612_42617
