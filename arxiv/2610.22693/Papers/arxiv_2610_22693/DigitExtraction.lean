/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Gadgets
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Digit extraction (arXiv:2610.22693v1, Proposition 4.2)

A one-hidden-layer network reads the first `n` base-`ζ` digits (from the reduced alphabet
`{0, …, ζ - 2}`) of a stored number together with the remainder.

## Differences from the paper's proof

The interpolant uses the intervals `I_b` of all words `b ∈ {0, …, ζ - 1}^n` (knots `m ζ^{-n}` and
`m ζ^{-n} + (ζ - 1) ζ^{-n-1}` for `m < ζ^n`), not only those over the reduced alphabet.
Consecutive intervals are then separated by gaps of exactly `ζ^{-n-1}`, so the estimate for
lexicographic successors is not needed, and there are exactly `2 ζ^n` pieces. The last gap
interpolates down to `0` at `1` instead of a constant extension. Digit jumps are bounded by `ζ`
instead of `ζ - 2`, which still gives slopes at most `ζ^{n+2}`.
-/


public section

noncomputable section

namespace Papers.arxiv_2610_22693

/-- The number `∑_{k ≥ 1} b_k ζ^{-k}` with base-`ζ` digits `b₁, b₂, …`. -/
@[expose] def digitValue (ζ : ℕ) (b : ℕ → ℕ) : ℝ :=
  ∑' k : ℕ, (b (k + 1) : ℝ) / (ζ : ℝ) ^ (k + 1)

/-! ### Auxiliary lemmas -/

private def rampSeg (T : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  min (max (x - T j) 0) (T (j + 1) - T j)

private lemma rampSeg_of_lt {T : ℕ → ℝ} (hT : StrictMono T) {j J : ℕ} (hj : j < J) {x : ℝ}
    (hx : T J ≤ x) : rampSeg T j x = T (j + 1) - T j := by
  have h1 : T (j + 1) ≤ T J := hT.monotone (by omega)
  have h2 : T j < T (j + 1) := hT (by omega)
  unfold rampSeg
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]

private lemma rampSeg_of_gt {T : ℕ → ℝ} (hT : StrictMono T) {j J : ℕ} (hj : J < j) {x : ℝ}
    (hx : x ≤ T (J + 1)) : rampSeg T j x = 0 := by
  have h1 : T (J + 1) ≤ T j := hT.monotone (by omega)
  have h2 : T j < T (j + 1) := hT (by omega)
  unfold rampSeg
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

private lemma rampSeg_self {T : ℕ → ℝ} (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (T j) (T (j + 1))) : rampSeg T j x = x - T j := by
  unfold rampSeg
  rw [max_eq_left (by linarith [hx.1]), min_eq_left (by linarith [hx.2])]

private lemma rampSum_eq {d' M : ℕ} {T : ℕ → ℝ} (hT : StrictMono T) (V : ℕ → Fin d' → ℝ)
    {J : ℕ} (hJ : J ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (T J) (T (J + 1))) :
    ∑ j ∈ Finset.range (M + 1), rampSeg T j x • ((T (j + 1) - T j)⁻¹ • (V (j + 1) - V j)) =
      V J - V 0 + (x - T J) • ((T (J + 1) - T J)⁻¹ • (V (J + 1) - V J)) := by
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : J ≤ M + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : J < M + 1)]
  have hlow : ∀ j ∈ Finset.range J,
      rampSeg T j x • ((T (j + 1) - T j)⁻¹ • (V (j + 1) - V j)) = V (j + 1) - V j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [rampSeg_of_lt hT hj hx.1, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 (hT (by omega)).ne'),
      one_smul]
  have hhigh : ∀ j ∈ Finset.Ico (J + 1) (M + 1),
      rampSeg T j x • ((T (j + 1) - T j)⁻¹ • (V (j + 1) - V j)) = 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [rampSeg_of_gt hT (by omega : J < j) hx.2, zero_smul]
  rw [Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh, Finset.sum_range_sub,
    rampSeg_self J hx, Finset.sum_const_zero, add_zero]

/-- ℕ-indexed form of Lemma A.3 with interpolated values. -/
private lemma exists_fnnClass_interp {M d' : ℕ} {A : ℝ} (hA : 1 ≤ A) (T : ℕ → ℝ)
    (hT : StrictMono T) (hT0 : T 0 = 0) (hT1 : T (M + 1) = 1) (V : ℕ → Fin d' → ℝ)
    (hV0 : V 0 = 0)
    (hslope : ∀ j ≤ M, ∀ i, |V (j + 1) i - V j i| ≤ A * (T (j + 1) - T j)) :
    ∃ φ ∈ fnnClass 1 d' (M + 1) 1 (2 * A), ∀ j ≤ M, ∀ x ∈ Set.Icc (T j) (T (j + 1)),
      φ (fun _ ↦ x) = V j + ((x - T j) / (T (j + 1) - T j)) • (V (j + 1) - V j) := by
  set a : ℕ → Fin d' → ℝ := fun j ↦ (T (j + 1) - T j)⁻¹ • (V (j + 1) - V j) with ha
  set h : ℝ → Fin d' → ℝ := fun x ↦ ∑ j ∈ Finset.range (M + 1), rampSeg T j x • a j with hh
  have hform : ∀ J ≤ M, ∀ x ∈ Set.Icc (T J) (T (J + 1)), h x = V J + (x - T J) • a J := by
    intro J hJ x hx
    rw [hh, ha]
    dsimp only
    rw [rampSum_eq hT V hJ hx, hV0, sub_zero]
  have hT01 : T 0 < T 1 := hT (by omega)
  obtain ⟨φ, hφ, hφeq⟩ := exists_fnnClass_cpwl (M := M) (d' := d') hA (fun j ↦ T j)
    (fun x y hxy ↦ hT (Fin.lt_def.1 hxy)) (by simpa using hT0) (by simpa using hT1) h
    (by
      intro i
      rw [hform 0 (Nat.zero_le _) 0 ⟨by rw [hT0], by linarith⟩, hV0, hT0]
      simp only [sub_self, zero_smul, Pi.add_apply, Pi.zero_apply, add_zero, abs_zero]; linarith)
    (by
      intro j
      refine ⟨a j, ?_, ?_⟩
      · intro i
        have hpos : 0 < T (j + 1) - T j := sub_pos.2 (hT (by omega))
        have := hslope j (by omega) i
        simp only [ha, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_inv,
          abs_of_pos hpos]
        rw [inv_mul_le_iff₀ hpos]
        linarith
      · intro x hx y hy
        simp only [Fin.val_succ, Fin.val_castSucc] at hx hy
        rw [hform j (by omega) x hx, hform j (by omega) y hy]
        module)
  refine ⟨φ, hφ, fun j hj x hx ↦ ?_⟩
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · rw [← hT0]; exact le_trans (hT.monotone (Nat.zero_le j)) hx.1
    · rw [← hT1]; exact le_trans hx.2 (hT.monotone (by omega))
  rw [hφeq x hx01, hform j hj x hx, ha]
  dsimp only
  rw [smul_smul, div_eq_mul_inv]


/-- Prefix value `∑_{j ≤ k} b_j ζ^{k-j}`. -/
private def prefVal (ζ : ℕ) (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefVal ζ b k * ζ + b (k + 1)

private lemma prefVal_lt {ζ : ℕ} {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ k → b k < ζ) (k : ℕ) :
    prefVal ζ b k < ζ ^ k := by
  induction k with
  | zero => simp [prefVal]
  | succ k ih =>
    have h1 := hb (k + 1) (by omega)
    simp only [prefVal, pow_succ]
    have : prefVal ζ b k * ζ + ζ ≤ ζ ^ k * ζ := by nlinarith
    omega

private lemma prefVal_div {ζ : ℕ} {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ k → b k < ζ) {j k : ℕ}
    (hjk : j ≤ k) : prefVal ζ b k / ζ ^ (k - j) = prefVal ζ b j := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    have h1 := hb (k + 1) (by omega)
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul]
    have hz : 0 < ζ := by omega
    simp only [prefVal]
    rw [mul_comm _ ζ, Nat.mul_add_div hz, Nat.div_eq_of_lt h1, add_zero, ih]

private lemma prefVal_digit {ζ : ℕ} {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ k → b k < ζ) {n i : ℕ}
    (hi : i < n) : prefVal ζ b n / ζ ^ (n - (i + 1)) % ζ = b (i + 1) := by
  rw [prefVal_div hb (by omega : i + 1 ≤ n)]
  simp only [prefVal]
  rw [mul_comm _ ζ, Nat.mul_add_mod, Nat.mod_eq_of_lt (hb (i + 1) (by omega))]

private lemma prefVal_real {ζ : ℕ} (hζ : 0 < ζ) (b : ℕ → ℕ) (k : ℕ) :
    (prefVal ζ b k : ℝ) / (ζ : ℝ) ^ k =
      ∑ j ∈ Finset.range k, (b (j + 1) : ℝ) / (ζ : ℝ) ^ (j + 1) := by
  have hζ' : (0 : ℝ) < ζ := by exact_mod_cast hζ
  induction k with
  | zero => simp [prefVal]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [prefVal]
    push_cast
    field_simp
    ring

private lemma digitValue_summable {ζ : ℕ} (hζ : 3 ≤ ζ) {c : ℕ → ℕ}
    (hc : ∀ k, 1 ≤ k → c k ≤ ζ - 2) :
    Summable (fun k : ℕ ↦ (c (k + 1) : ℝ) / (ζ : ℝ) ^ (k + 1)) ∧
      (∀ k, (c (k + 1) : ℝ) / (ζ : ℝ) ^ (k + 1) ≤ ((ζ : ℝ) - 2) / ζ * (1 / (ζ : ℝ)) ^ k) := by
  have hζ' : (3 : ℝ) ≤ ζ := by exact_mod_cast hζ
  have hbd : ∀ k, (c (k + 1) : ℝ) / (ζ : ℝ) ^ (k + 1) ≤ ((ζ : ℝ) - 2) / ζ * (1 / (ζ : ℝ)) ^ k := by
    intro k
    have h1 : c (k + 1) + 2 ≤ ζ := by have := hc (k + 1) (by omega); omega
    have h2 : (c (k + 1) : ℝ) + 2 ≤ ζ := by exact_mod_cast h1
    rw [one_div_pow, pow_succ', div_mul_div_comm, mul_one, div_le_div_iff_of_pos_right
      (by positivity)]
    linarith
  refine ⟨Summable.of_nonneg_of_le (fun k ↦ by positivity) hbd ?_, hbd⟩
  exact (summable_geometric_of_lt_one (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)).mul_left _

private lemma digitValue_bound {ζ : ℕ} (hζ : 3 ≤ ζ) {c : ℕ → ℕ}
    (hc : ∀ k, 1 ≤ k → c k ≤ ζ - 2) :
    0 ≤ digitValue ζ c ∧ digitValue ζ c ≤ ((ζ : ℝ) - 1) / ζ := by
  have hζ' : (3 : ℝ) ≤ ζ := by exact_mod_cast hζ
  obtain ⟨hs, hbd⟩ := digitValue_summable hζ hc
  refine ⟨tsum_nonneg fun k ↦ by positivity, ?_⟩
  have hlt : 1 / (ζ : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hg := (summable_geometric_of_lt_one (by positivity) hlt).mul_left (((ζ : ℝ) - 2) / ζ)
  calc digitValue ζ c ≤ ∑' k : ℕ, ((ζ : ℝ) - 2) / ζ * (1 / (ζ : ℝ)) ^ k :=
        hs.tsum_le_tsum hbd hg
    _ = ((ζ : ℝ) - 2) / ζ * (1 - 1 / (ζ : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt]
    _ ≤ ((ζ : ℝ) - 1) / ζ := by
        have : (1 : ℝ) - 1 / (ζ : ℝ) = ((ζ : ℝ) - 1) / ζ := by field_simp
        rw [this, inv_div, div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith

private lemma digitValue_split {ζ : ℕ} (hζ : 3 ≤ ζ) {b : ℕ → ℕ}
    (hb : ∀ k, 1 ≤ k → b k ≤ ζ - 2) (n : ℕ) :
    digitValue ζ b = (prefVal ζ b n : ℝ) / (ζ : ℝ) ^ n +
      digitValue ζ (fun k ↦ b (n + k)) / (ζ : ℝ) ^ n := by
  have hζ' : (0 : ℝ) < ζ := by
    have : (3 : ℝ) ≤ ζ := by exact_mod_cast hζ
    linarith
  obtain ⟨hs, -⟩ := digitValue_summable hζ hb
  unfold digitValue
  rw [← hs.sum_add_tsum_nat_add n, prefVal_real (by omega), ← tsum_div_const]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [show k + n + 1 = n + (k + 1) by ring, pow_add]
  field_simp


/-- Knots `T_{2m} = m ζ^{-n}` and `T_{2m+1} = m ζ^{-n} + (ζ - 1) ζ^{-n-1}`. -/
private def knotT (ζ n : ℕ) (j : ℕ) : ℝ :=
  ((j / 2 : ℕ) : ℝ) / (ζ : ℝ) ^ n + ((j % 2 : ℕ) : ℝ) * (((ζ : ℝ) - 1) / (ζ * (ζ : ℝ) ^ n))

/-- Knot values: the `n` base-`ζ` digits of `m = ⌊j / 2⌋` and the remainder coordinate. -/
private def knotV (ζ n : ℕ) (j : ℕ) : Fin (n + 1) → ℝ := fun i ↦
  if (i : ℕ) < n then ((j / 2 / ζ ^ (n - ((i : ℕ) + 1)) % ζ : ℕ) : ℝ)
  else ((j % 2 : ℕ) : ℝ) * (((ζ : ℝ) - 1) / ζ)

private lemma knotT_even (ζ n m : ℕ) : knotT ζ n (2 * m) = (m : ℝ) / (ζ : ℝ) ^ n := by
  simp [knotT]

private lemma knotT_odd (ζ n m : ℕ) :
    knotT ζ n (2 * m + 1) = (m : ℝ) / (ζ : ℝ) ^ n + ((ζ : ℝ) - 1) / (ζ * (ζ : ℝ) ^ n) := by
  simp [knotT, show (2 * m + 1) / 2 = m by omega, Nat.add_mod]

private lemma knotV_even (ζ n m : ℕ) (i : Fin (n + 1)) :
    knotV ζ n (2 * m) i =
      if (i : ℕ) < n then ((m / ζ ^ (n - ((i : ℕ) + 1)) % ζ : ℕ) : ℝ) else 0 := by
  simp [knotV]

private lemma knotV_odd (ζ n m : ℕ) (i : Fin (n + 1)) :
    knotV ζ n (2 * m + 1) i =
      if (i : ℕ) < n then ((m / ζ ^ (n - ((i : ℕ) + 1)) % ζ : ℕ) : ℝ)
      else ((ζ : ℝ) - 1) / ζ := by
  simp [knotV, show (2 * m + 1) / 2 = m by omega, Nat.add_mod]

private lemma knotT_strictMono {ζ : ℕ} (hζ : 3 ≤ ζ) (n : ℕ) : StrictMono (knotT ζ n) := by
  have hζ' : (3 : ℝ) ≤ ζ := by exact_mod_cast hζ
  have hq : (0 : ℝ) < (ζ : ℝ) ^ n := by positivity
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [knotT_even, knotT_odd]
    have : 0 < ((ζ : ℝ) - 1) / (ζ * (ζ : ℝ) ^ n) := div_pos (by linarith) (by positivity)
    linarith
  · rw [knotT_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, knotT_even]
    push_cast
    rw [div_add_div _ _ hq.ne' (by positivity), div_lt_div_iff₀ (by positivity) hq]
    nlinarith

private lemma knotV_slope {ζ : ℕ} (hζ : 3 ≤ ζ) (n j : ℕ) (i : Fin (n + 1)) :
    |knotV ζ n (j + 1) i - knotV ζ n j i| ≤
      (ζ : ℝ) ^ (n + 2) * (knotT ζ n (j + 1) - knotT ζ n j) := by
  have hζ' : (3 : ℝ) ≤ ζ := by exact_mod_cast hζ
  have hq : (0 : ℝ) < (ζ : ℝ) ^ n := by positivity
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [knotT_even, knotT_odd, knotV_even, knotV_odd]
    have hR : (ζ : ℝ) ^ (n + 2) *
        ((m : ℝ) / (ζ : ℝ) ^ n + ((ζ : ℝ) - 1) / (ζ * (ζ : ℝ) ^ n) - (m : ℝ) / (ζ : ℝ) ^ n) =
        ζ * ((ζ : ℝ) - 1) := by
      field_simp
      ring
    rw [hR]
    split_ifs
    · simp only [sub_self, abs_zero, ge_iff_le]; nlinarith
    · rw [sub_zero, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
        div_le_iff₀ (by linarith)]
      have h1 : (0 : ℝ) ≤ ζ - 1 := by linarith
      have h2 : (1 : ℝ) ≤ ζ * ζ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 h1]
  · rw [knotT_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, knotT_even, knotV_even, knotV_odd]
    have hR : (ζ : ℝ) ^ (n + 2) * (((m + 1 : ℕ) : ℝ) / (ζ : ℝ) ^ n -
        ((m : ℝ) / (ζ : ℝ) ^ n + ((ζ : ℝ) - 1) / (ζ * (ζ : ℝ) ^ n))) = ζ := by
      push_cast
      field_simp
      ring
    rw [hR]
    split_ifs
    · have hz : 0 < ζ := by omega
      have h1 := Nat.mod_lt ((m + 1) / ζ ^ (n - (↑i + 1))) hz
      have h2 := Nat.mod_lt (m / ζ ^ (n - (↑i + 1))) hz
      rw [abs_sub_le_iff]
      constructor
      · have : (((m + 1) / ζ ^ (n - (↑i + 1)) % ζ : ℕ) : ℝ) ≤ ζ := by exact_mod_cast h1.le
        have : (0 : ℝ) ≤ ((m / ζ ^ (n - (↑i + 1)) % ζ : ℕ) : ℝ) := by positivity
        linarith
      · have : ((m / ζ ^ (n - (↑i + 1)) % ζ : ℕ) : ℝ) ≤ ζ := by exact_mod_cast h2.le
        have : (0 : ℝ) ≤ (((m + 1) / ζ ^ (n - (↑i + 1)) % ζ : ℕ) : ℝ) := by positivity
        linarith
    · rw [zero_sub, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
        div_le_iff₀ (by linarith)]
      nlinarith

/-- Proposition 4.2 (digit extraction): for `ζ ≥ 3` and `n ≥ 1` there is
`φ ∈ 𝓕_{1,n+1}(2ζⁿ, 1, 2ζ^{n+2})` with
`φ(∑ₖ b_k ζ^{-k}) = (b₁, …, b_n, ∑ₖ b_{n+k} ζ^{-k})` for all digits `b_k ∈ {0, …, ζ - 2}`. -/
theorem digitExtraction {ζ n : ℕ} (hζ : 3 ≤ ζ) (hn : 1 ≤ n) :
    ∃ φ ∈ fnnClass 1 (n + 1) (2 * ζ ^ n) 1 ((2 * ζ ^ (n + 2) : ℕ) : ℝ),
      ∀ b : ℕ → ℕ, (∀ k, 1 ≤ k → b k ≤ ζ - 2) → ∀ i : Fin (n + 1),
        φ (fun _ ↦ digitValue ζ b) i =
          if (i : ℕ) < n then (b ((i : ℕ) + 1) : ℝ) else digitValue ζ (fun k ↦ b (n + k)) := by
  have hζ' : (3 : ℝ) ≤ ζ := by exact_mod_cast hζ
  have hq : (0 : ℝ) < (ζ : ℝ) ^ n := by positivity
  have hpow : 1 ≤ ζ ^ n := Nat.one_le_pow _ _ (by omega)
  have hM : 2 * ζ ^ n - 1 + 1 = 2 * ζ ^ n := by omega
  obtain ⟨φ, hφ, hφeq⟩ := exists_fnnClass_interp (M := 2 * ζ ^ n - 1) (d' := n + 1)
    (A := (ζ : ℝ) ^ (n + 2)) (one_le_pow₀ (by linarith)) (knotT ζ n)
    (knotT_strictMono hζ n) (by simp [knotT])
    (by rw [hM, knotT_even]; push_cast; exact div_self hq.ne')
    (knotV ζ n) (by funext i; simp [knotV])
    (fun j _ i ↦ knotV_slope hζ n j i)
  rw [hM] at hφ
  refine ⟨φ, by push_cast; exact hφ, fun b hb i ↦ ?_⟩
  have hb' : ∀ k, 1 ≤ k → b k < ζ := fun k hk ↦ by have := hb k hk; omega
  set m := prefVal ζ b n with hm
  have hmlt : m < ζ ^ n := prefVal_lt hb' n
  obtain ⟨hr0, hr1⟩ := digitValue_bound hζ (c := fun k ↦ b (n + k))
    (fun k hk ↦ hb (n + k) (by omega))
  set r := digitValue ζ (fun k ↦ b (n + k)) with hr
  have hsplit := digitValue_split hζ hb n
  rw [← hm, ← hr] at hsplit
  have hmem : digitValue ζ b ∈ Set.Icc (knotT ζ n (2 * m)) (knotT ζ n (2 * m + 1)) := by
    rw [knotT_even, knotT_odd, hsplit]
    constructor
    · have : 0 ≤ r / (ζ : ℝ) ^ n := by positivity
      linarith
    · have : r / (ζ : ℝ) ^ n ≤ ((ζ : ℝ) - 1) / (ζ * (ζ : ℝ) ^ n) := by
        rw [div_le_div_iff₀ hq (by positivity)]
        rw [le_div_iff₀ (by linarith)] at hr1
        nlinarith
      linarith
  rw [hφeq (2 * m) (by omega) _ hmem]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [knotV_even, knotV_odd, knotT_even, knotT_odd]
  split_ifs with hi
  · rw [sub_self, mul_zero, add_zero, hm, prefVal_digit hb' hi]
  · have hne : (ζ : ℝ) - 1 ≠ 0 := by linarith
    rw [hsplit, add_sub_cancel_left, add_sub_cancel_left, sub_zero, zero_add]
    field_simp


end Papers.arxiv_2610_22693
