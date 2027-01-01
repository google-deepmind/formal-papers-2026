/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.MixedFacetIdentity
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

@[expose] public section BinaryPolynomial

noncomputable section

/-! The literal binomially normalized binary polynomial and its unique
coefficient sequence. Only the entries from zero through the degree occur. -/

open Set MeasureTheory Polynomial
open scoped Pointwise BigOperators

namespace VolumePolynomials.BinarySimplex

/-- Binary homogeneous form in the binomially normalized coefficient convention. -/
def value (d : ℕ) (a : ℕ → ℝ) (t s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * a i * t ^ (d - i) * s ^ i

/-- Volume of the two-body Minkowski sum agrees with the
binary form for all nonnegative weights. -/
def Realizes (d : ℕ) (a : ℕ → ℝ) (K L : Body d) : Prop :=
  ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → bodyVolume (t • K + s • L) = value d a t s

/-- Univariate specialization of the normalized binary form at first weight one. -/
def univariate (d : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i ((d.choose i : ℝ) * a i)

theorem eval_univariate (d : ℕ) (a : ℕ → ℝ) (s : ℝ) :
    (univariate d a).eval s = value d a 1 s := by
  simp only [univariate, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    value, one_pow, mul_one]

theorem coeff_univariate {d i : ℕ} (a : ℕ → ℝ) (hi : i ≤ d) :
    (univariate d a).coeff i = (d.choose i : ℝ) * a i := by
  simp [univariate, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.mem_range.mpr (show i < d + 1 by omega)]

theorem sequence_eq_of_value_eq {d : ℕ} {a b : ℕ → ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → value d a 1 s = value d b 1 s) :
    ∀ i ≤ d, a i = b i := by
  have hp : univariate d a = univariate d b := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ici_infinite (0 : ℝ)).mono
    intro s hs
    simpa only [Set.mem_ofPred_eq, eval_univariate] using h s hs
  intro i hi
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff i) hp
  rw [coeff_univariate a hi, coeff_univariate b hi] at hc
  have hchoose : (d.choose i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hi).ne'
  exact mul_left_cancel₀ hchoose hc

theorem Realizes.unique {d : ℕ} {a b : ℕ → ℝ} {K L : Body d}
    (ha : Realizes d a K L) (hb : Realizes d b K L) : ∀ i ≤ d, a i = b i :=
  sequence_eq_of_value_eq (fun s hs => (ha 1 s zero_le_one hs).symm.trans (hb 1 s zero_le_one hs))

end VolumePolynomials.BinarySimplex

end
end BinaryPolynomial

@[expose] public section BinarySequences

/-!
# The coefficient inequalities in the binary realization theorem

The separated-index inequalities of Theorem 2.3 are equivalent to
nonnegative adjacent log-concavity with no internal zeros. The proof
treats vanishing coefficients before taking successive ratios.
-/

namespace VolumePolynomials.BinarySequences

/-- Nonnegative binary data satisfying all two-index log-concavity inequalities. -/
def Criterion (d : ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ i ≤ d, 0 ≤ a i) ∧
    ∀ i j : ℕ, 1 ≤ i → i ≤ j → j < d → a (i - 1) * a (j + 1) ≤ a i * a j

/-- Every index between two strictly positive entries is strictly positive. -/
def NoInternalZeros (d : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ d → 0 < a i → 0 < a k → 0 < a j

theorem Criterion.adjacent {d : ℕ} {a : ℕ → ℝ} (h : Criterion d a)
    {i : ℕ} (hi : 1 ≤ i) (hid : i < d) :
    a (i - 1) * a (i + 1) ≤ a i ^ 2 := by
  simpa only [pow_two] using h.2 i i hi le_rfl hid

/-- A zero to the left of a positive coefficient forces every earlier
coefficient to vanish. This uses the separated-index inequalities. -/
theorem Criterion.zero_propagates_left {d : ℕ} {a : ℕ → ℝ}
    (h : Criterion d a) {r : ℕ} (hrd : r ≤ d) (hr : 0 < a r) :
    ∀ i : ℕ, i < r → a i = 0 → ∀ l ≤ i, a l = 0 := by
  intro i
  induction i with
  | zero =>
      intro _ hi l hl
      have hl0 : l = 0 := by omega
      simpa only [hl0] using hi
  | succ i ih =>
      intro hir hi l hl
      by_cases heq : l = i + 1
      · simpa only [heq] using hi
      · have hpred : a i = 0 := by
          have hineq := h.2 (i + 1) (r - 1) (by omega) (by omega) (by omega)
          have hrid : r - 1 + 1 = r := by omega
          simp only [Nat.add_sub_cancel, hrid, hi, zero_mul] at hineq
          have hnonneg := h.1 i (by omega)
          have hle : a i ≤ 0 := nonpos_of_mul_nonpos_left hineq hr
          exact le_antisymm hle hnonneg
        exact ih (by omega) hpred l (by omega)

theorem Criterion.noInternalZeros {d : ℕ} {a : ℕ → ℝ} (h : Criterion d a) :
    NoInternalZeros d a := by
  intro i j k hij hjk hkd hi hk
  by_contra hj
  have hj0 : a j = 0 := le_antisymm (le_of_not_gt hj) (h.1 j (hjk.trans hkd))
  have hjlt : j < k := by
    apply lt_of_le_of_ne hjk
    intro heq
    subst j
    exact hk.ne' hj0
  have hi0 := h.zero_propagates_left hkd hk j hjlt hj0 i hij
  exact hi.ne' hi0

theorem adjacent_ratio_le {a : ℕ → ℝ} {i : ℕ}
    (ha : 0 < a i) (hb : 0 < a (i + 1))
    (hlog : a i * a (i + 2) ≤ a (i + 1) ^ 2) :
    a (i + 2) / a (i + 1) ≤ a (i + 1) / a i := by
  apply (div_le_div_iff₀ hb ha).mpr
  simpa only [pow_two, mul_comm] using hlog

/-- Adjacent log-concavity orders every pair of successive ratios inside a
positive interval. -/
theorem ratios_antitone_on_interval {a : ℕ → ℝ} {l r : ℕ}
    (hpos : ∀ i : ℕ, l ≤ i → i ≤ r → 0 < a i)
    (hlog : ∀ i : ℕ, l < i → i < r → a (i - 1) * a (i + 1) ≤ a i ^ 2) :
    ∀ i j : ℕ, l ≤ i → i ≤ j → j < r →
      a (j + 1) / a j ≤ a (i + 1) / a i := by
  intro i j hli hij hjr
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
      have hstep : a (j + 2) / a (j + 1) ≤ a (j + 1) / a j := by
        apply adjacent_ratio_le (hpos j (hli.trans hij) (by omega))
          (hpos (j + 1) (by omega) (by omega))
        simpa only [Nat.add_sub_cancel] using hlog (j + 1) (by omega) (by omega)
      exact hstep.trans (ih (by omega))

theorem criterion_iff {d : ℕ} {a : ℕ → ℝ} :
    Criterion d a ↔
      (∀ i ≤ d, 0 ≤ a i) ∧
      (∀ i : ℕ, 1 ≤ i → i < d → a (i - 1) * a (i + 1) ≤ a i ^ 2) ∧
      NoInternalZeros d a := by
  constructor
  · intro h
    exact ⟨h.1, fun _ hi hid => h.adjacent hi hid, h.noInternalZeros⟩
  · rintro ⟨hn, hlog, hnozero⟩
    refine ⟨hn, ?_⟩
    intro i j hi hij hjd
    by_cases hleft : a (i - 1) = 0
    · rw [hleft, zero_mul]
      exact mul_nonneg (hn i (by omega)) (hn j (by omega))
    by_cases hright : a (j + 1) = 0
    · rw [hright, mul_zero]
      exact mul_nonneg (hn i (by omega)) (hn j (by omega))
    have hleftpos : 0 < a (i - 1) :=
      lt_of_le_of_ne (hn (i - 1) (by omega)) (Ne.symm hleft)
    have hrightpos : 0 < a (j + 1) :=
      lt_of_le_of_ne (hn (j + 1) (by omega)) (Ne.symm hright)
    have hpos : ∀ k : ℕ, i - 1 ≤ k → k ≤ j + 1 → 0 < a k :=
      fun k hik hkj => hnozero (i - 1) k (j + 1) hik hkj (by omega) hleftpos hrightpos
    have hrat := ratios_antitone_on_interval hpos
      (fun k hik hkj => hlog k (by omega) (by omega))
      (i - 1) j le_rfl (by omega) (by omega)
    have hip : i - 1 + 1 = i := by omega
    rw [hip] at hrat
    have hx := (div_le_div_iff₀ (hpos j (by omega) (by omega)) hleftpos).mp hrat
    simpa only [mul_comm] using hx

end VolumePolynomials.BinarySequences

end BinarySequences

@[expose] public section BinaryCoordinates

noncomputable section

/-! Exact equivalence between the full homogeneous coefficient vector and
the binomial normalization in Theorem 2.3. Every degree-`d` monomial occurs
once; no coordinate is discarded. -/

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials

/-- Degree-d binary multi-index with second exponent i and first exponent d−i. -/
def binaryIndex (d : ℕ) (i : Fin (d + 1)) : MultiIndex 2 d :=
  ⟨![⟨d - i.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, i], by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)⟩

/-- Equivalence between the d+1 positions and all degree-d binary multi-indices. -/
def binaryIndexEquiv (d : ℕ) : Fin (d + 1) ≃ MultiIndex 2 d where
  toFun := binaryIndex d
  invFun a := a.val 1
  left_inv i := rfl
  right_inv a := by
    apply Subtype.ext
    funext j
    fin_cases j
    · apply Fin.ext
      have h := a.property
      simp only [Fin.sum_univ_two] at h
      change d - (a.val 1).val = (a.val 0).val
      omega
    · rfl

/-- Binary coefficient sequence after division by the corresponding binomial coefficients. -/
def binaryNormalizedSequence {d : ℕ} (c : Coefficients 2 d) (i : ℕ) : ℝ :=
  if hi : i ≤ d then c (binaryIndex d ⟨i, Nat.lt_succ_of_le hi⟩) / (d.choose i : ℝ) else 0

theorem binaryNormalizedSequence_apply {d : ℕ} (c : Coefficients 2 d) (i : Fin (d + 1)) :
    binaryNormalizedSequence c i.val = c (binaryIndex d i) / (d.choose i.val : ℝ) := by
  simp only [binaryNormalizedSequence, dite_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem choose_mul_binaryNormalizedSequence {d : ℕ} (c : Coefficients 2 d)
    (i : Fin (d + 1)) :
    (d.choose i.val : ℝ) * binaryNormalizedSequence c i.val = c (binaryIndex d i) := by
  rw [binaryNormalizedSequence_apply]
  apply mul_div_cancel₀
  exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'

theorem evaluate_binary {d : ℕ} (c : Coefficients 2 d) (t : Fin 2 → ℝ) :
    evaluate c t = BinarySimplex.value d (binaryNormalizedSequence c) (t 0) (t 1) := by
  unfold evaluate BinarySimplex.value
  have heq := Fintype.sum_equiv (binaryIndexEquiv d)
    (fun i => c (binaryIndex d i) * ∏ j : Fin 2, t j ^ ((binaryIndex d i).val j : ℕ))
    (fun a => c a * ∏ j : Fin 2, t j ^ (a.val j : ℕ)) (fun _ => rfl)
  rw [← heq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← choose_mul_binaryNormalizedSequence c i]
  simp only [binaryIndex, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem realizes_binary_iff {d : ℕ} (c : Coefficients 2 d) (K : Fin 2 → Body d) :
    Realizes K c ↔ BinarySimplex.Realizes d (binaryNormalizedSequence c) (K 0) (K 1) := by
  constructor
  · intro h t s ht hs
    have hw : ∀ i : Fin 2, 0 ≤ (![t, s] : Fin 2 → ℝ) i := by
      intro i
      fin_cases i <;> assumption
    have he := h ![t, s] hw
    rw [evaluate_binary] at he
    simpa only [volumeFunction, weightedSum, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] using he.symm
  · intro h t ht
    rw [evaluate_binary]
    simpa only [volumeFunction, weightedSum, Fin.sum_univ_two] using
      (h (t 0) (t 1) (ht 0) (ht 1)).symm

theorem binary_volumeLocus_iff {d : ℕ} (c : Coefficients 2 d) :
    c ∈ VolumeLocus 2 d ↔
      ∃ A B : Body d, BinarySimplex.Realizes d (binaryNormalizedSequence c) A B := by
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K 0, K 1, (realizes_binary_iff c K).mp hK⟩
  · rintro ⟨A, B, h⟩
    exact ⟨![A, B], (realizes_binary_iff c ![A, B]).mpr h⟩

end VolumePolynomials

end
end BinaryCoordinates

@[expose] public section BinaryMixedCoefficients

noncomputable section

/-!
# Binomial coefficients and actual repeated mixed volumes

Minkowski multilinearity over the nonnegative reals expands the diagonal
volume into a sum over subsets. Permutation symmetry makes each summand
depend only on the subset cardinality, and counting the subsets supplies
the exact binomial coefficient. No normalization is postulated.
-/

open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.BinaryMixed

/-- Pattern selecting the first i slots for the second body. -/
def firstPattern (d i : ℕ) (j : Fin d) : Bool := decide (j.val < i)

/-- Set of slots selected by a Boolean pattern. -/
def patternSet {d : ℕ} (p : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter (fun j => p j = true)

/-- Number of slots selected by the pattern. -/
def patternCount {d : ℕ} (p : Fin d → Bool) : ℕ := (patternSet p).card

/-- Choose B at the selected slots and A at the other slots. -/
def patternBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (A B : ConvexBody E) (p : Fin d → Bool) (j : Fin d) : ConvexBody E :=
  if p j = true then B else A

theorem patternCount_le {d : ℕ} (p : Fin d → Bool) : patternCount p ≤ d := by
  simpa only [patternCount, patternSet, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card (Finset.filter_subset (fun j => p j = true) Finset.univ)

theorem patternCount_cons {d : ℕ} (b : Bool) (p : Fin d → Bool) :
    patternCount (Fin.cons b p) = (if b = true then 1 else 0) + patternCount p := by
  simp only [patternCount, patternSet, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem patternCount_first {d i : ℕ} (hi : i ≤ d) : patternCount (firstPattern d i) = i := by
  have hset : patternSet (firstPattern d i) = Finset.univ.filter (fun j : Fin d => j.val < i) := by
    ext j
    simp [patternSet, firstPattern]
  unfold patternCount
  rw [hset]
  rcases lt_or_eq_of_le hi with hid | heq
  · have he : Finset.univ.filter (fun j : Fin d => j.val < i) = Finset.Iio (⟨i, hid⟩ : Fin d) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      rfl
    rw [he, Fin.card_Iio]
  · subst i
    have he : Finset.univ.filter (fun j : Fin d => j.val < d) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact j.isLt
    simp only [he, Finset.card_univ, Fintype.card_fin]

section Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Mixed volume with B in the first i slots and A in all remaining slots. -/
def coefficient (d : ℕ) (A B : ConvexBody E) (i : ℕ) : ℝ :=
  mixedVolume μ (patternBody A B (firstPattern d i))

theorem mixedVolume_pattern {d : ℕ} (A B : ConvexBody E) (p : Fin d → Bool) :
    mixedVolume μ (patternBody A B p) = coefficient μ d A B (patternCount p) := by
  classical
  let S := patternSet p
  let T := patternSet (firstPattern d (patternCount p))
  have hcard : S.card = T.card := (patternCount_first (patternCount_le p)).symm
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq S T hcard
  have hmem (j : Fin d) : e j ∈ T ↔ j ∈ S := by
    rw [← he]
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨k, hk, hkj⟩
      exact e.injective hkj ▸ hk
    · intro hj
      exact ⟨j, hj, rfl⟩
  have htuple : patternBody A B p =
      fun j => patternBody A B (firstPattern d (patternCount p)) (e j) := by
    funext j
    have hiff := hmem j
    simp only [S, T, patternSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
    simp only [patternBody, hiff]
  rw [htuple, mixedVolume_reindex]
  rfl

theorem mixedVolume_piecewise {d : ℕ} (A B : ConvexBody E) (S : Finset (Fin d)) :
    mixedVolume μ (S.piecewise (fun _ => B) (fun _ => A)) = coefficient μ d A B S.card := by
  let p : Fin d → Bool := fun j => decide (j ∈ S)
  have hc : patternCount p = S.card := by
    change (patternSet p).card = S.card
    apply congrArg Finset.card
    ext j
    simp [p, patternSet]
  have ht : S.piecewise (fun _ => B) (fun _ => A) = patternBody A B p := by
    funext j
    simp [Finset.piecewise, patternBody, p]
  rw [ht, mixedVolume_pattern, hc]

theorem mixedVolume_scaled_piecewise {d : ℕ} (A B : ConvexBody E)
    (S : Finset (Fin d)) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    mixedVolume μ (S.piecewise (fun _ => s • B) (fun _ => t • A)) =
      t ^ (d - S.card) * s ^ S.card * coefficient μ d A B S.card := by
  let r : Fin d → ℝ := fun j => if j ∈ S then s else t
  have hr : ∀ j, 0 ≤ r j := by intro j; dsimp [r]; split_ifs <;> assumption
  have htuple : S.piecewise (fun _ => s • B) (fun _ => t • A) =
      fun j => r j • S.piecewise (fun _ => B) (fun _ => A) j := by
    funext j
    by_cases hj : j ∈ S <;> simp [r, Finset.piecewise, hj]
  have hprod : ∏ j, r j = s ^ S.card * t ^ (d - S.card) := by
    dsimp only [r]
    rw [Finset.prod_ite]
    have hyes : Finset.univ.filter (fun j : Fin d => j ∈ S) = S := by ext j; simp
    have hno : Finset.univ.filter (fun j : Fin d => j ∉ S) = Sᶜ := by ext j; simp
    rw [hyes, hno, Finset.prod_const, Finset.prod_const, Finset.card_compl]
    simp only [Fintype.card_fin]
  rw [htuple, mixedVolume_independent_smul μ _ r hr, hprod, mixedVolume_piecewise]
  ring

theorem binary_volume_formula {d : ℕ} (hdim : finrank ℝ E = d)
    (A B : ConvexBody E) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    μ.real ((t • A + s • B : ConvexBody E) : Set E) =
      BinarySimplex.value d (coefficient μ d A B) t s := by
  rw [← mixedVolume_diagonal μ hdim]
  have hsum : (fun _ : Fin d => t • A + s • B) =
      (fun i => (fun _ : Fin d => s • B) i + (fun _ : Fin d => t • A) i) := by
    funext i
    exact add_comm _ _
  rw [hsum, mixedVolume_add_all]
  simp_rw [mixedVolume_scaled_piecewise μ A B _ ht hs]
  rw [← Finset.powerset_univ, Finset.sum_powerset]
  have hcardSum (i : ℕ) :
      (∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin d)),
        t ^ (d - S.card) * s ^ S.card * coefficient μ d A B S.card) =
      (d.choose i : ℝ) * (t ^ (d - i) * s ^ i * coefficient μ d A B i) := by
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_powersetCard i (Finset.univ : Finset (Fin d))
        (fun j => t ^ (d - j) * s ^ j * coefficient μ d A B j))
  simp_rw [hcardSum]
  simp only [Finset.card_univ, Fintype.card_fin]
  unfold BinarySimplex.value
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coefficient_nonnegative (d : ℕ) (A B : ConvexBody E) (i : ℕ) :
    0 ≤ coefficient μ d A B i := mixedVolume_nonnegative μ _

theorem continuous_coefficient (d i : ℕ) :
    Continuous (fun p : ConvexBody E × ConvexBody E => coefficient μ d p.1 p.2 i) := by
  apply (continuous_mixedVolume μ d).comp
  apply continuous_pi
  intro j
  dsimp only [patternBody]
  split_ifs <;> first | exact continuous_fst | exact continuous_snd

end Measure

theorem realizes_mixedCoefficients (d : ℕ) (A B : Body d) :
    BinarySimplex.Realizes d (coefficient volume d A B) A B := by
  intro t s ht hs
  exact binary_volume_formula volume (by simp [Space]) A B ht hs

theorem realizing_sequence_eq {d : ℕ} {a : ℕ → ℝ} {A B : Body d}
    (h : BinarySimplex.Realizes d a A B) :
    ∀ i ≤ d, a i = coefficient volume d A B i :=
  h.unique (realizes_mixedCoefficients d A B)

end VolumePolynomials.BinaryMixed

end
end BinaryMixedCoefficients

@[expose] public section MixedVolumeOrder

noncomputable section

/-! Coordinatewise monotonicity and strict positivity from a common
contained body. All inequalities concern the previously defined, actual
dimension-matched mixed volume. -/

open Set MeasureTheory Module
open scoped BigOperators Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem mixedVolume_mono_update {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (i : Fin (n + 1))
    (A B : ConvexBody E) (hAB : A ≤ B) :
    mixedVolume μ (Function.update K i A) ≤ mixedVolume μ (Function.update K i B) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hdim
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
  let L : Fin n → ConvexBody E := fun j => K (e j.succ)
  have htuple (C : ConvexBody E) :
      (fun j => (Function.update K i C) (e j)) = Fin.cons C L := by
    funext j
    cases j using Fin.cases with
    | zero => simp [e]
    | succ j =>
        have hne : e j.succ ≠ i := by
          intro heq
          have he0 : e 0 = i := by simp [e]
          have hzero := e.injective (heq.trans he0.symm)
          exact Fin.succ_ne_zero j hzero
        simp only [Function.update_of_ne hne, Fin.cons_succ, L]
  rw [← mixedVolume_reindex μ (Function.update K i A) e,
    ← mixedVolume_reindex μ (Function.update K i B) e, htuple A, htuple B]
  exact mixedVolume_mono_first_all μ L hdim A B hAB

theorem mixedVolume_mono_all {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K L : Fin (n + 1) → ConvexBody E) (hKL : ∀ i, K i ≤ L i) :
    mixedVolume μ K ≤ mixedVolume μ L := by
  classical
  have haux (s : Finset (Fin (n + 1))) :
      mixedVolume μ K ≤ mixedVolume μ (s.piecewise L K) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.piecewise_empty, le_refl]
    | @insert i s hi ih =>
        have hold : Function.update (s.piecewise L K) i (K i) = s.piecewise L K := by
          ext j
          by_cases hji : j = i
          · subst j
            simp [Finset.piecewise, hi]
          · simp [hji]
        have hnew : Function.update (s.piecewise L K) i (L i) =
            (insert i s).piecewise L K := by
          ext j
          by_cases hji : j = i
          · subst j
            simp [Finset.piecewise]
          · simp [Finset.piecewise, hji]
        have hm := mixedVolume_mono_update μ hdim (s.piecewise L K) i (K i) (L i) (hKL i)
        rw [hold, hnew] at hm
        exact ih.trans hm
  simpa only [Finset.piecewise_univ] using haux Finset.univ

theorem mixedVolume_ge_common_body {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (S : ConvexBody E)
    (p : Fin (n + 1) → E) (hcontain : ∀ i, translateBody (p i) S ≤ K i) :
    μ.real (S : Set E) ≤ mixedVolume μ K := by
  have h := mixedVolume_mono_all μ hdim (fun i => translateBody (p i) S) K hcontain
  rwa [mixedVolume_translate, mixedVolume_diagonal μ hdim] at h

theorem mixedVolume_pos_of_common_body {n : ℕ} (hdim : finrank ℝ E = n + 1)
    (K : Fin (n + 1) → ConvexBody E) (S : ConvexBody E)
    (hS : 0 < μ.real (S : Set E))
    (p : Fin (n + 1) → E) (hcontain : ∀ i, translateBody (p i) S ≤ K i) :
    0 < mixedVolume μ K :=
  hS.trans_le (mixedVolume_ge_common_body μ hdim K S p hcontain)

end VolumePolynomials

end
end MixedVolumeOrder

@[expose] public section PolyhedralBasis

/-!
# Choosing independent active constraints

At every extreme point of a finite halfspace system, including a nonsimple
one, some active constraints form an ambient coordinate system. This permits
all extreme points to be indexed by a fixed finite set of normal bases.
-/

noncomputable section
open Set Module
open scoped BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem basisIndex_card (l : ι → E →L[ℝ] ℝ) (b : BasisIndex l) :
    b.val.card = finrank ℝ E := by
  have he := (coordinates l b).toLinearEquiv.finrank_eq
  simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe] using he.symm

omit [DecidableEq ι] [Fintype ι] in
theorem exists_basisIndex_subset [Finite ι] (l : ι → E →L[ℝ] ℝ) (s : Finset ι)
    (hs : Function.Injective (evaluation l s)) :
    ∃ b : BasisIndex l, b.val ⊆ s := by
  let := Fintype.ofFinite ι
  classical
  let v : s → Module.Dual ℝ E := fun i => (l i).toLinearMap
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! h
    apply hz
    apply hs
    funext i
    simpa only [v, evaluation_apply, map_zero, ContinuousLinearMap.coe_coe] using
      h (v i) ⟨i, rfl⟩
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ v
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let f : κ → ι := fun k => (a k).val
  have hf : Function.Injective f := Subtype.val_injective.comp ha
  let t : Finset ι := Finset.univ.image f
  have ht : t ⊆ s := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact (a k).property
  have hcard : t.card = finrank ℝ E := by
    let B : Basis κ ℝ (Module.Dual ℝ E) := Basis.mk hli (by rw [hsp, hspan])
    rw [show t.card = Fintype.card κ by
      simp only [t, Finset.card_image_of_injective _ hf, Finset.card_univ]]
    simpa only [Subspace.dual_finrank_eq] using (Module.finrank_eq_card_basis B).symm
  have hinj : Function.Injective (evaluation l t) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℝ (x - y)).mp
    intro φ
    have hφ : φ ∈ Submodule.span ℝ (Set.range (v ∘ a)) := by
      rw [hsp, hspan]
      trivial
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨k, rfl⟩ := hφ
      have hk : f k ∈ t := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      have he := congrFun hxy ⟨f k, hk⟩
      change l (f k) x = l (f k) y at he
      change l (f k) (x - y) = 0
      rw [map_sub, he, sub_self]
    | zero => rfl
    | add φ ψ _ _ hφ hψ => simp only [LinearMap.add_apply, hφ, hψ, add_zero]
    | smul r φ _ hφ => simp only [LinearMap.smul_apply, hφ, smul_zero]
  have hdim : finrank ℝ E = finrank ℝ (t → ℝ) := by
    simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe] using hcard.symm
  exact ⟨⟨t, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩,
    ht⟩

omit [DecidableEq ι] in
theorem extreme_eq_vertexMap_without_generic (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    {x : E} (hx : x ∈ (body l h).extremePoints ℝ) :
    ∃ b : BasisIndex l, vertexMap l b h = x := by
  classical
  obtain ⟨b, hb⟩ := exists_basisIndex_subset l (active l h x)
    (active_evaluation_injective l h hx)
  exact ⟨b, vertexMap_unique l b h (fun i hi => (mem_active l h x i).mp (hb hi))⟩

/-- Bases whose candidate vertex satisfies every support inequality. -/
def feasibleBases (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) : Set (BasisIndex l) :=
  {b | vertexMap l b h ∈ body l h}

omit [DecidableEq ι] in
theorem extremePoints_eq_vertices (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ) :
    (body l h).extremePoints ℝ =
      (fun b : BasisIndex l => vertexMap l b h) '' feasibleBases l h := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := extreme_eq_vertexMap_without_generic l h hx
    refine ⟨b, ?_, hb⟩
    change vertexMap l b h ∈ body l h
    rw [hb]
    exact hx.1
  · rintro ⟨b, hb, rfl⟩
    exact vertexMap_mem_extremePoints l b h hb

omit [DecidableEq ι] in
theorem body_eq_convexHull_vertices (l : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hc : IsCompact (body l h)) :
    body l h = convexHull ℝ
      ((fun b : BasisIndex l => vertexMap l b h) '' feasibleBases l h) := by
  classical
  rw [body_eq_convexHull_extremePoints l h hc, extremePoints_eq_vertices]

end VolumePolynomials.PolyhedralSupport

end
end PolyhedralBasis

end Papers.HeineShephard
