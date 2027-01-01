module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Manji-Jung, "The real roots of the
   Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France",
   arXiv:2612.15830 (v1), https://arxiv.org/abs/2612.15830. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2612_15830.Phase
public import Papers.arxiv_2612_15830.Positive

/-!
# Theorem 1: the real roots of the Rudin–Shapiro weight polynomials

* `theorem1`: for every `n ≥ 0` the real roots of `P_n` are simple and their number is `A(n)`
  (both as a count of the set of real roots and as `card` of the multiset of roots).
* `theorem1_table`: for `n ≥ 2`, the number of roots of `P_n` in `(-∞, L]`, `[R, 0]`, `(L, -1)`,
  at `-1`, in `(-1, R)` and in `(0, ∞)`, with `q = (n + 3)/4` and `K = ⌈q⌉ - 1`.

Counts are expressed with `HasCount s c`: the set `s` has exactly `c` elements (a natural number).
-/

public section

namespace Papers.arxiv_2612_15830

open Polynomial

/-- `HasCount s c`: the set `s ⊆ ℝ` has exactly `c` elements (so `s` is finite and `c ≥ 0`). -/
@[expose] def HasCount (s : Set ℝ) (c : ℤ) : Prop := ∃ m : ℕ, s.encard = m ∧ (m : ℤ) = c

open Classical in
/-- The Iverson bracket `[p]`: `1` if `p` holds and `0` otherwise. -/
@[expose] noncomputable def iverson (p : Prop) : ℤ := if p then 1 else 0

lemma iverson_pos {p : Prop} (h : p) : iverson p = 1 := by
  simp only [iverson, h, ↓reduceIte]

lemma iverson_neg {p : Prop} (h : ¬ p) : iverson p = 0 := by
  simp only [iverson, h, ↓reduceIte]

lemma iverson_cases (p : Prop) : (p ∧ iverson p = 1) ∨ (¬ p ∧ iverson p = 0) := by
  by_cases h : p
  · exact Or.inl ⟨h, iverson_pos h⟩
  · exact Or.inr ⟨h, iverson_neg h⟩

lemma iverson_congr {p p' : Prop} (h : p ↔ p') : iverson p = iverson p' :=
  congrArg iverson (propext h)

/-! ### Arithmetic of `q`, `K`, `[q ∈ ℤ]` and `A` -/

lemma qInt_iff (n : ℕ) : qInt n ↔ (n : ℤ) % 4 = 1 := by
  unfold qInt q
  constructor
  · rintro ⟨k, hk⟩
    have h : (4 * k : ℚ) = (n : ℚ) + 3 := by
      rw [hk]
      ring
    have h' : 4 * k = (n : ℤ) + 3 := by exact_mod_cast h
    omega
  · intro h
    refine ⟨((n : ℤ) + 3) / 4, ?_⟩
    have h' : 4 * (((n : ℤ) + 3) / 4) = (n : ℤ) + 3 := by omega
    have h'' : 4 * ((((n : ℤ) + 3) / 4 : ℤ) : ℚ) = (n : ℚ) + 3 := by exact_mod_cast h'
    linarith

lemma K_eq (n : ℕ) : K n = ((n : ℤ) + 6) / 4 - 1 := by
  have h1 : 4 * (((n : ℤ) + 6) / 4) ≤ n + 6 := by omega
  have h2 : (n : ℤ) + 3 ≤ 4 * (((n : ℤ) + 6) / 4) := by omega
  have h1' : 4 * ((((n : ℤ) + 6) / 4 : ℤ) : ℚ) ≤ n + 6 := by exact_mod_cast h1
  have h2' : (n : ℚ) + 3 ≤ 4 * ((((n : ℤ) + 6) / 4 : ℤ) : ℚ) := by exact_mod_cast h2
  have hc : ⌈q n⌉ = ((n : ℤ) + 6) / 4 := by
    rw [Int.ceil_eq_iff, q]
    constructor <;> linarith
  rw [K, hc]

lemma b_eq (n : ℕ) : b n = (n : ℤ) / 2 - ((n : ℤ) + 1) / 4 := by
  have a1 : 2 * ((n : ℤ) / 2) ≤ n := by omega
  have a2 : (n : ℤ) < 2 * ((n : ℤ) / 2) + 2 := by omega
  have c1 : 4 * (((n : ℤ) + 1) / 4) ≤ n + 1 := by omega
  have c2 : (n : ℤ) + 1 < 4 * (((n : ℤ) + 1) / 4) + 4 := by omega
  have a1' : 2 * (((n : ℤ) / 2 : ℤ) : ℚ) ≤ n := by exact_mod_cast a1
  have a2' : (n : ℚ) < 2 * (((n : ℤ) / 2 : ℤ) : ℚ) + 2 := by exact_mod_cast a2
  have c1' : 4 * ((((n : ℤ) + 1) / 4 : ℤ) : ℚ) ≤ n + 1 := by exact_mod_cast c1
  have c2' : (n : ℚ) + 1 < 4 * ((((n : ℤ) + 1) / 4 : ℤ) : ℚ) + 4 := by exact_mod_cast c2
  have hf1 : ⌊(n : ℚ) / 2⌋ = (n : ℤ) / 2 :=
    Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hf2 : ⌊((n : ℚ) + 1) / 4⌋ = ((n : ℤ) + 1) / 4 :=
    Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [b, hf1, hf2]

/-- The sum of the regional counts is `A(n)`. -/
lemma total_eq_A (n : ℕ) :
    ((n : ℤ) - 1) / 4 + (iverson ((n : ℤ) % 4 = 1) + (-((1 - (n : ℤ)) / 4) + iverson (Even n))) =
      A n := by
  rw [A, b_eq]
  rcases iverson_cases ((n : ℤ) % 4 = 1) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases iverson_cases (Even n) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
    rw [e1, e2] <;> rw [Nat.even_iff] at h2 <;> omega

/-! ### Counting tools -/

lemma HasCount.union {s t : Set ℝ} {a c : ℤ} (hd : Disjoint s t) (hs : HasCount s a)
    (ht : HasCount t c) : HasCount (s ∪ t) (a + c) := by
  obtain ⟨m, hm, rfl⟩ := hs
  obtain ⟨k, hk, rfl⟩ := ht
  exact ⟨m + k, by rw [Set.encard_union_eq hd, hm, hk, Nat.cast_add], Nat.cast_add m k⟩

lemma HasCount.congr_val {s : Set ℝ} {a c : ℤ} (hs : HasCount s a) (e : a = c) :
    HasCount s c := e ▸ hs

lemma hasCount_of_encard {s : Set ℝ} {z : ℤ} (hz : 0 ≤ z) (h : s.encard = (z.toNat : ℕ∞)) :
    HasCount s z :=
  ⟨z.toNat, h, Int.toNat_of_nonneg hz⟩

lemma hasCount_zero {s : Set ℝ} (h : s = ∅) : HasCount s 0 :=
  ⟨0, by rw [h, Set.encard_empty, Nat.cast_zero], Nat.cast_zero⟩

lemma hasCount_one {s : Set ℝ} {a : ℝ} (h : s = {a}) : HasCount s 1 :=
  ⟨1, by rw [h, Set.encard_singleton, Nat.cast_one], Nat.cast_one⟩

lemma disjoint_of_lt_le {s t : Set ℝ} {c : ℝ} (hs : ∀ y ∈ s, y < c) (ht : ∀ y ∈ t, c ≤ y) :
    Disjoint s t :=
  Set.disjoint_left.mpr fun y h1 h2 => absurd (hs y h1) (not_lt.mpr (ht y h2))

lemma disjoint_of_le_lt {s t : Set ℝ} {c : ℝ} (hs : ∀ y ∈ s, y ≤ c) (ht : ∀ y ∈ t, c < y) :
    Disjoint s t :=
  Set.disjoint_left.mpr fun y h1 h2 => absurd (ht y h2) (not_lt.mpr (hs y h1))

lemma L_lt_neg_one : L < -1 := by
  rw [L]
  linarith [one_lt_sqrt_two]

lemma neg_one_lt_R : -1 < R := by
  rw [R]
  linarith [one_lt_sqrt_two]

lemma R_neg : R < 0 := by
  rw [R]
  linarith [sqrt_two_lt_three_halves]

/-! ### The regional counts -/

lemma roots_Iic_L_eq_empty {n : ℕ} (hn : 1 ≤ n) :
    {y | y ∈ Set.Iic L ∧ (PR n).IsRoot y} = ∅ :=
  Set.eq_empty_of_forall_notMem fun y hy => by
    obtain ⟨h1, h2⟩ := hy
    exact lemma3 n hn y (Or.inl h1) h2

lemma roots_Icc_R_zero_eq_empty {n : ℕ} (hn : 1 ≤ n) :
    {y | y ∈ Set.Icc R 0 ∧ (PR n).IsRoot y} = ∅ :=
  Set.eq_empty_of_forall_notMem fun y hy => by
    obtain ⟨h1, h2⟩ := hy
    exact lemma3 n hn y (Or.inr h1) h2

lemma hasCount_Ioo_L_neg_one {n : ℕ} (hn : 1 ≤ n) :
    HasCount {y | y ∈ Set.Ioo L (-1) ∧ (PR n).IsRoot y} (((n : ℤ) - 1) / 4) :=
  hasCount_of_encard (by omega) (encard_roots_Ioo_L_neg_one hn)

lemma hasCount_Ioo_neg_one_R {n : ℕ} (hn : 1 ≤ n) :
    HasCount {y | y ∈ Set.Ioo (-1) R ∧ (PR n).IsRoot y} (-((1 - (n : ℤ)) / 4)) :=
  hasCount_of_encard (by omega) (encard_roots_Ioo_neg_one_R hn)

lemma hasCount_neg_one (n : ℕ) :
    HasCount {y | y = -1 ∧ (PR n).IsRoot y} (iverson ((n : ℤ) % 4 = 1)) := by
  by_cases h : (PR n).IsRoot (-1)
  · rw [iverson_pos ((isRoot_neg_one_iff n).mp h)]
    refine hasCount_one (a := -1) (Set.ext fun y => ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl, -⟩
      rfl
    · rintro rfl
      exact ⟨rfl, h⟩
  · rw [iverson_neg fun h' => h ((isRoot_neg_one_iff n).mpr h')]
    refine hasCount_zero (Set.eq_empty_of_forall_notMem fun y hy => ?_)
    obtain ⟨rfl, hr⟩ := hy
    exact h hr

lemma hasCount_pos {n : ℕ} (hn : 1 ≤ n) :
    HasCount {y : ℝ | 0 < y ∧ (PR n).IsRoot y} (iverson (Even n)) := by
  by_cases he : Even n
  · rw [iverson_pos he]
    have hn2 : 2 ≤ n := by
      obtain ⟨k, hk⟩ := he
      omega
    obtain ⟨y₀, ⟨hy₀, hr₀⟩, huniq⟩ := lemma6_even n hn2 he
    refine hasCount_one (a := y₀) (Set.ext fun y => ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · exact huniq y
    · rintro rfl
      exact ⟨hy₀, hr₀⟩
  · rw [iverson_neg he]
    refine hasCount_zero (Set.eq_empty_of_forall_notMem fun y hy => ?_)
    obtain ⟨hy, hr⟩ := hy
    exact lemma6_odd n (Nat.not_even_iff_odd.mp he) y hy hr

/-- For `n ≥ 1` the real roots lie in `(L, -1) ∪ {-1} ∪ (-1, R) ∪ (0, ∞)` (by Lemma 3). -/
lemma roots_eq_union {n : ℕ} (hn : 1 ≤ n) :
    {y : ℝ | (PR n).IsRoot y} =
      {y | y ∈ Set.Ioo L (-1) ∧ (PR n).IsRoot y} ∪ ({y | y = -1 ∧ (PR n).IsRoot y} ∪
        ({y | y ∈ Set.Ioo (-1) R ∧ (PR n).IsRoot y} ∪ {y | 0 < y ∧ (PR n).IsRoot y})) := by
  ext y
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · intro hr
    rcases le_or_gt y L with h1 | h1
    · exact absurd hr (lemma3 n hn y (Or.inl h1))
    rcases lt_trichotomy y (-1) with h2 | h2 | h2
    · exact Or.inl ⟨⟨h1, h2⟩, hr⟩
    · exact Or.inr (Or.inl ⟨h2, hr⟩)
    rcases lt_or_ge y R with h3 | h3
    · exact Or.inr (Or.inr (Or.inl ⟨⟨h2, h3⟩, hr⟩))
    rcases le_or_gt y 0 with h4 | h4
    · exact absurd hr (lemma3 n hn y (Or.inr ⟨h3, h4⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h4, hr⟩))
  · rintro (⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩) <;> exact hr

lemma hasCount_roots {n : ℕ} (hn : 1 ≤ n) :
    HasCount {y : ℝ | (PR n).IsRoot y} (A n) := by
  have dC : Disjoint {y | y ∈ Set.Ioo (-1) R ∧ (PR n).IsRoot y}
      {y : ℝ | 0 < y ∧ (PR n).IsRoot y} := by
    refine disjoint_of_lt_le (c := R) ?_ ?_
    · rintro y ⟨⟨-, h⟩, -⟩
      exact h
    · rintro y ⟨h, -⟩
      exact (R_neg.trans h).le
  have dB : Disjoint {y | y = -1 ∧ (PR n).IsRoot y}
      ({y | y ∈ Set.Ioo (-1) R ∧ (PR n).IsRoot y} ∪ {y : ℝ | 0 < y ∧ (PR n).IsRoot y}) := by
    refine disjoint_of_le_lt (c := -1) ?_ ?_
    · rintro y ⟨h, -⟩
      exact h.le
    rintro y (⟨⟨h, -⟩, -⟩ | ⟨h, -⟩)
    · exact h
    · linarith
  have dA : Disjoint {y | y ∈ Set.Ioo L (-1) ∧ (PR n).IsRoot y}
      ({y | y = -1 ∧ (PR n).IsRoot y} ∪ ({y | y ∈ Set.Ioo (-1) R ∧ (PR n).IsRoot y} ∪
        {y : ℝ | 0 < y ∧ (PR n).IsRoot y})) := by
    refine disjoint_of_lt_le (c := -1) ?_ ?_
    · rintro y ⟨⟨-, h⟩, -⟩
      exact h
    rintro y (⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩)
    · exact h.ge
    · exact h.le
    · linarith
  rw [roots_eq_union hn, ← total_eq_A n]
  exact (hasCount_Ioo_L_neg_one hn).union dA ((hasCount_neg_one n).union dB
    ((hasCount_Ioo_neg_one_R hn).union dC (hasCount_pos hn)))

/-! ### Theorem 1 -/

/-- All real roots of `P_n` are simple. -/
theorem roots_simple (n : ℕ) (y : ℝ) (hr : (PR n).IsRoot y) : (PR n).rootMultiplicity y = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [IsRoot.def, eval_PR_zero] at hr
    exact absurd hr one_ne_zero
  rcases le_or_gt y L with h1 | h1
  · exact absurd hr (lemma3 n hn y (Or.inl h1))
  rcases lt_or_ge y R with h2 | h2
  · exact rootMultiplicity_eq_one (PR_ne_zero n) hr
      (derivative_eval_ne_zero_of_mem_Ioo hn ⟨h1, h2⟩ hr)
  rcases le_or_gt y 0 with h3 | h3
  · exact absurd hr (lemma3 n hn y (Or.inr ⟨h2, h3⟩))
  rcases Nat.even_or_odd n with he | ho
  · have hn2 : 2 ≤ n := by
      obtain ⟨k, hk⟩ := he
      omega
    exact lemma6_simple n hn2 he y h3 hr
  · exact absurd hr (lemma6_odd n ho y h3)

lemma roots_card_eq {n : ℕ} {c : ℤ} (hc : HasCount {y : ℝ | (PR n).IsRoot y} c) :
    ((PR n).roots.card : ℤ) = c := by
  obtain ⟨m, hm, rfl⟩ := hc
  have hnd : (PR n).roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun a => by
    rw [count_roots]
    by_cases h : (PR n).IsRoot a
    · exact (roots_simple n a h).le
    · rw [rootMultiplicity_eq_zero h]
      exact zero_le_one
  have hset : ((PR n).roots.toFinset : Set ℝ) = {y | (PR n).IsRoot y} := by
    ext y
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (PR_ne_zero n)]
    rfl
  rw [← hset, Set.encard_coe_eq_coe_finsetCard, Multiset.toFinset_card_of_nodup hnd] at hm
  exact_mod_cast ENat.natCast_inj.mp hm

lemma A_zero : A 0 = 0 := by
  rw [A, b_eq]
  omega

/-- **Theorem 1.** For every `n ≥ 0` the real roots of `P_n` are simple and their number is
`A(n) = 2 b(n) + (n mod 2)`; the last conjunct counts the roots of `P_n` with multiplicity. -/
theorem theorem1 (n : ℕ) :
    (∀ y : ℝ, (PR n).IsRoot y → (PR n).rootMultiplicity y = 1) ∧
      HasCount {y : ℝ | (PR n).IsRoot y} (A n) ∧ ((PR n).roots.card : ℤ) = A n := by
  have hc : HasCount {y : ℝ | (PR n).IsRoot y} (A n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [A_zero]
      refine hasCount_zero (Set.eq_empty_of_forall_notMem fun y hy => ?_)
      rw [Set.mem_ofPred_eq, IsRoot.def, eval_PR_zero] at hy
      exact one_ne_zero hy
    · exact hasCount_roots hn
  exact ⟨roots_simple n, hc, roots_card_eq hc⟩

/-- **Theorem 1 (table).** For `n ≥ 2`, with `q = (n + 3)/4` and `K = ⌈q⌉ - 1`, the number of
roots of `P_n` is `0` in `(-∞, L]` and in `[R, 0]`, `K - 1 + [q ∈ ℤ]` in `(L, -1)`, `[q ∈ ℤ]` at
`y = -1`, `K` in `(-1, R)` and `[n even]` in `(0, ∞)`. -/
theorem theorem1_table (n : ℕ) (hn : 2 ≤ n) :
    HasCount {y | y ∈ Set.Iic L ∧ (PR n).IsRoot y} 0 ∧
      HasCount {y | y ∈ Set.Icc R 0 ∧ (PR n).IsRoot y} 0 ∧
      HasCount {y | y ∈ Set.Ioo L (-1) ∧ (PR n).IsRoot y} (K n - 1 + iverson (qInt n)) ∧
      HasCount {y | y = -1 ∧ (PR n).IsRoot y} (iverson (qInt n)) ∧
      HasCount {y | y ∈ Set.Ioo (-1) R ∧ (PR n).IsRoot y} (K n) ∧
      HasCount {y : ℝ | 0 < y ∧ (PR n).IsRoot y} (iverson (Even n)) := by
  have hn1 : 1 ≤ n := by omega
  have hq := iverson_congr (qInt_iff n)
  refine ⟨hasCount_zero (roots_Iic_L_eq_empty hn1), hasCount_zero (roots_Icc_R_zero_eq_empty hn1),
    (hasCount_Ioo_L_neg_one hn1).congr_val ?_, hq ▸ hasCount_neg_one n,
    (hasCount_Ioo_neg_one_R hn1).congr_val ?_, hasCount_pos hn1⟩
  · rw [hq, K_eq]
    rcases iverson_cases ((n : ℤ) % 4 = 1) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rw [e1] <;> omega
  · rw [K_eq]
    omega

/-! ### Non-vacuity and sanity checks -/

/-- `GRS(3) = -1`: the binary word `11` contains one block `11`. -/
example : grs 3 = -1 := by decide

/-- `P_2 = 1 + 2y - y²`, from the recurrence (1). -/
example : P 2 = 1 + 2 * X - X ^ 2 := by
  rw [P_rec, P_one, P_zero]
  ring

/-- `A(5) = 3`, so `P_5` has exactly three real roots. -/
example : HasCount {y : ℝ | (PR 5).IsRoot y} 3 := by
  obtain ⟨-, h, -⟩ := theorem1 5
  have hA : A 5 = 3 := by
    rw [A, b_eq]
    omega
  rwa [hA] at h

/-- The positive root of Theorem 1 exists for `n = 2`. -/
example : ∃ y : ℝ, 0 < y ∧ (PR 2).IsRoot y := by
  obtain ⟨y, hy, -⟩ := lemma6_even 2 le_rfl even_two
  exact ⟨y, hy⟩

end Papers.arxiv_2612_15830
