module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PlantedPinningPartial

/-!
# Finite i.i.d. Hoeffding Bounds and Partial-Pairing First-Moment Lower Bound (Appendix E.2)

Supporting bounds for **Lemma E.3 (`lem:rsb-planted-partial-profiles`)** of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

1. Finite i.i.d. Hoeffding inequalities (`hoeffding_iid_sum`, `hoeffding_typeCount_l1`,
   `hoeffding_indepPairCount_l1`).
2. Multinomial pair-switching and polynomial lower bound on the partial-pairing first moment
   `a_{n,j}` (`partialFirstMoment_lower_bound`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory


section FiniteHoeffding

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s.biUnion t, w x ≤ ∑ i ∈ s, ∑ x ∈ t i, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := w)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, w x := Finset.sum_nonneg fun x _ => hw x
    linarith

/-- Finite-space i.i.d. Hoeffding inequality from `mgf_oscillation_le` and
`chernoff_abs_le_of_mgf`: if `f : β → ℝ` has oscillation at most `c > 0` on the support of a
finite probability law `p`, then for `m > 0` and `r ≥ 0`,
`Pr[|∑_i f(X_i) - m 𝔼[f]| ≥ r] ≤ 2 exp(-2 r² / (m c²))`. -/
theorem hoeffding_iid_sum {m : ℕ} {β : Type*} [Fintype β] {p : β → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : β, p x = 1) {f : β → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y, 0 < p x → 0 < p y → |f x - f y| ≤ c) (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin m → β =>
        r ≤ |(∑ i : Fin m, f (x i)) - (m : ℝ) * ∑ y : β, p y * f y|),
      ∏ i : Fin m, p (x i) ≤
    2 * Real.exp (-2 * r ^ 2 / ((m : ℝ) * c ^ 2)) := by
  let μ : ℝ := ∑ y : β, p y * f y
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmgf : ∀ t : ℝ,
      ∑ x : Fin m → β, (∏ i : Fin m, p (x i)) *
          Real.exp (t * ((∑ i : Fin m, f (x i)) - (m : ℝ) * μ)) ≤
        Real.exp (((m : ℝ) * (c / 2) ^ 2) * t ^ 2 / 2) := fun t => by
    have hrew : ∀ x : Fin m → β,
        (∏ i : Fin m, p (x i)) * Real.exp (t * ((∑ i : Fin m, f (x i)) - (m : ℝ) * μ)) =
          ∏ i : Fin m, (p (x i) * Real.exp (t * (f (x i) - μ))) := fun x => by
      rw [show t * ((∑ i : Fin m, f (x i)) - (m : ℝ) * μ) = ∑ i : Fin m, t * (f (x i) - μ) by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul], Real.exp_sum, ← Finset.prod_mul_distrib]
    calc ∑ x : Fin m → β, (∏ i : Fin m, p (x i)) *
            Real.exp (t * ((∑ i : Fin m, f (x i)) - (m : ℝ) * μ))
        = ∏ _i : Fin m, ∑ y : β, p y * Real.exp (t * (f y - μ)) := by
          rw [Finset.sum_congr rfl fun x _ => hrew x]
          exact (Fintype.prod_sum fun (_ : Fin m) (y : β) => p y * Real.exp (t * (f y - μ))).symm
      _ ≤ ∏ _i : Fin m, Real.exp ((c / 2) ^ 2 * t ^ 2 / 2) :=
          Finset.prod_le_prod₀
            (fun _ _ => Finset.sum_nonneg fun y _ => mul_nonneg (hp y) (Real.exp_pos _).le)
            (fun _ _ => mgf_oscillation_le hp hsum hc.le hf t)
      _ = Real.exp (((m : ℝ) * (c / 2) ^ 2) * t ^ 2 / 2) := by
          rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]; congr 1; ring
  exact (chernoff_abs_le_of_mgf (w := fun x : Fin m → β => ∏ i : Fin m, p (x i))
    (fun x => Finset.prod_nonneg fun i _ => hp (x i))
    (X := fun x : Fin m → β => ∑ i : Fin m, f (x i)) (μ := (m : ℝ) * μ)
    (by positivity) hr hmgf).trans_eq (by congr 2; field_simp [hmR.ne', hc.ne'])

private lemma hoeffding_iid_l1 {m : ℕ} (hm : 0 < m) {ι β : Type*} [Fintype ι] [Nonempty ι]
    [Fintype β] {p : β → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : β, p x = 1)
    (F : ι → β → ℝ) {c : ℝ} (hc : 0 < c)
    (hF : ∀ a x y, 0 < p x → 0 < p y → |F a x - F a y| ≤ c)
    {scale r : ℝ} (hscale : 0 < scale) (hr : 0 < r) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin m → β =>
        r < ∑ a : ι, |(∑ i : Fin m, F a (x i)) / scale -
          ((m : ℝ) / scale) * ∑ y : β, p y * F a y|),
      ∏ i : Fin m, p (x i) ≤
    2 * (Fintype.card ι : ℝ) *
      Real.exp (-2 * (scale * r) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 * (m : ℝ) * c ^ 2)) := by
  classical
  have hqR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let Ea : ι → Finset (Fin m → β) := fun a => Finset.univ.filter fun x : Fin m → β =>
    scale * r / (Fintype.card ι : ℝ) ≤ |(∑ i : Fin m, F a (x i)) - (m : ℝ) * ∑ y : β, p y * F a y|
  have hsub : Finset.univ.filter (fun x : Fin m → β =>
      r < ∑ a : ι, |(∑ i : Fin m, F a (x i)) / scale -
        ((m : ℝ) / scale) * ∑ y : β, p y * F a y|) ⊆ Finset.univ.biUnion Ea := fun x hx => by
    have hgt := (Finset.mem_filter.mp hx).2
    have hex : ∃ a : ι, r / (Fintype.card ι : ℝ) ≤
        |(∑ i : Fin m, F a (x i)) / scale - ((m : ℝ) / scale) * ∑ y : β, p y * F a y| := by
      by_contra hall; push Not at hall
      have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι)) fun a _ => hall a
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hqR.ne'] at hlt
      linarith
    rcases hex with ⟨a, ha⟩
    refine Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hmul := mul_le_mul_of_nonneg_left ha hscale.le
    have habs : scale * |(∑ i : Fin m, F a (x i)) / scale -
          ((m : ℝ) / scale) * ∑ y : β, p y * F a y| =
        |(∑ i : Fin m, F a (x i)) - (m : ℝ) * ∑ y : β, p y * F a y| := by
      rw [← abs_of_pos hscale, ← abs_mul]; congr 1
      rw [abs_of_pos hscale]; field_simp [hscale.ne']
    rw [habs, ← mul_div_assoc] at hmul; exact hmul
  calc ∑ x ∈ Finset.univ.filter (fun x : Fin m → β =>
          r < ∑ a : ι, |(∑ i : Fin m, F a (x i)) / scale -
            ((m : ℝ) / scale) * ∑ y : β, p y * F a y|), ∏ i : Fin m, p (x i)
      ≤ ∑ x ∈ Finset.univ.biUnion Ea, ∏ i : Fin m, p (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
          Finset.prod_nonneg fun i _ => hp (x i)
    _ ≤ ∑ a : ι, ∑ x ∈ Ea a, ∏ i : Fin m, p (x i) :=
        sum_biUnion_le_sum _ _ fun x => Finset.prod_nonneg fun i _ => hp (x i)
    _ ≤ ∑ _a : ι, 2 * Real.exp
          (-2 * (scale * r) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 * (m : ℝ) * c ^ 2)) :=
        Finset.sum_le_sum fun a _ =>
          (hoeffding_iid_sum (m := m) hp hsum (f := F a) hc (hF a) hm
            (r := scale * r / (Fintype.card ι : ℝ)) (by positivity)).trans_eq
            (by congr 2; field_simp [hqR.ne', hmR.ne', hc.ne'])
    _ = 2 * (Fintype.card ι : ℝ) *
          Real.exp (-2 * (scale * r) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 * (m : ℝ) * c ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Finite i.i.d. Hoeffding `ℓ₁`-deviation tail for empirical vertex-spin type counts. -/
theorem hoeffding_typeCount_l1 {n : ℕ} (hn : 0 < n) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {π₀ : Ω → ℝ} (hπ : ∀ a, 0 ≤ π₀ a) (hπs : ∑ a : Ω, π₀ a = 1)
    {r : ℝ} (hr : 0 < r) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω =>
        r < ∑ a : Ω, |(typeCount σ a : ℝ) / (n : ℝ) - π₀ a|),
      ∏ v : Fin n, π₀ (σ v) ≤
    2 * (Fintype.card Ω : ℝ) * Real.exp (-2 * (n : ℝ) * r ^ 2 / (Fintype.card Ω : ℝ) ^ 2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqR : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let F : Ω → Ω → ℝ := fun a x => if x = a then 1 else 0
  have h1 := hoeffding_iid_l1 hn hπ hπs F zero_lt_one
    (fun a x y _ _ => by by_cases hx : x = a <;> by_cases hy : y = a <;> simp [F, hx, hy]) hnR hr
  have hfilt : (Finset.univ.filter fun σ : Fin n → Ω =>
        r < ∑ a : Ω, |(typeCount σ a : ℝ) / (n : ℝ) - π₀ a|) =
      Finset.univ.filter fun σ : Fin n → Ω =>
        r < ∑ a : Ω, |(∑ i : Fin n, F a (σ i)) / (n : ℝ) -
          ((n : ℝ) / (n : ℝ)) * ∑ y : Ω, π₀ y * F a y| := by
    ext σ; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, F, Finset.sum_boole, typeCount, div_self hnR.ne',
      one_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', ↓reduceIte]
  rw [hfilt]; exact h1.trans_eq (by congr 2; field_simp [hnR.ne', hqR.ne'])

/-- Finite i.i.d. Hoeffding `ℓ₁`-deviation tail for independent pair-type counts. -/
theorem hoeffding_indepPairCount_l1 {d n j : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hj1 : 1 ≤ j)
    (hj2 : 2 * j ≤ d * n) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {Qt : Ω → Ω → ℝ} (hQ_nn : ∀ u v, 0 ≤ Qt u v) (hQ_symm : ∀ u v, Qt u v = Qt v u)
    (hQ_sum : ∑ u : Ω, ∑ v : Ω, Qt u v = 1)
    {p₀ : Ω → ℝ} (hp_sum : ∑ u : Ω, p₀ u = 1) {r : ℝ} (hr : 0 < r) :
    ∑ a : Fin j → Ω × Ω, ∑ b : Fin (d * n - 2 * j) → Ω,
        (if r < ∑ u : Ω, ∑ w : Ω,
            |(indepPairCount a u w : ℝ) / (n : ℝ) - (2 * (j : ℝ) / (n : ℝ)) * Qt u w|
          then indepPairLaw Qt p₀ a b else 0) ≤
      2 * (Fintype.card Ω : ℝ) ^ 2 *
        Real.exp (-(n : ℝ) * r ^ 2 / ((d : ℝ) * (Fintype.card Ω : ℝ) ^ 4)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqR : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hb_sum : ∑ b : Fin (d * n - 2 * j) → Ω, ∏ i : Fin (d * n - 2 * j), p₀ (b i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin (d * n - 2 * j)) (u : Ω) => p₀ u)]; simp [hp_sum]
  let Qp : Ω × Ω → ℝ := fun p => Qt p.1 p.2
  have hQp_nn : ∀ p, 0 ≤ Qp p := fun p => hQ_nn p.1 p.2
  have hQp_sum : ∑ p : Ω × Ω, Qp p = 1 := by rw [Fintype.sum_prod_type]; exact hQ_sum
  let F : Ω × Ω → Ω × Ω → ℝ := fun uw p =>
    (if p.1 = uw.1 ∧ p.2 = uw.2 then (1 : ℝ) else 0) +
    (if p.2 = uw.1 ∧ p.1 = uw.2 then (1 : ℝ) else 0)
  have hmean : ∀ uw : Ω × Ω, ∑ p : Ω × Ω, Qp p * F uw p = 2 * Qt uw.1 uw.2 := fun uw => by
    simp_rw [F, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ p : Ω × Ω, Qp p * (if p.1 = uw.1 ∧ p.2 = uw.2 then (1 : ℝ) else 0) =
        Qt uw.1 uw.2 := by
      rw [Finset.sum_eq_single uw]
      · simp [Qp]
      · intro p _ hp; simp [show ¬ (p.1 = uw.1 ∧ p.2 = uw.2) from fun ⟨a, b⟩ => hp (Prod.ext a b)]
      · intro h; exact absurd (Finset.mem_univ uw) h
    have h2 : ∑ p : Ω × Ω, Qp p * (if p.2 = uw.1 ∧ p.1 = uw.2 then (1 : ℝ) else 0) =
        Qt uw.2 uw.1 := by
      rw [Finset.sum_eq_single (uw.2, uw.1)]
      · simp [Qp]
      · intro p _ hp; simp [show ¬ (p.2 = uw.1 ∧ p.1 = uw.2) from fun ⟨a, b⟩ => hp (Prod.ext b a)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, hQ_symm uw.2 uw.1]; ring
  have hmarg : (∑ a : Fin j → Ω × Ω, ∑ b : Fin (d * n - 2 * j) → Ω,
      if r < ∑ u : Ω, ∑ w : Ω,
          |(indepPairCount a u w : ℝ) / (n : ℝ) - (2 * (j : ℝ) / (n : ℝ)) * Qt u w|
        then indepPairLaw Qt p₀ a b else 0) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin j → Ω × Ω =>
        r < ∑ uw : Ω × Ω, |(∑ k : Fin j, F uw (a k)) / (n : ℝ) -
          ((j : ℝ) / (n : ℝ)) * ∑ p : Ω × Ω, Qp p * F uw p|), ∏ k : Fin j, Qp (a k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcond : (∑ u : Ω, ∑ w : Ω,
          |(indepPairCount a u w : ℝ) / (n : ℝ) - (2 * (j : ℝ) / (n : ℝ)) * Qt u w|) =
        ∑ uw : Ω × Ω, |(∑ k : Fin j, F uw (a k)) / (n : ℝ) -
          ((j : ℝ) / (n : ℝ)) * ∑ p : Ω × Ω, Qp p * F uw p| := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      have hsf : ∑ k : Fin j, F (u, w) (a k) = (indepPairCount a u w : ℝ) := by
        simp only [F, Finset.sum_add_distrib, Finset.sum_boole, indepPairCount, Nat.cast_add]
      rw [hsf, hmean (u, w)]; congr 1; ring
    rw [← hcond]
    by_cases hA : r < ∑ u : Ω, ∑ w : Ω,
        |(indepPairCount a u w : ℝ) / (n : ℝ) - (2 * (j : ℝ) / (n : ℝ)) * Qt u w|
    · simp only [hA, ↓reduceIte, indepPairLaw, Qp, ← Finset.mul_sum, hb_sum, mul_one]
    · simp only [hA, ↓reduceIte, Finset.sum_const_zero]
  rw [hmarg]
  have h1 := hoeffding_iid_l1 hj1 hQp_nn hQp_sum F zero_lt_two
    (fun uw p₁ p₂ _ _ => by
      have hb : ∀ p : Ω × Ω, 0 ≤ F uw p ∧ F uw p ≤ 2 := fun p => by
        dsimp only [F]; split_ifs <;> norm_num
      exact abs_le.mpr ⟨by linarith [(hb p₁).1, (hb p₂).2], by linarith [(hb p₁).2, (hb p₂).1]⟩)
    hnR hr
  refine h1.trans ?_
  rw [show (Fintype.card (Ω × Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ 2 by
    rw [Fintype.card_prod, Nat.cast_mul, sq]]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h2j : 2 * (j : ℝ) ≤ (d : ℝ) * (n : ℝ) := by exact_mod_cast hj2
  have hL : -2 * ((n : ℝ) * r) ^ 2 / (((Fintype.card Ω : ℝ) ^ 2) ^ 2 * (j : ℝ) * (2 : ℝ) ^ 2) =
      -((n : ℝ) ^ 2 * r ^ 2) / (2 * (j : ℝ) * (Fintype.card Ω : ℝ) ^ 4) := by
    field_simp [hjR.ne', hqR.ne']
  have hR : -(n : ℝ) * r ^ 2 / ((d : ℝ) * (Fintype.card Ω : ℝ) ^ 4) =
      -((n : ℝ) ^ 2 * r ^ 2) / ((d : ℝ) * (n : ℝ) * (Fintype.card Ω : ℝ) ^ 4) := by
    field_simp [hdR.ne', hnR.ne', hqR.ne']
  rw [hL, hR, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right h2j (by positivity))

end FiniteHoeffding

/-! ### 2. Multinomial pair-switching and lower bound on `a_{n,j}` -/

section FirstMomentLowerBound

private def pairTotalCount {Ω : Type*} [Fintype Ω] (K : Ω × Ω → ℕ) (L : Ω → ℕ) (u : Ω) : ℕ :=
  (∑ v : Ω, K (u, v)) + (∑ v : Ω, K (v, u)) + L u

private def countExcess {Ω : Type*} [Fintype Ω] (U T : Ω → ℕ) : ℕ := ∑ u : Ω, (U u - T u)

private lemma sum_eq_pair_add_rest {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    {a b : ι} (hab : a ≠ b) (f : ι → M) :
    ∑ x : ι, f x = f a + f b + ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩), add_assoc]

private lemma prod_eq_pair_mul_rest {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    {a b : ι} (hab : a ≠ b) (f : ι → M) :
    ∏ x : ι, f x = f a * f b * ∏ x ∈ (Finset.univ.erase a).erase b, f x := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩), mul_assoc]

private lemma sum_pairTotalCount {Ω : Type*} [Fintype Ω] (K : Ω × Ω → ℕ) (L : Ω → ℕ) :
    ∑ u : Ω, pairTotalCount K L u = 2 * (∑ p : Ω × Ω, K p) + ∑ u : Ω, L u := by
  simp only [pairTotalCount, Finset.sum_add_distrib]
  have h1 : ∑ u : Ω, ∑ v : Ω, K (u, v) = ∑ p : Ω × Ω, K p := (Fintype.sum_prod_type K).symm
  have h2 : ∑ u : Ω, ∑ v : Ω, K (v, u) = ∑ p : Ω × Ω, K p := by
    rw [Finset.sum_comm]; exact (Fintype.sum_prod_type K).symm
  rw [h1, h2]; ring

private lemma indepTotalCount_eq_pairTotalCount {j m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {a : Fin j → Ω × Ω} {b : Fin m → Ω} {K : Ω × Ω → ℕ} {L : Ω → ℕ}
    (hK : typeCount a = K) (hL : typeCount b = L) :
    indepTotalCount a b = pairTotalCount K L := by
  funext u; simp only [indepTotalCount, pairTotalCount, hL]
  have h1 : #(Finset.univ.filter fun k : Fin j => (a k).1 = u) = ∑ v : Ω, K (u, v) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun k : Fin j => (a k).2) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun v _ => by
      rw [← hK, typeCount]; exact congrArg Finset.card (by ext k; simp [Prod.ext_iff])
  have h2 : #(Finset.univ.filter fun k : Fin j => (a k).2 = u) = ∑ v : Ω, K (v, u) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun k : Fin j => (a k).1) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun v _ => by
      rw [← hK, typeCount]; exact congrArg Finset.card (by ext k; simp [Prod.ext_iff, and_comm])
  rw [h1, h2]

private lemma multinomialProb_le_one {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p₀ : ι → ℝ} (hp₀ : ∀ a, 0 ≤ p₀ a) (hsum : ∑ a : ι, p₀ a = 1) (T : ι → ℕ) :
    multinomialProb m p₀ T ≤ 1 := by
  have hall : ∑ x : Fin m → ι, ∏ i : Fin m, p₀ (x i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (a : ι) => p₀ a)]; simp [hsum]
  rw [multinomialProb, ← hall]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun x _ _ => Finset.prod_nonneg fun i _ => hp₀ (x i)

private lemma multinomialProb_pair_switch_step {j : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ι → ℝ} (hQ_nn : ∀ p, 0 ≤ Q p) (hQ_sum : ∑ p : ι, Q p = 1)
    {K : ι → ℕ} (hK : ∑ p : ι, K p = j) {p₁ p₂ : ι} (hne : p₁ ≠ p₂) (hK1 : 1 ≤ K p₁)
    {p_sw : ℝ} (hp_sw : 0 ≤ p_sw) (hsw : p_sw ≤ Q p₂) :
    let K' : ι → ℕ := fun p => if p = p₁ then K p - 1 else if p = p₂ then K p + 1 else K p
    (∑ p : ι, K' p = j) ∧
      (p_sw / ((j : ℝ) + 1)) * multinomialProb j Q K ≤ multinomialProb j Q K' := by
  intro K'
  have hK'rest : ∀ p ∈ (Finset.univ.erase p₁).erase p₂, K' p = K p := fun p hp => by
    simp [K', (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1, (Finset.mem_erase.mp hp).1]
  have hK'sum : ∑ p : ι, K' p = j := by
    have hrest : ∑ p ∈ (Finset.univ.erase p₁).erase p₂, K' p =
        ∑ p ∈ (Finset.univ.erase p₁).erase p₂, K p := Finset.sum_congr rfl hK'rest
    rw [sum_eq_pair_add_rest hne K', hrest]; rw [sum_eq_pair_add_rest hne K] at hK
    have hp1 : K' p₁ = K p₁ - 1 := by simp [K']
    have hp2 : K' p₂ = K p₂ + 1 := by simp [K', hne.symm]
    omega
  refine ⟨hK'sum, ?_⟩
  have hfac_eq : (∏ p : ι, ((K' p)! : ℝ)) * (K p₁ : ℝ) =
      (∏ p : ι, ((K p)! : ℝ)) * ((K p₂ : ℝ) + 1) := by
    have hrest : ∏ p ∈ (Finset.univ.erase p₁).erase p₂, ((K' p)! : ℝ) =
        ∏ p ∈ (Finset.univ.erase p₁).erase p₂, ((K p)! : ℝ) :=
      Finset.prod_congr rfl fun p hp => by rw [hK'rest p hp]
    rw [prod_eq_pair_mul_rest hne (fun p => ((K' p)! : ℝ)),
      prod_eq_pair_mul_rest hne (fun p => ((K p)! : ℝ)), hrest]
    simp only [K', ↓reduceIte, hne.symm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hkp1 : (K p₁ : ℝ) * (((K p₁ - 1)! : ℕ) : ℝ) = ((K p₁)! : ℝ) := by
      exact_mod_cast (show K p₁ * (K p₁ - 1)! = (K p₁)! by
        conv_rhs => rw [show K p₁ = (K p₁ - 1) + 1 by omega, Nat.factorial_succ]
        rw [show K p₁ - 1 + 1 = K p₁ by omega])
    linear_combination ((K p₂)! : ℝ) * (∏ p ∈ (Finset.univ.erase p₁).erase p₂, ((K p)! : ℝ)) *
      ((K p₂ : ℝ) + 1) * hkp1
  have hpow_eq : (∏ p : ι, Q p ^ K' p) * Q p₁ = (∏ p : ι, Q p ^ K p) * Q p₂ := by
    have hrest : ∏ p ∈ (Finset.univ.erase p₁).erase p₂, Q p ^ K' p =
        ∏ p ∈ (Finset.univ.erase p₁).erase p₂, Q p ^ K p :=
      Finset.prod_congr rfl fun p hp => by rw [hK'rest p hp]
    rw [prod_eq_pair_mul_rest hne (fun p => Q p ^ K' p),
      prod_eq_pair_mul_rest hne (fun p => Q p ^ K p), hrest]
    simp only [K', ↓reduceIte, hne.symm, pow_succ]
    have hqp1 : Q p₁ ^ (K p₁ - 1) * Q p₁ = Q p₁ ^ K p₁ := by
      rw [← pow_succ, show K p₁ - 1 + 1 = K p₁ by omega]
    linear_combination Q p₂ ^ K p₂ * (∏ p ∈ (Finset.univ.erase p₁).erase p₂, Q p ^ K p) *
      Q p₂ * hqp1
  have h1 := multinomialProb_mul_prod_factorial Q hK
  have h2 := multinomialProb_mul_prod_factorial Q hK'sum
  have hfac_pos : 0 < ∏ p : ι, ((K p)! : ℝ) :=
    Finset.prod_pos fun p _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hid : multinomialProb j Q K' * ((K p₂ : ℝ) + 1) * Q p₁ =
      multinomialProb j Q K * (K p₁ : ℝ) * Q p₂ :=
    mul_left_cancel₀ hfac_pos.ne' (by
      linear_combination -(multinomialProb j Q K' * Q p₁) * hfac_eq +
        (K p₁ : ℝ) * Q p₁ * h2 + (j ! : ℝ) * (K p₁ : ℝ) * hpow_eq - (K p₁ : ℝ) * Q p₂ * h1)
  have hQp1_le : Q p₁ ≤ 1 := hQ_sum ▸ Finset.single_le_sum (fun p _ => hQ_nn p) (Finset.mem_univ p₁)
  have hKp2_le : (K p₂ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
    have : K p₂ ≤ j := hK ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p₂)
    exact_mod_cast Nat.add_le_add_right this 1
  have hm_nn := multinomialProb_nonneg (m := j) hQ_nn K
  have hm'_nn := multinomialProb_nonneg (m := j) hQ_nn K'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
  calc p_sw * multinomialProb j Q K = multinomialProb j Q K * 1 * p_sw := by ring
    _ ≤ multinomialProb j Q K * (K p₁ : ℝ) * Q p₂ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hK1) hm_nn) hsw hp_sw
          (mul_nonneg hm_nn (Nat.cast_nonneg _))
    _ = multinomialProb j Q K' * ((K p₂ : ℝ) + 1) * Q p₁ := hid.symm
    _ ≤ multinomialProb j Q K' * ((j : ℝ) + 1) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hKp2_le hm'_nn) hQp1_le (hQ_nn p₁) (by positivity)
    _ = multinomialProb j Q K' * ((j : ℝ) + 1) := mul_one _

private lemma exists_switched_pairCount {j : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P₀ : Ω → Ω → ℝ} (hP_nn : ∀ u v, 0 ≤ P₀ u v) (hP_sum : ∑ u : Ω, ∑ v : Ω, P₀ u v = 1)
    {p_sw : ℝ} (hp_sw : 0 < p_sw)
    (hsw : ∀ b c : Ω, b ≠ c → ∃ a : Ω, p_sw ≤ P₀ a b ∧ p_sw ≤ P₀ a c)
    (L T : Ω → ℕ) (hsumT : ∑ u : Ω, T u = 2 * j + ∑ u : Ω, L u) :
    ∀ (r : ℕ) (K : Ω × Ω → ℕ),
      (∑ p : Ω × Ω, K p = j) →
      countExcess (pairTotalCount K L) T = r →
      (∀ u v : Ω, p_sw ≤ P₀ u v → r ≤ K (u, v)) →
      ∃ K' : Ω × Ω → ℕ, (∑ p : Ω × Ω, K' p = j) ∧ pairTotalCount K' L = T ∧
        (p_sw / ((j : ℝ) + 1)) ^ r * multinomialProb j (Function.uncurry P₀) K ≤
          multinomialProb j (Function.uncurry P₀) K' := by
  intro r; induction r with
  | zero =>
    intro K hK hex _
    have hle : ∀ u : Ω, pairTotalCount K L u ≤ T u := fun u => by
      have h0 : pairTotalCount K L u - T u = 0 := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans_eq hex)
      omega
    have heq_sum : ∑ u : Ω, pairTotalCount K L u = ∑ u : Ω, T u := by
      rw [sum_pairTotalCount, hK, hsumT]
    refine ⟨K, hK, funext fun u => ?_, by simp⟩
    by_contra hne
    have := Finset.sum_lt_sum (fun w _ => hle w)
      ⟨u, Finset.mem_univ u, lt_of_le_of_ne (hle u) hne⟩
    omega
  | succ r ih =>
    intro K hK hex hKge
    have heq_sum : ∑ u : Ω, pairTotalCount K L u = ∑ u : Ω, T u := by
      rw [sum_pairTotalCount, hK, hsumT]
    have hb_ex : ∃ b : Ω, T b < pairTotalCount K L b := by
      by_contra hall; push Not at hall
      have : countExcess (pairTotalCount K L) T = 0 :=
        Finset.sum_eq_zero fun u _ => Nat.sub_eq_zero_of_le (hall u)
      omega
    rcases hb_ex with ⟨b, hb⟩
    have hc_ex : ∃ c : Ω, pairTotalCount K L c < T c := by
      by_contra hall; push Not at hall
      have := Finset.sum_lt_sum (fun u _ => hall u) ⟨b, Finset.mem_univ b, hb⟩
      omega
    rcases hc_ex with ⟨c, hc⟩
    have hbc : b ≠ c := fun h => by subst h; omega
    obtain ⟨a, hab_sw, hac_sw⟩ := hsw b c hbc
    have hKab : 1 ≤ K (a, b) := le_trans (Nat.succ_le_succ (Nat.zero_le r)) (hKge a b hab_sw)
    let Q : Ω × Ω → ℝ := Function.uncurry P₀
    let K₁ : Ω × Ω → ℕ :=
      fun p => if p = (a, b) then K p - 1 else if p = (a, c) then K p + 1 else K p
    obtain ⟨hK₁_sum, hstep⟩ := multinomialProb_pair_switch_step (fun p => hP_nn p.1 p.2)
      (by rw [Fintype.sum_prod_type]; exact hP_sum) hK
      (fun h => hbc (Prod.mk.inj h).2) hKab hp_sw.le hac_sw
    have hrow_eq : ∀ u : Ω, ∑ v : Ω, K₁ (u, v) = ∑ v : Ω, K (u, v) := fun u => by
      by_cases hua : u = a
      · subst hua
        have hrest : ∑ v ∈ (Finset.univ.erase b).erase c, K₁ (u, v) =
            ∑ v ∈ (Finset.univ.erase b).erase c, K (u, v) := Finset.sum_congr rfl fun v hv => by
          simp [K₁, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1]
        rw [sum_eq_pair_add_rest hbc (fun v => K₁ (u, v)),
          sum_eq_pair_add_rest hbc (fun v => K (u, v)), hrest]
        simp only [K₁, ↓reduceIte, Prod.mk.injEq, true_and, hbc.symm]; omega
      · exact Finset.sum_congr rfl fun v _ => by simp [K₁, hua]
    have hcol_eq : ∀ u : Ω, ∑ v : Ω, K₁ (v, u) =
        if u = b then (∑ v : Ω, K (v, u)) - 1
        else if u = c then (∑ v : Ω, K (v, u)) + 1 else ∑ v : Ω, K (v, u) := fun u => by
      have hrest : ∀ u' : Ω, ∑ v ∈ Finset.univ.erase a, K₁ (v, u') =
          ∑ v ∈ Finset.univ.erase a, K (v, u') := fun u' =>
        Finset.sum_congr rfl fun v hv => by simp [K₁, (Finset.mem_erase.mp hv).1]
      by_cases hub : u = b
      · subst hub; simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hrest u]
        simp only [K₁, ↓reduceIte]; omega
      · by_cases huc : u = c
        · subst huc; simp only [hub, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hrest u]
          simp only [K₁, ↓reduceIte, Prod.mk.injEq, true_and, hbc.symm]; omega
        · simp only [hub, huc, ↓reduceIte]
          exact Finset.sum_congr rfl fun v _ => by simp [K₁, hub, huc]
    have hU₁ : ∀ u : Ω, pairTotalCount K₁ L u =
        if u = b then pairTotalCount K L u - 1
        else if u = c then pairTotalCount K L u + 1 else pairTotalCount K L u := fun u => by
      have hcol_b : 1 ≤ ∑ v : Ω, K (v, b) := hKab.trans (Finset.single_le_sum
        (f := fun v => K (v, b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
      simp only [pairTotalCount, hrow_eq, hcol_eq]
      by_cases hub : u = b
      · subst hub; simp only [↓reduceIte]; omega
      · by_cases huc : u = c
        · subst huc; simp only [hub, ↓reduceIte]; omega
        · simp [hub, huc]
    have hex₁ : countExcess (pairTotalCount K₁ L) T = r := by
      have hrest : ∑ u ∈ (Finset.univ.erase b).erase c, (pairTotalCount K₁ L u - T u) =
          ∑ u ∈ (Finset.univ.erase b).erase c, (pairTotalCount K L u - T u) :=
        Finset.sum_congr rfl fun u hu => by
          simp [hU₁ u, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,
            (Finset.mem_erase.mp hu).1]
      have hUb : pairTotalCount K₁ L b = pairTotalCount K L b - 1 := by simp [hU₁ b]
      have hUc : pairTotalCount K₁ L c = pairTotalCount K L c + 1 := by simp [hU₁ c, hbc.symm]
      change ∑ u : Ω, (pairTotalCount K₁ L u - T u) = r
      rw [sum_eq_pair_add_rest hbc (fun u => pairTotalCount K₁ L u - T u), hrest, hUb, hUc]
      change ∑ u : Ω, (pairTotalCount K L u - T u) = r + 1 at hex
      rw [sum_eq_pair_add_rest hbc (fun u => pairTotalCount K L u - T u)] at hex; omega
    obtain ⟨K', hK'sum, hK'U, hK'prob⟩ := ih K₁ hK₁_sum hex₁ fun u v huv => by
      have h := hKge u v huv; dsimp only [K₁]; split_ifs <;> omega
    refine ⟨K', hK'sum, hK'U, ?_⟩
    calc (p_sw / ((j : ℝ) + 1)) ^ (r + 1) * multinomialProb j Q K
        = (p_sw / ((j : ℝ) + 1)) ^ r * ((p_sw / ((j : ℝ) + 1)) * multinomialProb j Q K) := by
          rw [pow_succ]; ring
      _ ≤ (p_sw / ((j : ℝ) + 1)) ^ r * multinomialProb j Q K₁ :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg (by positivity) r)
      _ ≤ multinomialProb j Q K' := hK'prob

/-- Half-edge spin counts equal `d` times vertex spin counts on `RegHalfEdge d n`. -/
theorem halfEdge_typeCount_eq {d n : ℕ} {Ω : Type*} [DecidableEq Ω] (σ : Fin n → Ω) (a : Ω) :
    typeCount (fun x : RegHalfEdge d n => σ x.1) a = d * typeCount σ a := by
  simp only [typeCount]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : RegHalfEdge d n => x.1)
    (t := Finset.univ.filter fun v : Fin n => σ v = a)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)]
  have hfib : ∀ v ∈ Finset.univ.filter (fun v : Fin n => σ v = a),
      #((Finset.univ.filter fun x : RegHalfEdge d n => σ x.1 = a).filter fun x => x.1 = v) = d :=
    fun v hv => (Finset.card_bij (fun x _ => x.2) (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h => Sigma.ext
        ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) (heq_of_eq h))
      fun i _ => ⟨⟨v, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩, rfl⟩).trans (by simp)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Real-part nonnegativity, row/column marginals, and total mass of a real Bethe kernel. -/
theorem kernel_real_P_props {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hπ_nn : ∀ a, 0 ≤ (bk.π (t : ℂ) a).re) (hπ_sum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hM_nn : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re)
    (hP_eq : ∀ a b, (bk.P (t : ℂ) a b).re =
      (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re)
    (hM_row : ∀ a, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re = 1) :
    (∀ a b, 0 ≤ (bk.P (t : ℂ) a b).re) ∧
    (∀ a, ∑ b : Ω, (bk.P (t : ℂ) a b).re = (bk.π (t : ℂ) a).re) ∧
    (∀ b, ∑ a : Ω, (bk.P (t : ℂ) a b).re = (bk.π (t : ℂ) b).re) ∧
    (∑ a : Ω, ∑ b : Ω, (bk.P (t : ℂ) a b).re = 1) := by
  have hP_row : ∀ a, ∑ b : Ω, (bk.P (t : ℂ) a b).re = (bk.π (t : ℂ) a).re := fun a => by
    simp_rw [show ∀ b, (bk.P (t : ℂ) a b).re =
      (bk.π (t : ℂ) a).re * ((bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re) from
        fun b => by rw [hP_eq a b]; ring, ← Finset.mul_sum, hM_row a, mul_one]
  refine ⟨fun a b => ?_, hP_row, fun b => ?_, by simp_rw [hP_row]; exact hπ_sum⟩
  · rw [hP_eq a b]; exact mul_nonneg (mul_nonneg (hπ_nn a) (hπ_nn b)) (hM_nn a b)
  · simp_rw [show ∀ a, (bk.P (t : ℂ) a b).re = (bk.P (t : ℂ) b a).re from
      fun a => congrArg Complex.re (bk.P_symm (t : ℂ) a b)]
    exact hP_row b

/-- Polynomial lower bound on `partialFirstMoment d n j bk t` via multinomial pair-switching. -/
theorem partialFirstMoment_lower_bound {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] {θ₀ p_sw : ℝ} (hθ₀ : 0 < θ₀) (hp_sw : 0 < p_sw) (hp_sw1 : p_sw ≤ 1)
    {bk : BetheKernel Ω} {t : ℝ}
    (hπ_pos : ∀ a, 0 < (bk.π (t : ℂ) a).re) (hπ_sum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hM_nn : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re)
    (hP_eq : ∀ a b, (bk.P (t : ℂ) a b).re =
      (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re * (bk.M (t : ℂ) a b).re)
    (hM_row : ∀ a, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re = 1)
    (hsw : ∀ b c : Ω, b ≠ c →
      ∃ a : Ω, p_sw ≤ (bk.P (t : ℂ) a b).re ∧ p_sw ≤ (bk.P (t : ℂ) a c).re)
    {n j : ℕ} (hj2 : 2 * j ≤ d * n) (hθj : θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ))
    (hn_ge : max 1 (Nat.ceil (2 *
      (((Fintype.card Ω * (2 * Fintype.card Ω ^ 3 + (d + 1) * Fintype.card Ω) +
          Fintype.card Ω ^ 2 : ℕ) : ℝ)) / (θ₀ * (d : ℝ) * p_sw))) ≤ n) :
    let B := Fintype.card Ω * (2 * Fintype.card Ω ^ 3 + (d + 1) * Fintype.card Ω)
    let K_low := B + Fintype.card Ω ^ 2 + 2 * Fintype.card Ω
    p_sw ^ B / ((d : ℝ) + 1) ^ (B + Fintype.card Ω ^ 2 + Fintype.card Ω) /
        ((n : ℝ) + 1) ^ K_low ≤
      partialFirstMoment d n j bk t := by
  classical
  intro B K_low
  let π₀ : Ω → ℝ := fun a => (bk.π (t : ℂ) a).re
  let M₀ : Ω → Ω → ℝ := fun a b => (bk.M (t : ℂ) a b).re
  let P₀ : Ω → Ω → ℝ := fun a b => (bk.P (t : ℂ) a b).re
  have hπ_nn : ∀ a, 0 ≤ π₀ a := fun a => (hπ_pos a).le
  have hM_symm : ∀ a b, M₀ a b = M₀ b a := fun a b => congrArg Complex.re (bk.M_symm (t : ℂ) a b)
  obtain ⟨hP_nn, hP_row, hP_col, hP_sum⟩ := kernel_real_P_props hπ_nn hπ_sum hM_nn hP_eq hM_row
  have hγ1 : ∑ u : Ω, ∑ v : Ω, π₀ u * π₀ v * M₀ u v = 1 :=
    (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => (hP_eq u v).symm).trans hP_sum
  have hS : Fintype.card (RegHalfEdge d n) = d * n := by simp [RegHalfEdge, mul_comm]
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  have h2j_ge : θ₀ * ((d * n : ℕ) : ℝ) ≤ 2 * (j : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hd hn1))).mp hθj
  obtain ⟨N, hN_sum, hN_lb, hN_dev⟩ := exists_multinomial_mode (m := n) hπ_nn hπ_sum
  let T : Ω → ℕ := fun u => d * N u
  have hT_sum : ∑ u : Ω, T u = d * n := by simp only [T, ← Finset.mul_sum, hN_sum]
  let Q : Ω × Ω → ℝ := Function.uncurry P₀
  have hQ_nn : ∀ p, 0 ≤ Q p := fun p => hP_nn p.1 p.2
  have hQ_sum : ∑ p : Ω × Ω, Q p = 1 := by rw [Fintype.sum_prod_type]; exact hP_sum
  obtain ⟨K₀, hK₀_sum, hK₀_lb, hK₀_dev⟩ := exists_multinomial_mode (m := j) hQ_nn hQ_sum
  let m := d * n - 2 * j
  obtain ⟨L₀, hL₀_sum, hL₀_lb, hL₀_dev⟩ := exists_multinomial_mode (m := m) hπ_nn hπ_sum
  set r := countExcess (pairTotalCount K₀ L₀) T
  have hr_le_B : r ≤ B := by
    have heach : ∀ u : Ω, pairTotalCount K₀ L₀ u - T u ≤
        2 * Fintype.card Ω ^ 3 + (d + 1) * Fintype.card Ω := fun u => by
      by_cases hle : pairTotalCount K₀ L₀ u ≤ T u
      · rw [Nat.sub_eq_zero_of_le hle]; exact Nat.zero_le _
      · have hmarg_dev : ∀ (f : Ω → Ω × Ω), (∑ v : Ω, Q (f v) = π₀ u) →
            |(∑ v : Ω, (K₀ (f v) : ℝ)) - (j : ℝ) * π₀ u| ≤ (Fintype.card Ω : ℝ) ^ 3 :=
          fun f hf => by
            rw [show (∑ v : Ω, (K₀ (f v) : ℝ)) - (j : ℝ) * π₀ u =
                ∑ v : Ω, ((K₀ (f v) : ℝ) - (j : ℝ) * Q (f v)) by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hf]]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun v _ => hK₀_dev (f v)).trans_eq (by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
                  Nat.cast_mul]; ring))
        have hrow := hmarg_dev (fun v => (u, v)) (hP_row u)
        have hcol := hmarg_dev (fun v => (v, u)) (hP_col u)
        have hT_dev : |(T u : ℝ) - ((d * n : ℕ) : ℝ) * π₀ u| ≤ (d : ℝ) * (Fintype.card Ω : ℝ) := by
          rw [show (T u : ℝ) - ((d * n : ℕ) : ℝ) * π₀ u = (d : ℝ) * ((N u : ℝ) - (n : ℝ) * π₀ u) by
            simp only [T, Nat.cast_mul]; ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
          exact mul_le_mul_of_nonneg_left (hN_dev u) (Nat.cast_nonneg d)
        have hm_add : (2 : ℝ) * (j : ℝ) + (m : ℝ) = ((d * n : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * j + m = d * n by omega)
        have hdiff : (pairTotalCount K₀ L₀ u : ℝ) - (T u : ℝ) =
            ((∑ v : Ω, (K₀ (u, v) : ℝ)) - (j : ℝ) * π₀ u) +
            ((∑ v : Ω, (K₀ (v, u) : ℝ)) - (j : ℝ) * π₀ u) +
            ((L₀ u : ℝ) - (m : ℝ) * π₀ u) - ((T u : ℝ) - ((d * n : ℕ) : ℝ) * π₀ u) := by
          simp only [pairTotalCount, Nat.cast_add, Nat.cast_sum]
          linarith [congrArg (· * π₀ u) hm_add]
        have hL := hL₀_dev u
        have hleR : ((pairTotalCount K₀ L₀ u - T u : ℕ) : ℝ) ≤
            ((2 * Fintype.card Ω ^ 3 + (d + 1) * Fintype.card Ω : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), hdiff]; push_cast at hT_dev ⊢
          linarith [(abs_le.mp hrow).2, (abs_le.mp hcol).2, (abs_le.mp hL).2, (abs_le.mp hT_dev).1]
        exact_mod_cast hleR
    exact (Finset.sum_le_sum fun u _ => heach u).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
  have hK₀_ge : ∀ u v : Ω, p_sw ≤ P₀ u v → r ≤ K₀ (u, v) := fun u v huv => by
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hmul : 2 * (((B + Fintype.card Ω ^ 2 : ℕ) : ℝ)) ≤ (n : ℝ) * (θ₀ * (d : ℝ) * p_sw) :=
      (div_le_iff₀ (by positivity)).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn_ge)))
    have hj_p : ((B + Fintype.card Ω ^ 2 : ℕ) : ℝ) ≤ (j : ℝ) * p_sw := by
      rw [Nat.cast_mul] at h2j_ge; nlinarith
    have hj_P : (B : ℝ) + (Fintype.card Ω : ℝ) ^ 2 ≤ (j : ℝ) * P₀ u v := by
      have := hj_p.trans (mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg j))
      push_cast at this; exact this
    have hdev : -(Fintype.card Ω : ℝ) ^ 2 ≤ (K₀ (u, v) : ℝ) - (j : ℝ) * P₀ u v := by
      have h := (abs_le.mp (hK₀_dev (u, v))).1
      rw [show (Fintype.card (Ω × Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ 2 by
        rw [Fintype.card_prod, Nat.cast_mul, sq]] at h; exact h
    exact hr_le_B.trans ((Nat.cast_le (α := ℝ)).mp (by linarith))
  obtain ⟨K', hK'_sum, hK'_U, hK'_prob⟩ :=
    exists_switched_pairCount hP_nn hP_sum hp_sw hsw L₀ T
      (by rw [hT_sum, hL₀_sum]; omega) r K₀ hK₀_sum rfl hK₀_ge
  have hcond_lb : multinomialProb j Q K' * multinomialProb m π₀ L₀ ≤
      ∑ a : Fin j → Ω × Ω, ∑ b : Fin m → Ω,
        if indepTotalCount a b = T then indepPairLaw P₀ π₀ a b else 0 := by
    have hprod_eq : multinomialProb j Q K' * multinomialProb m π₀ L₀ =
        ∑ a ∈ Finset.univ.filter (fun a : Fin j → Ω × Ω => typeCount a = K'),
          ∑ b ∈ Finset.univ.filter (fun b : Fin m → Ω => typeCount b = L₀),
            indepPairLaw P₀ π₀ a b := by
      rw [multinomialProb, multinomialProb, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => rfl
    rw [hprod_eq]
    have hlaw_nn : ∀ (a : Fin j → Ω × Ω) (b : Fin m → Ω), 0 ≤ indepPairLaw P₀ π₀ a b := fun a b =>
      mul_nonneg (Finset.prod_nonneg fun k _ => hP_nn _ _) (Finset.prod_nonneg fun i _ => hπ_nn _)
    exact (Finset.sum_le_sum fun a ha => by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          rw [indepTotalCount_eq_pairTotalCount (Finset.mem_filter.mp ha).2
            (Finset.mem_filter.mp hb).2, hK'_U]⟩) fun b _ _ => hlaw_nn a b).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ =>
        Finset.sum_nonneg fun b _ => by split_ifs <;> [exact hlaw_nn a b; exact le_rfl])
  have hfirst_lb : multinomialProb n π₀ N * (multinomialProb j Q K' * multinomialProb m π₀ L₀) ≤
      partialFirstMoment d n j bk t := by
    rw [partialFirstMoment_eq_sum hj2]
    have hinner : ∀ σ : Fin n → Ω, typeCount σ = N →
        multinomialProb j Q K' * multinomialProb m π₀ L₀ ≤
          (#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ *
            ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j, partialEdgeWeight bk g t σ :=
      fun σ hσ => by
        let τ : RegHalfEdge d n → Ω := fun x => σ x.1
        have hτ : typeCount τ = T := funext fun a => by rw [halfEdge_typeCount_eq, hσ]
        have hrep := lemma_E2_independent_pair_representation hS hj2 τ π₀
          (fun a _ => (hπ_pos a).ne') M₀ hM_symm (by rw [hγ1]; exact one_ne_zero) (fun _ _ => True)
        have hQt_eq : (fun u v => π₀ u * π₀ v * M₀ u v / 1) = P₀ :=
          funext fun u => funext fun v => by rw [div_one, ← hP_eq u v]
        simp only [true_and, ↓reduceIte, hγ1, one_pow, one_mul, hQt_eq] at hrep
        rw [hτ] at hrep
        change _ ≤ (#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ *
          ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j, pairingWeight M₀ hM_symm τ g
        rw [hrep]
        have hden_le : multinomialProb (d * n) π₀ T ≤ 1 := multinomialProb_le_one hπ_nn hπ_sum T
        have hden_pos : 0 < multinomialProb (d * n) π₀ T := by
          obtain ⟨x₀, hx₀⟩ := exists_seq_typeCount hT_sum
          have hmem : x₀ ∈ Finset.univ.filter (fun x : Fin (d * n) → Ω => typeCount x = T) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
          exact (Finset.prod_pos fun i _ => hπ_pos (x₀ i)).trans_le
            (Finset.single_le_sum (fun x _ => Finset.prod_nonneg fun i _ => hπ_nn (x i)) hmem)
        have hnum_nn : 0 ≤ ∑ a : Fin j → Ω × Ω, ∑ b : Fin m → Ω,
            if indepTotalCount a b = T then indepPairLaw P₀ π₀ a b else 0 :=
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
            split_ifs
            · exact mul_nonneg (Finset.prod_nonneg fun _ _ => hP_nn _ _)
                (Finset.prod_nonneg fun _ _ => hπ_nn _)
            · exact le_rfl
        exact hcond_lb.trans ((le_div_iff₀ hden_pos).mpr (by nlinarith))
    rw [multinomialProb, Finset.sum_mul]
    exact (Finset.sum_le_sum fun σ hσ =>
      mul_le_mul_of_nonneg_left (hinner σ (Finset.mem_filter.mp hσ).2)
        (Finset.prod_nonneg fun v _ => hπ_nn _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun σ _ _ =>
        mul_nonneg (Finset.prod_nonneg fun v _ => hπ_nn _)
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun g _ =>
            Finset.prod_nonneg fun e _ => by
              induction e using Sym2.ind with | _ _ _ => exact hM_nn _ _)))
  have h1 : 1 / ((n : ℝ) + 1) ^ Fintype.card Ω ≤ multinomialProb n π₀ N :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h2 : 1 / ((j : ℝ) + 1) ^ (Fintype.card Ω ^ 2) ≤ multinomialProb j Q K₀ := by
    rw [show Fintype.card (Ω × Ω) = Fintype.card Ω ^ 2 by rw [Fintype.card_prod, sq]] at hK₀_lb
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h3 : 1 / ((m : ℝ) + 1) ^ Fintype.card Ω ≤ multinomialProb m π₀ L₀ :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hK'_lb : p_sw ^ B / ((j : ℝ) + 1) ^ (B + Fintype.card Ω ^ 2) ≤ multinomialProb j Q K' :=
    ((by rw [div_pow, pow_add]; ring :
        p_sw ^ B / ((j : ℝ) + 1) ^ (B + Fintype.card Ω ^ 2) =
        (p_sw / ((j : ℝ) + 1)) ^ B * (1 / ((j : ℝ) + 1) ^ (Fintype.card Ω ^ 2))).symm ▸
      mul_le_mul (pow_le_pow_of_le_one (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith)) hr_le_B) h2 (by positivity)
        (by positivity)).trans hK'_prob
  have hj_le : (j : ℝ) + 1 ≤ ((d : ℝ) + 1) * ((n : ℝ) + 1) := by
    have : (j : ℝ) ≤ (d : ℝ) * (n : ℝ) := by exact_mod_cast (show j ≤ d * n by omega)
    nlinarith
  have hm_le : (m : ℝ) + 1 ≤ ((d : ℝ) + 1) * ((n : ℝ) + 1) := by
    have : (m : ℝ) ≤ (d : ℝ) * (n : ℝ) := by exact_mod_cast (Nat.sub_le (d * n) (2 * j))
    nlinarith
  have hK'_lb' := (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hj_le (B + Fintype.card Ω ^ 2))).trans hK'_lb
  have h3' := (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) hm_le (Fintype.card Ω))).trans h3
  have hprod_eq : p_sw ^ B / ((d : ℝ) + 1) ^ (B + Fintype.card Ω ^ 2 + Fintype.card Ω) /
      ((n : ℝ) + 1) ^ K_low =
      (1 / ((n : ℝ) + 1) ^ Fintype.card Ω) *
        ((p_sw ^ B / (((d : ℝ) + 1) * ((n : ℝ) + 1)) ^ (B + Fintype.card Ω ^ 2)) *
          (1 / (((d : ℝ) + 1) * ((n : ℝ) + 1)) ^ Fintype.card Ω)) := by
    have hK_eq : K_low = Fintype.card Ω + (B + Fintype.card Ω ^ 2) + Fintype.card Ω := by
      dsimp only [K_low]; ring
    rw [hK_eq, mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring
  exact (hprod_eq ▸ mul_le_mul h1
    (mul_le_mul hK'_lb' h3' (by positivity) (multinomialProb_nonneg hQ_nn K'))
    (by positivity) (multinomialProb_nonneg hπ_nn N)).trans hfirst_lb

end FirstMomentLowerBound

end Papers.arxiv_2610_40510
