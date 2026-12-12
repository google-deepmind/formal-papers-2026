module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.Tensorization
public import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# A convex bound for one-vertex color reveals

The leave-one-out inequality gives the singleton constant `1 / (q - 2)` used in the
chordal induction. Source Lemma 4.3 gives a sharper singleton constant.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

variable {ι : Type*} [Fintype ι] {D : Set ℝ} {φ : ℝ → ℝ}

omit [Fintype ι] in
/-- Convexity for equal small weights on a finite set, with the balance at its center. -/
private theorem convex_weighted_deviations [Finite ι] (hφ : ConvexOn ℝ D φ)
    {m : ℝ} (hm : m ∈ D) (x : ι → ℝ) (hx : ∀ i, x i ∈ D) (s : Finset ι)
    {t : ℝ} (ht : 0 ≤ t) (ht' : (s.card : ℝ) * t ≤ 1) :
    φ (m + t * ∑ i ∈ s, (x i - m)) ≤ φ m + t * ∑ i ∈ s, (φ (x i) - φ m) := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let w (j : Option ι) := j.elim (1 - (s.card : ℝ) * t) (fun i => if i ∈ s then t else 0)
  let v (j : Option ι) := j.elim m x
  have hw (j : Option ι) : 0 ≤ w j := by
    cases j with
    | none => exact sub_nonneg.mpr ht'
    | some i =>
      change 0 ≤ if i ∈ s then t else 0
      split_ifs
      · exact ht
      · exact le_rfl
  have hv (j : Option ι) : v j ∈ D := by
    cases j with
    | none => exact hm
    | some i => exact hx i
  have hsum (g : ℝ → ℝ) :
      ∑ j, w j * g (v j) = g m + t * ∑ i ∈ s, (g (x i) - g m) := by
    rw [Fintype.sum_option]
    change (1 - (s.card : ℝ) * t) * g m +
      ∑ i, (if i ∈ s then t else 0) * g (x i) = _
    have hf (i : ι) : (if i ∈ s then t else 0) * g (x i) =
        if i ∈ s then t * g (x i) else 0 := by
      split_ifs <;> ring
    simp only [hf, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hwSum : ∑ j, w j = 1 := by
    simpa only [mul_one, sub_self, Finset.sum_const_zero, mul_zero, add_zero]
      using hsum (fun _ => 1)
  have hj := hφ.map_sum_le (t := Finset.univ) (w := w) (p := v)
    (fun j _ => hw j) hwSum (fun j _ => hv j)
  have hval := hsum id
  change ∑ j, w j * v j = m + t * ∑ i ∈ s, (x i - m) at hval
  simpa only [smul_eq_mul, hval, hsum φ] using hj

/-- The sum of convexity gaps after leaving out each point is at most the original
sum of gaps divided by the number of remaining points. -/
theorem convex_leave_one_out (hφ : ConvexOn ℝ D φ) {m : ℝ} (hm : m ∈ D)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ D) (hcard : 2 ≤ Fintype.card ι)
    (hcenter : ∑ i, (x i - m) = 0) :
    ∑ i, (φ (m - (x i - m) / ((Fintype.card ι : ℝ) - 1)) - φ m) ≤
      (∑ i, (φ (x i) - φ m)) / ((Fintype.card ι : ℝ) - 1) := by
  classical
  let n := (Fintype.card ι : ℝ) - 1
  let d (i : ι) := x i - m
  let g (i : ι) := φ (x i) - φ m
  let pos := Finset.univ.filter (fun i => 0 < d i)
  let neg := Finset.univ.filter (fun i => d i < 0)
  let P := ∑ i ∈ pos, d i
  let N := ∑ i ∈ neg, -d i
  have hn : 0 < n := by
    have h : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    dsimp [n]
    linarith
  have hsum : ∑ i, d i = P - N := by
    dsimp only [P, N, pos, neg]
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : 0 < d i <;> by_cases he : d i < 0 <;>
      simp only [hp, he, ite_true, ite_false] <;> linarith
  have hPN : P = N := by linarith [hsum, show ∑ i, d i = 0 from hcenter]
  have hP0 : 0 ≤ P :=
    Finset.sum_nonneg (fun _ hi => (Finset.mem_filter.mp hi).2.le)
  have hP (i : ι) (hi : 0 < d i) : d i ≤ P :=
    Finset.single_le_sum (s := pos) (f := d) (fun _ hj => (Finset.mem_filter.mp hj).2.le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hN (i : ι) (hi : d i < 0) : -d i ≤ N :=
    Finset.single_le_sum (s := neg) (f := fun j => -d j)
      (fun _ hj => neg_nonneg.mpr (Finset.mem_filter.mp hj).2.le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  by_cases hPzero : P = 0
  · have hz (i : ι) : d i = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hi | hi
      · linarith [hN i hi, hPN]
      · linarith [hP i hi]
    have hx' (i : ι) : x i = m := sub_eq_zero.mp (hz i)
    simp only [hx', sub_self, zero_div, sub_zero, Finset.sum_const_zero, le_refl]
  · have hPpos : 0 < P := lt_of_le_of_ne hP0 (Ne.symm hPzero)
    let den := n * P
    have hden : 0 < den := mul_pos hn hPpos
    let Qpos := ∑ i ∈ pos, g i
    let Qneg := ∑ i ∈ neg, g i
    have hcount (s : Finset ι) (i : ι) (hi : i ∉ s) : (s.card : ℝ) ≤ n := by
      have hlt : s.card < Fintype.card ι := by
        rw [← Finset.card_univ]
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun e => hi (e ▸ Finset.mem_univ i)⟩
      have hle : (s.card : ℝ) + 1 ≤ Fintype.card ι := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      dsimp [n]
      linarith
    have harg (a : ℝ) : a / den * P = a / n := by
      dsimp [den]
      field_simp [hPpos.ne', hn.ne']
    let upper (i : ι) :=
      (if 0 < d i then d i / den * Qneg else 0) +
      (if d i < 0 then -d i / den * Qpos else 0)
    have hpoint (i : ι) : φ (m - d i / n) - φ m ≤ upper i := by
      by_cases hp : 0 < d i
      · have hneg : ¬ d i < 0 := not_lt.mpr hp.le
        have hs : i ∉ neg := fun hi => hneg (Finset.mem_filter.mp hi).2
        have hw : (neg.card : ℝ) * (d i / den) ≤ 1 := by
          rw [← mul_div_assoc, div_le_one hden]
          exact mul_le_mul (hcount neg i hs) (hP i hp) hp.le hn.le
        have hc := convex_weighted_deviations hφ hm x hx neg (div_nonneg hp.le hden.le) hw
        have hshift : (∑ j ∈ neg, (x j - m)) = -P := by
          change (∑ j ∈ neg, d j) = -P
          rw [hPN]
          change (∑ j ∈ neg, d j) = -(∑ j ∈ neg, -d j)
          simp only [Finset.sum_neg_distrib, neg_neg]
        rw [hshift, mul_neg, ← sub_eq_add_neg, harg] at hc
        simpa only [upper, hp, hneg, ite_true, ite_false, add_zero, zero_add, sub_le_iff_le_add,
          Qneg, g, add_comm] using hc
      · by_cases hneg : d i < 0
        · have hs : i ∉ pos := fun hi => hp (Finset.mem_filter.mp hi).2
          have hd := (neg_nonneg.mpr hneg.le)
          have hw : (pos.card : ℝ) * (-d i / den) ≤ 1 := by
            rw [← mul_div_assoc, div_le_one hden]
            exact mul_le_mul (hcount pos i hs) ((hN i hneg).trans_eq hPN.symm) hd hn.le
          have hc := convex_weighted_deviations hφ hm x hx pos (div_nonneg hd hden.le) hw
          change φ (m + (-d i / den) * P) ≤ φ m + -d i / den * Qpos at hc
          rw [harg, neg_div, ← sub_eq_add_neg] at hc
          simpa only [upper, hp, hneg, ite_true, ite_false, zero_add, sub_le_iff_le_add,
            add_comm] using hc
        · have hz : d i = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hneg)
          simp [upper, hz]
    have hQ : ∑ i, g i = Qpos + Qneg := by
      dsimp only [Qpos, Qneg, pos, neg]
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hp : 0 < d i
      · simp [hp, not_lt.mpr hp.le]
      · by_cases hneg : d i < 0
        · simp [hp, hneg]
        · have hxi : x i = m := sub_eq_zero.mp
            (le_antisymm (le_of_not_gt hp) (le_of_not_gt hneg))
          simp [g, hp, hneg, hxi]
    have hupper : ∑ i, upper i = (Qpos + Qneg) / n := by
      change ∑ i, ((if 0 < d i then d i / den * Qneg else 0) +
        (if d i < 0 then -d i / den * Qpos else 0)) = _
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul,
        ← Finset.sum_div]
      change P / den * Qneg + N / den * Qpos = _
      rw [← hPN]
      dsimp [den]
      field_simp [hPpos.ne', hn.ne']
      ring
    exact (Finset.sum_le_sum (fun i _ => hpoint i)).trans_eq
      (hupper.trans (congrArg (· / n) hQ.symm))

variable [Nonempty ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem uniform_expectation_eq_sum_div (f : ι → ℝ) :
    expectation (uniformOfFintype ι) f = (∑ i, f i) / Fintype.card ι := by
  simp only [expectation, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.mul_sum, div_eq_inv_mul]

private theorem conditional_mean_on_color_eq (hcard : 2 ≤ Fintype.card ι)
    (f : ι → ℝ) (c x : ι) :
    conditionalExpectation (uniformOfFintype ι) (fun i => decide (i = c)) f x =
      if x = c then f c
      else (∑ i ∈ Finset.univ.erase c, f i) / ((Fintype.card ι : ℝ) - 1) := by
  let obs (i : ι) := decide (i = c)
  let μ := uniformOfFintype ι
  change conditionalExpectation μ obs f x = _
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn' : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    linarith
  rw [conditionalExpectation_eq_div, fiberMass, fiberSum]
  by_cases he : x = c
  · subst x
    have hfilter (d : DecidablePred (fun i => obs i = obs c)) :
        @Finset.filter _ (fun i => obs i = obs c) d Finset.univ = {c} := by
      ext i
      simp [obs]
    rw [hfilter, ite_eq_left rfl]
    simp only [Finset.sum_singleton, μ, uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    field_simp
  · have hfilter (d : DecidablePred (fun i => obs i = obs x)) :
        @Finset.filter _ (fun i => obs i = obs x) d Finset.univ = Finset.univ.erase c := by
      ext i
      simp [obs, he]
    rw [hfilter, ite_eq_right he]
    simp only [μ, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.cast_sub Fintype.card_pos]
    rw [← Finset.mul_sum]
    norm_num
    field_simp

/-- For a single spin, the colorwise subadditivity coefficient is at most `1/(q-2)`. -/
theorem entropy_single_spin_le_color_reveals (hcard : 3 ≤ Fintype.card ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    entropy (uniformOfFintype ι) f ≤
      (1 / ((Fintype.card ι : ℝ) - 2)) *
        ∑ c, expectedConditionalEntropy (uniformOfFintype ι) (fun i => decide (i = c)) f := by
  let μ := uniformOfFintype ι
  let n : ℝ := Fintype.card ι
  let φ (x : ℝ) := x * Real.log x
  let m := (∑ i, f i) / n
  let leave (c : ι) := (∑ i ∈ Finset.univ.erase c, f i) / (n - 1)
  let A := ∑ i, φ (f i)
  let B := ∑ i, φ (leave i)
  have h2 : 2 ≤ Fintype.card ι := by omega
  have hn3 : (3 : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast hcard
  have hn : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  have hm : m ∈ Set.Ici 0 :=
    div_nonneg (Finset.sum_nonneg fun i _ => hf i) hn.le
  have hcenter : ∑ i, (f i - m) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    change (∑ i, f i) - n * ((∑ i, f i) / n) = 0
    field_simp
    ring
  have hleave (i : ι) : m - (f i - m) / (n - 1) = leave i := by
    dsimp only [leave, m]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    field_simp
    ring
  have hconvex := convex_leave_one_out Real.convexOn_mul_log hm f hf h2 hcenter
  change ∑ i, (φ (m - (f i - m) / (n - 1)) - φ m) ≤ _ at hconvex
  simp only [hleave, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at hconvex
  change B - n * φ m ≤ (A - n * φ m) / (n - 1) at hconvex
  have hdiv := (le_div_iff₀ hn1).mp hconvex
  have hconditional (c : ι) :
      expectedConditionalEntropy μ (fun i => decide (i = c)) f =
        A / n - (φ (f c) + (n - 1) * φ (leave c)) / n := by
    let obs (i : ι) := decide (i = c)
    change expectation μ (fun x =>
      conditionalExpectation μ obs (fun y => φ (f y)) x -
        φ (conditionalExpectation μ obs f x)) = _
    rw [expectation_sub, expectation_conditionalExpectation, uniform_expectation_eq_sum_div,
      uniform_expectation_eq_sum_div]
    congr 2
    have hmean (x : ι) : conditionalExpectation μ obs f x =
        if x = c then f c else leave c := conditional_mean_on_color_eq h2 f c x
    simp only [hmean]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c)]
    have heq : ∑ x ∈ Finset.univ.erase c, φ (if x = c then f c else leave c) =
        ∑ x ∈ Finset.univ.erase c, φ (leave c) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ite_eq_right (Finset.mem_erase.mp hx).1]
    rw [heq, ite_eq_left rfl, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos]
    ring
  have hcondSum : ∑ c, expectedConditionalEntropy μ (fun i => decide (i = c)) f =
      (n - 1) * (A - B) / n := by
    simp only [hconditional, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    change n * (A / n) - (A + (n - 1) * B) / n = _
    ring
  have hent : entropy μ f = A / n - φ m := by
    rw [entropy, uniform_expectation_eq_sum_div, uniform_expectation_eq_sum_div]
  change entropy μ f ≤ (1 / (n - 2)) * _
  rw [hent, hcondSum, one_div, inv_mul_eq_div, le_div_iff₀ hn2]
  apply (le_div_iff₀ hn).mpr
  have hclear : (A / n - φ m) * (n - 2) * n = (A - n * φ m) * (n - 2) := by
    field_simp
  rw [hclear]
  nlinarith

variable {V C : Type*} {G : SimpleGraph V}

private theorem acse_singleton_coloring_of_spin
    [Fintype V] [Subsingleton V] [Nonempty V] [Fintype C] [Nonempty C] [DecidableEq C]
    [Nonempty (G.Coloring C)] {K : ℝ} (hK : 0 < K)
    (hspin : ∀ f : C → ℝ, (∀ i, 0 ≤ f i) → entropy (uniformOfFintype C) f ≤
      K * ∑ c, expectedConditionalEntropy (uniformOfFintype C) (fun i => decide (i = c)) f) :
    ACSE (uniformOfFintype (G.Coloring C)) (fun x v => x v) K := by
  classical
  let μ := uniformOfFintype (G.Coloring C)
  refine ⟨hK, ?_⟩
  intro f hf
  obtain ⟨v⟩ := ‹Nonempty V›
  let e : G.Coloring C ≃ C :=
    Equiv.ofBijective (fun x => x v) (by
      constructor
      · intro x y h
        apply RelHom.ext
        intro w
        simpa only [Subsingleton.elim w v] using h
      · intro c
        exact ⟨SimpleGraph.Coloring.mk (fun _ => c) (fun {x y} h =>
          False.elim (G.ne_of_adj h (Subsingleton.elim x y))), rfl⟩)
  let g (x : C) := f (e.symm x)
  have hgm : (fun x => g (e x)) = f := by
    funext x
    simp [g]
  have hmap := Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  have hent : entropy (uniformOfFintype C) g = entropy μ f := by
    rw [← hmap, entropy_map_equiv, hgm]
  have hcond (c : C) :
      expectedConditionalEntropy (uniformOfFintype C) (fun x => decide (x = c)) g =
        expectedConditionalEntropy μ (fun x => {w : V | x w = c}) f := by
    rw [← hmap, expectedConditionalEntropy_map_equiv, hgm]
    apply expectedConditionalEntropy_congr_observe
    intro x y
    change (decide (x v = c) = decide (y v = c)) ↔ _
    simp only [decide_eq_decide]
    constructor
    · intro h
      ext w
      simpa only [Set.mem_ofPred_eq, Subsingleton.elim w v] using h
    · intro h
      exact Set.ext_iff.mp h v
  have h := hspin g (fun x => hf (e.symm x))
  simpa only [hent, hcond] using h

/-- The one-vertex coloring law satisfies the singleton bound used in the chordal argument. -/
theorem acse_singleton_coloring [Fintype V] [Subsingleton V] [Nonempty V] [Fintype C]
    [Nonempty (G.Coloring C)] (hcard : 3 ≤ Fintype.card C) :
    ACSE (uniformOfFintype (G.Coloring C)) (fun x v => x v) (1 / ((Fintype.card C : ℝ) - 2)) := by
  classical
  let : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have h3 : (3 : ℝ) ≤ Fintype.card C := by exact_mod_cast hcard
  exact acse_singleton_coloring_of_spin (one_div_pos.mpr (by linarith))
    (entropy_single_spin_le_color_reveals hcard)

/-- Relative entropy of a probability vector with respect to the uniform law. -/
@[expose] noncomputable def uniformRelativeEntropy (p : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log ((Fintype.card ι : ℝ) * p i)

/-- The probability vector obtained by selecting a uniformly random different color. -/
@[expose] noncomputable def wrongColorMass (p : ι → ℝ) (i : ι) : ℝ :=
  (1 - p i) / ((Fintype.card ι : ℝ) - 1)

/-- The sharp relative entropy contraction factor for the wrong-color transition. -/
@[expose] noncomputable def wrongColorLogCoefficient (q : ℝ) : ℝ :=
  (Real.log q - Real.log (q - 1)) / Real.log q

private theorem mul_log_rescale (a x : ℝ) (ha : a ≠ 0) :
    x * Real.log (a * x) = x * Real.log x + x * Real.log a := by
  by_cases hx : x = 0
  · simp only [hx, zero_mul, add_zero]
  · rw [Real.log_mul ha hx]
    ring

omit [DecidableEq ι] [Nonempty ι] in
/-- The sharp relative entropy contraction is equivalent to the scalar simplex inequality. -/
theorem wrongColorRelativeEntropy_le_iff_simplexLog (hcard : 3 ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∑ i, p i = 1) :
    uniformRelativeEntropy (wrongColorMass p) ≤
        wrongColorLogCoefficient (Fintype.card ι) * uniformRelativeEntropy p ↔
      0 ≤ ∑ i, (-(1 - p i) * Real.log (1 - p i) +
        ((Fintype.card ι : ℝ) - 1) * wrongColorLogCoefficient (Fintype.card ι) *
          p i * Real.log (p i)) := by
  let q : ℝ := Fintype.card ι
  let A := wrongColorLogCoefficient q
  have hq3 : 3 ≤ q := by
    dsimp [q]
    exact_mod_cast hcard
  have hq : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hqt : ∑ i, (1 - p i) = q - 1 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, mul_one, hp, q]
  have hL : uniformRelativeEntropy p = (∑ i, p i * Real.log (p i)) + Real.log q := by
    change ∑ i, p i * Real.log (q * p i) = _
    simp only [mul_log_rescale q _ hq.ne', Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
  have hR : (q - 1) * uniformRelativeEntropy (wrongColorMass p) =
      (∑ i, (1 - p i) * Real.log (1 - p i)) + (q - 1) * (Real.log q - Real.log (q - 1)) := by
    change (q - 1) * ∑ i, ((1 - p i) / (q - 1)) * Real.log (q * ((1 - p i) / (q - 1))) = _
    rw [Finset.mul_sum]
    have hterm (i : ι) : (q - 1) * (((1 - p i) / (q - 1)) *
        Real.log (q * ((1 - p i) / (q - 1)))) =
        (1 - p i) * Real.log (1 - p i) + (1 - p i) * Real.log (q / (q - 1)) := by
      rw [← mul_assoc, show (q - 1) * ((1 - p i) / (q - 1)) = 1 - p i by field_simp]
      rw [show q * ((1 - p i) / (q - 1)) = q / (q - 1) * (1 - p i) by ring]
      exact mul_log_rescale _ _ (div_ne_zero hq.ne' hq1.ne')
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hqt, Real.log_div hq.ne' hq1.ne']
  have hA : A * Real.log q = Real.log q - Real.log (q - 1) :=
    div_mul_cancel₀ _ hlq.ne'
  change uniformRelativeEntropy (wrongColorMass p) ≤ A * uniformRelativeEntropy p ↔
    0 ≤ ∑ i, (-(1 - p i) * Real.log (1 - p i) + (q - 1) * A * p i * Real.log (p i))
  rw [← mul_le_mul_iff_right₀ hq1, hR, hL]
  rw [show (q - 1) * (A * ((∑ i, p i * Real.log (p i)) + Real.log q)) =
      ((q - 1) * A) * (∑ i, p i * Real.log (p i)) + (q - 1) * (A * Real.log q) by ring, hA]
  simp only [neg_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  constructor <;> intro h <;> linarith only [h]

omit [DecidableEq ι] [Nonempty ι] in
private theorem entropy_scale_density (μ : PMF ι) (m : ℝ) (hm : m ≠ 0)
    (g : ι → ℝ) (hg : expectation μ g = 1) :
    entropy μ (fun i ↦ m * g i) = m * expectation μ (fun i ↦ g i * Real.log (g i)) := by
  have hmul : expectation μ (fun i ↦ m * g i) = m := calc
    _ = m * expectation μ g := by
      simp only [expectation, Finset.mul_sum, mul_left_comm]
    _ = m := by rw [hg, mul_one]
  rw [entropy, hmul]
  have hlog (i : ι) : m * g i * Real.log (m * g i) =
      m * (g i * Real.log (g i)) + m * g i * Real.log m := by
    rw [mul_assoc, mul_log_rescale m (g i) hm]
    ring
  have hs : expectation μ (fun i ↦ m * g i * Real.log (m * g i)) =
      m * expectation μ (fun i ↦ g i * Real.log (g i)) +
        expectation μ (fun i ↦ m * g i) * Real.log m := by
    simp only [expectation, hlog, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul, mul_left_comm, mul_assoc]
  rw [hs, hmul, add_sub_cancel_right]

/-- The sharp wrong-color KL contraction implies the singleton colorwise entropy inequality. -/
theorem entropy_single_spin_le_color_reveals_sharp (hcard : 3 ≤ Fintype.card ι)
    (hKL : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      uniformRelativeEntropy (wrongColorMass p) ≤
        wrongColorLogCoefficient (Fintype.card ι) * uniformRelativeEntropy p)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    entropy (uniformOfFintype ι) f ≤
      Real.log (Fintype.card ι) / (((Fintype.card ι : ℝ) - 1) *
        Real.log ((Fintype.card ι : ℝ) - 1)) *
        ∑ c, expectedConditionalEntropy (uniformOfFintype ι) (fun i => decide (i = c)) f := by
  let μ := uniformOfFintype ι
  let q : ℝ := Fintype.card ι
  let t := ∑ i, f i
  let m := t / q
  have hq3 : 3 ≤ q := by
    dsimp [q]
    exact_mod_cast hcard
  have hq : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have hlogq1 : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ hf i
  by_cases ht0 : t = 0
  · have hz : f = 0 := by
      funext i
      have hle : f i ≤ t := Finset.single_le_sum (f := f) (fun j _ ↦ hf j) (Finset.mem_univ i)
      exact le_antisymm (hle.trans_eq ht0) (hf i)
    simp only [hz, Pi.zero_apply, zero_mul, mul_zero, expectation, Finset.sum_const_zero,
      entropy, sub_zero, expectedConditionalEntropy, conditionalEntropy,
      conditionalExpectation_eq_div, fiberSum, zero_div, le_refl]
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hm : 0 < m := div_pos htp hq
  let p (i : ι) := f i / t
  let r := wrongColorMass p
  have hp : ∑ i, p i = 1 := by
    change ∑ i, f i / t = 1
    rw [← Finset.sum_div, div_self ht0]
  have hpn (i : ι) : 0 ≤ p i := div_nonneg (hf i) htp.le
  have hfscale (i : ι) : f i = m * (q * p i) := by
    dsimp [m, p]
    field_simp
  have hE : expectation μ (fun i ↦ q * p i) = 1 := by
    change (expectation (uniformOfFintype ι) (fun i ↦ q * p i)) = _
    rw [uniform_expectation_eq_sum_div, ← Finset.mul_sum, hp, mul_one, div_self hq.ne']
  have hent : entropy μ f = m * uniformRelativeEntropy p := calc
    _ = entropy μ (fun i ↦ m * (q * p i)) := congrArg (entropy μ) (funext hfscale)
    _ = m * expectation μ (fun i ↦ q * p i * Real.log (q * p i)) :=
      entropy_scale_density μ m hm.ne' _ hE
    _ = _ := by
      congr 1
      rw [uniform_expectation_eq_sum_div]
      simp only [uniformRelativeEntropy, mul_assoc q, ← Finset.mul_sum]
      exact mul_div_cancel_left₀ _ hq.ne'
  have hconditional (c : ι) :
      entropy μ (conditionalExpectation μ (fun i ↦ decide (i = c)) f) =
        m * (p c * Real.log (q * p c) + (q - 1) * (r c * Real.log (q * r c))) := by
    let g (i : ι) := if i = c then q * p c else q * r c
    have heq (i : ι) : conditionalExpectation μ (fun j ↦ decide (j = c)) f i = m * g i := by
      rw [conditional_mean_on_color_eq (by omega : 2 ≤ Fintype.card ι),
        Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      by_cases h : i = c
      · simpa only [g, h, ite_true] using hfscale c
      · simp only [g, h, ite_false]
        change (t - f c) / (q - 1) = (t / q) * (q * ((1 - f c / t) / (q - 1)))
        field_simp
    have hcases (φ : ℝ → ℝ) : expectation μ (fun i ↦ φ (g i)) =
        (φ (q * p c) + (q - 1) * φ (q * r c)) / q := by
      rw [uniform_expectation_eq_sum_div, ← Finset.sum_erase_add _ _ (Finset.mem_univ c)]
      have herase : ∑ i ∈ Finset.univ.erase c, φ (g i) =
          ∑ i ∈ Finset.univ.erase c, φ (q * r c) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [g, ite_eq_right (Finset.mem_erase.mp hi).1]
      rw [herase, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_univ, Nat.cast_sub Fintype.card_pos]
      simp only [Nat.cast_one, g, ite_eq_left rfl, q, add_comm]
    have hEg : expectation μ g = 1 := by
      have hg := hcases id
      change expectation μ g = (q * p c + (q - 1) * (q * r c)) / q at hg
      rw [hg]
      change (q * p c + (q - 1) * (q * ((1 - p c) / (q - 1)))) / q = 1
      field_simp
      ring
    rw [funext heq, entropy_scale_density μ m hm.ne' g hEg, hcases (fun x ↦ x * Real.log x)]
    congr 1
    field_simp
  have hproject : ∑ c, entropy μ (conditionalExpectation μ (fun i ↦ decide (i = c)) f) =
      m * (uniformRelativeEntropy p + (q - 1) * uniformRelativeEntropy r) := by
    simp only [hconditional, ← Finset.mul_sum, Finset.sum_add_distrib, uniformRelativeEntropy, q]
  have htotal : q * entropy μ f =
      m * (uniformRelativeEntropy p + (q - 1) * uniformRelativeEntropy r) +
        ∑ c, expectedConditionalEntropy μ (fun i ↦ decide (i = c)) f := by
    rw [← hproject, ← Finset.sum_add_distrib]
    simp_rw [← law_total_entropy]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, q]
  let A := wrongColorLogCoefficient q
  have hwrong : uniformRelativeEntropy r ≤ A * uniformRelativeEntropy p := hKL p hpn hp
  have hrem : (q - 1 - (q - 1) * A) * entropy μ f ≤
      ∑ c, expectedConditionalEntropy μ (fun i ↦ decide (i = c)) f := calc
    _ = q * entropy μ f -
        m * (uniformRelativeEntropy p + (q - 1) * (A * uniformRelativeEntropy p)) := by
      rw [hent]
      ring
    _ ≤ q * entropy μ f - m * (uniformRelativeEntropy p + (q - 1) * uniformRelativeEntropy r) := by
      gcongr
    _ = _ := by linarith [htotal]
  have hA : (q - 1 - (q - 1) * A) = (q - 1) * Real.log (q - 1) / Real.log q := by
    dsimp [A, wrongColorLogCoefficient]
    field_simp
    ring
  rw [hA, div_mul_eq_mul_div, div_le_iff₀ hlogq] at hrem
  change entropy μ f ≤ Real.log q / ((q - 1) * Real.log (q - 1)) * _
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hq1 hlogq1)]
  simpa only [mul_comm] using hrem

/-- The exact singleton ACSE constant follows from the sharp simplex logarithm inequality. -/
theorem acse_singleton_coloring_of_simplexLog
    [Fintype V] [Subsingleton V] [Nonempty V] [Fintype C] [Nonempty (G.Coloring C)]
    (hcard : 3 ≤ Fintype.card C)
    (hSimplex : ∀ p : C → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      0 ≤ ∑ i, (-(1 - p i) * Real.log (1 - p i) +
        ((Fintype.card C : ℝ) - 1) * wrongColorLogCoefficient (Fintype.card C) *
          p i * Real.log (p i))) :
    ACSE (uniformOfFintype (G.Coloring C)) (fun x v => x v)
      (Real.log (Fintype.card C) / (((Fintype.card C : ℝ) - 1) *
        Real.log ((Fintype.card C : ℝ) - 1))) := by
  classical
  let : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have h3 : (3 : ℝ) ≤ Fintype.card C := by exact_mod_cast hcard
  apply acse_singleton_coloring_of_spin
  · exact div_pos (Real.log_pos (by linarith)) (mul_pos (by linarith) (Real.log_pos (by linarith)))
  · apply entropy_single_spin_le_color_reveals_sharp hcard
    intro p hpn hp
    exact (wrongColorRelativeEntropy_le_iff_simplexLog hcard p hp).mpr (hSimplex p hpn hp)

end

end Papers.arxiv_2607_10119
