/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Scalar
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Papers.other_five_squarings

@[expose] public section

/-!
The degree-33 contact rows and the origin-slope comparison. The integer
tests in Paper46Scalar remain explicit hypotheses of the witness theorem.
-/

namespace Paper46Rows

open Polynomial Finset
open Paper46Bridge Paper46Scalar Paper46System

noncomputable section

/-- The factor h parametrizes an odd polynomial x h(x²). -/
def oddPoly (h : ℝ[X]) : ℝ[X] := X * h.comp (X ^ 2)

theorem oddPoly_eval (h : ℝ[X]) (x : ℝ) :
    (oddPoly h).eval x = x * h.eval (x ^ 2) := by
  rw [oddPoly, eval_mul, eval_comp, eval_pow, eval_X]

theorem slope_eq (h : ℝ[X]) : (derivative (oddPoly h)).eval 0 = h.eval 0 := by
  simp [oddPoly, derivative_mul, eval_comp]

/-- The paper's admissible family at degree at most 33 in factor coordinates. -/
def admissible (h : ℝ[X]) : Prop :=
  h.natDegree ≤ 16 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, (oddPoly h).eval x ∈ Set.Icc (0 : ℝ) 1

/-- Factor the even and odd Chebyshev recurrences together. -/
theorem cheb_factors (n : ℕ) :
    ∃ e o : ℝ[X], e.natDegree ≤ n ∧ o.natDegree ≤ n ∧
      (∀ x, DyadicCheb.chebReal x (2 * n) = e.eval (x ^ 2)) ∧
      (∀ x, DyadicCheb.chebReal x (2 * n + 1) = x * o.eval (x ^ 2)) := by
  induction n with
  | zero =>
    refine ⟨1, 1, by simp, by simp, ?_, ?_⟩
    · intro x
      simp only [Nat.mul_zero, DyadicCheb.chebReal_zero, eval_one]
    · intro x
      simp only [Nat.mul_zero, Nat.zero_add, DyadicCheb.chebReal_one, eval_one, mul_one]
  | succ n ih =>
    obtain ⟨e, o, he, ho, heval, oval⟩ := ih
    let a : ℝ[X] := C 2 * (o * X) - e
    let b : ℝ[X] := C 2 * a - o
    have ha : a.natDegree ≤ n + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (he.trans (Nat.le_succ n)))
      exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le ho natDegree_X_le)
    have hb : b.natDegree ≤ n + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (ho.trans (Nat.le_succ n)))
      exact (natDegree_C_mul_le _ _).trans ha
    have hax (x : ℝ) : DyadicCheb.chebReal x (2 * n + 2) = a.eval (x ^ 2) := by
      rw [DyadicCheb.chebReal_succ_succ x (2 * n), heval, oval]
      simp only [a, eval_sub, eval_mul, eval_C, eval_X]
      ring
    refine ⟨a, b, ha, hb, ?_, ?_⟩
    · intro x
      exact hax x
    · intro x
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
        DyadicCheb.chebReal_succ_succ x (2 * n + 1), hax, oval]
      simp only [b, eval_sub, eval_mul, eval_C]
      ring

theorem sum_has_factor (c : ℕ → ℝ) (n : ℕ) (hn : n ≤ 17) :
    ∃ h : ℝ[X], h.natDegree ≤ 16 ∧
      ∀ x, DyadicChebSums.oddChebValReal 0 c x n = x * h.eval (x ^ 2) := by
  induction n with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    intro x
    simp [DyadicChebSums.oddChebValReal_zero]
  | succ n ih =>
    obtain ⟨h, hd, he⟩ := ih (by omega)
    obtain ⟨_, o, _, ho, _, heo⟩ := cheb_factors n
    refine ⟨h + C (c n) * o, ?_, ?_⟩
    · exact natDegree_add_le_of_degree_le hd
        ((natDegree_C_mul_le _ _).trans (ho.trans (by omega)))
    · intro x
      rw [DyadicChebSums.oddChebValReal_succ, he, heo, eval_add, eval_mul, eval_C]
      ring

/-- Evaluate the seventeen-term odd Chebyshev expansion encoded by z. -/
def value (z : Fin 33 → ℝ) (x : ℝ) : ℝ :=
  DyadicChebSums.oddChebValReal 0
    (coeffRealExt (fun k => unpack z (.inr k))) x 17

theorem value_has_factor (z : Fin 33 → ℝ) :
    ∃ h : ℝ[X], h.natDegree ≤ 16 ∧ ∀ x, (oddPoly h).eval x = value z x := by
  obtain ⟨h, hd, he⟩ := sum_has_factor
    (coeffRealExt (fun k => unpack z (.inr k))) 17 le_rfl
  refine ⟨h, hd, fun x => ?_⟩
  rw [oddPoly_eval, value, he]

/-- Append the endpoint 1 to the sixteen interior abscissae. -/
def contact (z : Fin 33 → ℝ) (i : Fin 17) : ℝ :=
  if hi : i.val < 16 then z (node ⟨i.val, hi⟩) else 1

/-- Prescribed contact value, one at even indices and zero at odd indices. -/
def target (i : Fin 17) : ℝ := if i.val % 2 = 0 then 1 else 0

theorem contact_geometry (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100)) :
    StrictMono (contact z) ∧ ∀ i, 0 < contact z i ∧ contact z i ≤ 1 := by
  obtain ⟨hm, hb, _⟩ := geometry_of_mem z hz
  constructor
  · intro i j hij
    change i.val < j.val at hij
    unfold contact
    by_cases hj : j.val < 16
    · have hi := lt_trans hij hj
      rw [dite_eq_left hi, dite_eq_left hj]
      exact hm (show (⟨i.val, hi⟩ : Fin 16) < ⟨j.val, hj⟩ from hij)
    · rw [dite_eq_right hj, dite_eq_left (show i.val < 16 by omega)]
      exact (hb _).2
  · intro i
    unfold contact
    by_cases hi : i.val < 16
    · rw [dite_eq_left hi]
      exact ⟨(hb _).1, (hb _).2.le⟩
    · rw [dite_eq_right hi]
      exact ⟨zero_lt_one, le_rfl⟩

theorem contact_of_zero (z : Fin 33 → ℝ)
    (hF : ∀ r : RowIdx, evalFReal (unpack z) r = 0) (i : Fin 17) :
    value z (contact z i) = target i := by
  let c := coeffRealExt (fun k => unpack z (.inr k))
  by_cases hi : i.val < 16
  · let j : Fin 16 := ⟨i.val, hi⟩
    have h : DyadicChebSums.oddChebValReal (contactTarget j) c (z (node j)) 17 = 0 :=
      hF (.inl (.inl j))
    rw [DyadicChebSums.oddChebValReal_eq_sub_target] at h
    rw [contact, dite_eq_left hi]
    change DyadicChebSums.oddChebValReal 0 c (z (node j)) 17 = _
    rw [DyadicChebSums.oddChebValReal_eq_sub_target, Int.cast_zero, sub_zero, sub_eq_zero.mp h]
    by_cases hj : i.val % 2 = 0 <;> simp [contactTarget, target, j, hj]
  · have h : DyadicChebSums.oddChebValReal endpointTarget c 1 17 = 0 := hF (.inl (.inr ()))
    rw [DyadicChebSums.oddChebValReal_eq_sub_target] at h
    rw [contact, dite_eq_right hi]
    change DyadicChebSums.oddChebValReal 0 c 1 17 = _
    rw [DyadicChebSums.oddChebValReal_eq_sub_target, Int.cast_zero, sub_zero, sub_eq_zero.mp h]
    have he : i.val = 16 := by omega
    norm_num [endpointTarget, target, he]

/-- The basis evaluated at the origin has one negative factor for each
earlier node and one positive factor for each later node. -/
theorem signed_basis_pos {y : Fin 17 → ℝ} (hm : StrictMono y)
    (hp : ∀ i, 0 < y i) (i : Fin 17) :
    0 < (-1 : ℝ) ^ i.val * (Lagrange.basis univ y i).eval 0 := by
  have hf : (univ.erase i).filter (fun j => j < i) = Finset.Iio i := by
    ext j
    simp only [mem_filter, mem_erase, mem_univ, mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.ne, trivial⟩, h⟩⟩
  have hs : (-1 : ℝ) ^ i.val =
      ∏ j ∈ univ.erase i, if j < i then (-1 : ℝ) else 1 := by
    rw [← Finset.prod_filter, hf, Finset.prod_const, Fin.card_Iio]
  rw [hs, Lagrange.basis, eval_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun j hj => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
  · rw [ite_eq_left h, neg_one_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr (sub_pos.mpr (hm h)))
      (neg_lt_zero.mpr (hp j)))
  · rw [ite_eq_right (not_lt.mpr h.le), one_mul]
    exact mul_pos_of_neg_of_neg (inv_neg_iff.mpr (sub_neg.mpr (hm h)))
      (neg_lt_zero.mpr (hp j))

theorem degree_lt_nodes {p : ℝ[X]} (hd : p.natDegree ≤ 16) :
    p.degree < ((univ : Finset (Fin 17)).card : WithBot ℕ) := by
  refine lt_of_le_of_lt degree_le_natDegree ?_
  have h : p.natDegree < (univ : Finset (Fin 17)).card := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le hd
  exact WithBot.coe_lt_coe.mpr h

theorem interpolate_origin {y : Fin 17 → ℝ} (hm : StrictMono y)
    (p : ℝ[X]) (hd : p.natDegree ≤ 16) :
    p.eval 0 = ∑ i, p.eval (y i) * (Lagrange.basis univ y i).eval 0 := by
  have he := Lagrange.eq_interpolate hm.injective.injOn (degree_lt_nodes hd)
  calc
    _ = (Lagrange.interpolate univ y (fun i => p.eval (y i))).eval 0 :=
      congrArg (Polynomial.eval (0 : ℝ)) he
    _ = _ := by
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      simp only [eval_mul, eval_C]

/-- At each contact, the sign makes the required endpoint of [0,1] optimal. -/
theorem term_le (i : Fin 17) {a b x w : ℝ}
    (hx : 0 < x) (hw : 0 < (-1 : ℝ) ^ i.val * w)
    (ha : x * a ∈ Set.Icc (0 : ℝ) 1) (hb : x * b = target i) :
    a * w ≤ b * w := by
  by_cases h : i.val % 2 = 0
  · rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul] at hw
    rw [target, ite_eq_left h] at hb
    exact mul_le_mul_of_nonneg_right
      (le_of_mul_le_mul_left (le_trans ha.2 hb.ge) hx) hw.le
  · have ho : Odd i.val := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp h)
    rw [ho.neg_one_pow, neg_one_mul, neg_pos] at hw
    rw [target, ite_eq_right h] at hb
    exact mul_le_mul_of_nonpos_right
      (le_of_mul_le_mul_left (le_trans hb.le ha.1) hx) hw.le

/-- The 17 contacts bound the derivative of every competitor. Equality forces
all 17 values of the factor and therefore the entire odd polynomial. -/
theorem compare_slopes {x : Fin 17 → ℝ} (hm : StrictMono x)
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1) {h : ℝ[X]} (hd : h.natDegree ≤ 16)
    (hc : ∀ i, (oddPoly h).eval (x i) = target i)
    (g : ℝ[X]) (hg : admissible g) :
    (derivative (oddPoly g)).eval 0 ≤ (derivative (oddPoly h)).eval 0 ∧
    ((derivative (oddPoly g)).eval 0 = (derivative (oddPoly h)).eval 0 → g = h) := by
  let y : Fin 17 → ℝ := fun i => x i ^ 2
  have hy : StrictMono y := fun i j hij =>
    (sq_lt_sq₀ (hx i).1.le (hx j).1.le).mpr (hm hij)
  have hp : ∀ i, 0 < y i := fun i => sq_pos_of_pos (hx i).1
  let w : Fin 17 → ℝ := fun i => (Lagrange.basis univ y i).eval 0
  have hle (i : Fin 17) : g.eval (y i) * w i ≤ h.eval (y i) * w i := by
    have hgi := hg.2 (x i) ⟨(hx i).1.le, (hx i).2⟩
    have hhi := hc i
    rw [oddPoly_eval] at hgi hhi
    exact term_le i (hx i).1 (signed_basis_pos hy hp i) hgi hhi
  rw [slope_eq, slope_eq, interpolate_origin hy g hg.1, interpolate_origin hy h hd]
  refine ⟨Finset.sum_le_sum (fun i _ => hle i), ?_⟩
  intro heq
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hy.injective.injOn
    (degree_lt_nodes hg.1) (degree_lt_nodes hd) ?_
  intro i _
  by_contra hne
  have hw : w i ≠ 0 := by
    intro hz
    have hs : 0 < (-1 : ℝ) ^ i.val * w i := signed_basis_pos hy hp i
    rw [hz, mul_zero] at hs
    exact lt_irrefl _ hs
  have hlt : g.eval (y i) * w i < h.eval (y i) * w i :=
    lt_of_le_of_ne (hle i) (fun he => hne (mul_right_cancel₀ hw he))
  exact (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, hlt⟩).ne heq

/-- The actual system yields the slope comparison at every zero in the
witness cube. Admissibility of the candidate is a separate obligation. -/
theorem comparison_of_zero (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (hF : ∀ r : RowIdx, evalFReal (unpack z) r = 0) :
    ∃ h : ℝ[X], h.natDegree ≤ 16 ∧ (∀ t, (oddPoly h).eval t = value z t) ∧
      ∀ g : ℝ[X], admissible g →
        (derivative (oddPoly g)).eval 0 ≤ (derivative (oddPoly h)).eval 0 ∧
        ((derivative (oddPoly g)).eval 0 = (derivative (oddPoly h)).eval 0 → g = h) := by
  obtain ⟨h, hd, he⟩ := value_has_factor z
  obtain ⟨hm, hx⟩ := contact_geometry z hz
  have hc : ∀ i, (oddPoly h).eval (contact z i) = target i :=
    fun i => (he _).trans (contact_of_zero z hF i)
  exact ⟨h, hd, he, compare_slopes hm hx hd hc⟩

/-- The derivative is even and has degree at most 32. -/
theorem derivative_info {h : ℝ[X]} (hd : h.natDegree ≤ 16) :
    (derivative (oddPoly h)).natDegree ≤ 32 ∧
    ∀ x : ℝ, (derivative (oddPoly h)).eval (-x) = (derivative (oddPoly h)).eval x := by
  constructor
  · have hs : ((X : ℝ[X]) ^ 2).natDegree ≤ 2 := by simp
    have hc : (h.comp (X ^ 2)).natDegree ≤ 16 * 2 :=
      natDegree_comp_le.trans (Nat.mul_le_mul hd hs)
    have ho : (oddPoly h).natDegree ≤ 33 :=
      natDegree_mul_le_of_le natDegree_X_le hc
    exact (natDegree_derivative_le _).trans (Nat.sub_le_sub_right ho 1)
  · intro x
    simp only [oddPoly, derivative_mul, derivative_X, derivative_comp, derivative_X_sq,
      eval_add, eval_mul, eval_comp, eval_pow, eval_X, eval_C, eval_one, neg_sq]
    ring

/-- Transfer stationarity before specializing the length of the Chebyshev sum. -/
theorem derivative_zero_of_sum (p : ℝ[X]) (c : ℕ → ℝ) (n : ℕ) (x : ℝ)
    (he : ∀ t, p.eval t = DyadicChebSums.oddChebValReal 0 c t n)
    (hs : DyadicChebSums.oddChebD1Real c x n = 0) :
    (derivative p).eval x = 0 := by
  have hc := Paper46Deriv.hasDerivAt_congr_fun (g := fun t => p.eval t)
    (Paper46Deriv.hasDerivAt_oddChebValReal 0 c x n) (fun t => (he t).symm)
  exact ((p.hasDerivAt x).unique hc).trans hs

/-- All 16 derivative residuals are actual stationary points. -/
theorem stationary (z : Fin 33 → ℝ) (h : ℝ[X])
    (he : ∀ t, (oddPoly h).eval t = value z t)
    (hF : ∀ r : RowIdx, evalFReal (unpack z) r = 0) (i : Fin 16) :
    (derivative (oddPoly h)).eval (z (node i)) = 0 :=
  derivative_zero_of_sum (oddPoly h) (coeffRealExt (fun k => unpack z (.inr k)))
    17 (unpack z (.inl i)) he (hF (.inr i))

/-- An additional positive stationary point would give 33 distinct roots
of a nonzero polynomial of degree at most 32. -/
theorem critical_points {h : ℝ[X]} (hd : h.natDegree ≤ 16)
    (hend : (oddPoly h).eval 1 = 1) {u : Fin 16 → ℝ}
    (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (hstat : ∀ i, (derivative (oddPoly h)).eval (u i) = 0)
    {x : ℝ} (hx : 0 < x) (hcrit : (derivative (oddPoly h)).eval x = 0) :
    ∃ i, u i = x := by
  classical
  let f : Fin 16 ⊕ Fin 16 → ℝ := Sum.elim u (fun i => -u i)
  have hinj : Function.Injective f := by
    rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (hu.injective he)
    · exact False.elim ((ne_of_gt (lt_trans (neg_lt_zero.mpr (hp j)) (hp i))) he)
    · exact False.elim ((ne_of_lt (lt_trans (neg_lt_zero.mpr (hp i)) (hp j))) he)
    · change -u i = -u j at he
      exact congrArg Sum.inr (hu.injective (neg_injective he))
  let s := univ.image f
  have hcard : s.card = 32 := by
    unfold s
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_sum, Fintype.card_fin]
  obtain ⟨hdeg, heven⟩ := derivative_info hd
  have hmem : x ∈ s := by
    by_contra hn
    have hc : (insert x s).card = 33 := by rw [card_insert_of_notMem hn, hcard]
    have hlt : (derivative (oddPoly h)).degree < ((insert x s).card : WithBot ℕ) := by
      exact lt_of_le_of_lt degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (by rw [hc]; exact Nat.lt_succ_of_le hdeg))
    have hz : derivative (oddPoly h) = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (insert x s) hlt ?_
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hcrit
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        cases i with
        | inl i => exact hstat i
        | inr i => exact (heven (u i)).trans (hstat i)
    have hconst := Polynomial.eq_C_of_derivative_eq_zero hz
    have hzero : (oddPoly h).eval 0 = 0 := by rw [oddPoly_eval, zero_mul]
    rw [hconst, eval_C] at hzero hend
    exact zero_ne_one (hzero.symm.trans hend)
  obtain ⟨i, _, he⟩ := mem_image.mp hmem
  cases i with
  | inl i => exact ⟨i, he⟩
  | inr i => exact False.elim ((ne_of_lt (lt_trans (neg_lt_zero.mpr (hp i)) hx)) he)

/-- Both global extrema on the compact interval are endpoints or contacts. -/
theorem admissible_of_zero (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (hF : ∀ r : RowIdx, evalFReal (unpack z) r = 0)
    (h : ℝ[X]) (hd : h.natDegree ≤ 16)
    (he : ∀ t, (oddPoly h).eval t = value z t) : admissible h := by
  obtain ⟨hm, hb, _⟩ := geometry_of_mem z hz
  have hc (i : Fin 17) : (oddPoly h).eval (contact z i) = target i :=
    (he _).trans (contact_of_zero z hF i)
  have hend : (oddPoly h).eval 1 = 1 := by
    have ha := hc (Fin.last 16)
    norm_num [contact, target] at ha
    exact ha
  have bounds (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
      (hex : IsExtrOn (fun t => (oddPoly h).eval t) (Set.Icc (0 : ℝ) 1) x) :
      (oddPoly h).eval x ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hx.1.eq_or_lt with heq | hx0
    · rw [← heq, oddPoly_eval, zero_mul]
      exact ⟨le_rfl, zero_le_one⟩
    rcases hx.2.eq_or_lt with heq | hx1
    · rw [heq, hend]
      exact ⟨zero_le_one, le_rfl⟩
    have hs := (hex.isLocalExtr (Icc_mem_nhds hx0 hx1)).hasDerivAt_eq_zero
      ((oddPoly h).hasDerivAt x)
    obtain ⟨i, hi⟩ := critical_points hd hend hm (fun j => (hb j).1)
      (stationary z h he hF) hx0 hs
    have hh := hc i.castSucc
    have hnode : contact z i.castSucc = z (node i) := by
      simp only [contact, Fin.val_castSucc, dite_eq_left i.isLt]
    rw [hnode] at hh
    change z (node i) = x at hi
    rw [← hi, hh]
    unfold target
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hn : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hn (oddPoly h).continuousOn
  obtain ⟨b, hb', hmax⟩ := isCompact_Icc.exists_isMaxOn hn (oddPoly h).continuousOn
  refine ⟨hd, ?_⟩
  intro t ht
  exact ⟨(bounds a ha hmin.isExtrOn).1.trans (isMinOn_iff.mp hmin t ht),
    (isMaxOn_iff.mp hmax t ht).trans (bounds b hb' hmax.isExtrOn).2⟩

/-- Conditional only on the integer tests for the supplied witness. -/
theorem optimality_of_rows (hrows : ∀ i : Fin 11, Paper46Scalar.block i) :
    ∃ (z : Fin 33 → ℝ) (h : ℝ[X]),
      z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100) ∧
      (∀ r : RowIdx, evalFReal (unpack z) r = 0) ∧
      (∀ x, (oddPoly h).eval x = value z x) ∧ admissible h ∧
      ∀ g : ℝ[X], admissible g →
        (derivative (oddPoly g)).eval 0 ≤ (derivative (oddPoly h)).eval 0 ∧
        ((derivative (oddPoly g)).eval 0 = (derivative (oddPoly h)).eval 0 → g = h) := by
  obtain ⟨z, ⟨hz, hF⟩, _⟩ := existsUnique_zero_of_blocks hrows
  obtain ⟨h, hd, he, hopt⟩ := comparison_of_zero z hz hF
  exact ⟨z, h, hz, hF, he, admissible_of_zero z hz hF h hd he, hopt⟩

end
end Paper46Rows

end

end Papers.other_five_squarings
