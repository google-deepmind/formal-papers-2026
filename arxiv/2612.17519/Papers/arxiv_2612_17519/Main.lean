/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "An answer regarding the
   sum of inverses of subgroup orders in finite groups", arXiv:2612.17519 (v1),
   https://arxiv.org/abs/2612.17519.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2612_17519.Corollaries
public import Papers.arxiv_2612_17519.Limit
public import Papers.arxiv_2612_17519.Remarks

import Mathlib.Algebra.Group.ULift
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Topology.Order.OrderClosed

/-!
# Conjecture 1 (proved)

Tărnăuceanu's conjecture, proved in the paper: there is no constant `c > 1` with `f(G) > c` for
all finite non-cyclic groups `G` (`conjecture1`). The proof follows the paper:

* for every `N` there are primes `d ≥ N` and `m > d` with `d ∣ m - 1` (Dirichlet's theorem for
  the progression `1 mod d`, `Nat.exists_prime_gt_modEq_one`): `exists_prime_pair`;
* by Cauchy's theorem in `(ℤ/m)ˣ` there is `r` with `2 ≤ r ≤ m - 1` of multiplicative order `d`
  modulo `m`: `exists_r_orderOf`;
* `1 < (m + 1) d / (m (d - 1)) < c` once `d` is large: `limit_bounds`;
* by Proposition 1, `f(ZM(m, d^t, r))` lies in `(1, c)` for large `t`, and these groups are
  non-cyclic ZM-groups: `exists_zm_between`.
-/

public section

namespace Papers.arxiv_2612_17519

open Filter Topology Multiplicative SemidirectProduct

/-- The model `ℤ/m ⋊ ℤ/n` is not cyclic (not even commutative) when `u ≠ 1`. -/
theorem not_isCyclic_model {m n : ℕ} [NeZero n] {u : ZMod m} (hu : u ^ n = 1) (hu1 : u ≠ 1) :
    ¬IsCyclic (Model m n u hu) := by
  intro h
  obtain ⟨g, hg⟩ := exists_zpow_surjective (Model m n u hu)
  have hc : ∀ x y : Model m n u hu, x * y = y * x := fun x y ↦ by
    obtain ⟨i, rfl⟩ := hg x
    obtain ⟨j, rfl⟩ := hg y
    exact zpow_mul_comm g i j
  have h1 := congrArg SemidirectProduct.left
    (hc (inr (ofAdd (1 : ZMod n))) (inl (ofAdd (1 : ZMod m))))
  simp only [mul_left, left_inr, left_inl, right_inl, right_inr, one_mul, map_one,
    zmAct_apply, toAdd_ofAdd, mul_one, EmbeddingLike.apply_eq_iff_eq] at h1
  rw [pow_val_one hu] at h1
  exact hu1 h1

theorem not_isCyclic_zm {m n r : ℕ} (hT : IsZMTriple m n r) (hr1 : (r : ZMod m) ≠ 1) :
    ¬IsCyclic (ZM m n r) := by
  have : NeZero m := ⟨hT.m_pos.ne'⟩
  have : NeZero n := ⟨hT.n_pos.ne'⟩
  have hr := natCast_pow_eq_one hT.pow_modEq_one
  rw [MulEquiv.isCyclic (zmMulEquiv hr rfl)]
  exact not_isCyclic_model hr hr1

/-- For every `N` there are primes `d ≥ N` and `m > d` with `d ∣ m - 1` (Dirichlet). -/
theorem exists_prime_pair (N : ℕ) :
    ∃ d m : ℕ, d.Prime ∧ m.Prime ∧ N ≤ d ∧ d < m ∧ d ∣ m - 1 := by
  obtain ⟨d, hNd, hd⟩ := Nat.exists_infinite_primes N
  obtain ⟨m, hm, hdm, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := d) d hd.ne_zero
  exact ⟨d, m, hd, hm, hNd, hdm, (Nat.modEq_iff_dvd' hm.one_lt.le).mp hmod.symm⟩

/-- Cauchy's theorem in `(ℤ/m)ˣ`: if `d` is a prime divisor of `m - 1` (`m` prime), some `r`
with `2 ≤ r ≤ m - 1` has multiplicative order `d` modulo `m`. -/
theorem exists_r_orderOf {m d : ℕ} (hm : m.Prime) (hd : d.Prime) (hdm : d ∣ m - 1) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ m - 1 ∧ orderOf (r : ZMod m) = d := by
  have : Fact m.Prime := ⟨hm⟩
  have : Fact d.Prime := ⟨hd⟩
  have hcard : d ∣ Nat.card (ZMod m)ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
    exact hdm
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' d hcard
  have hord : orderOf (((x : ZMod m).val : ℕ) : ZMod m) = d := by
    rw [ZMod.natCast_zmod_val, orderOf_units, hx]
  refine ⟨(x : ZMod m).val, ?_, ?_, hord⟩
  · by_contra hlt
    rcases (by omega : (x : ZMod m).val = 0 ∨ (x : ZMod m).val = 1) with hv | hv
    · exact x.ne_zero ((ZMod.val_eq_zero _).mp hv)
    · rw [hv, Nat.cast_one, orderOf_one] at hord
      exact hd.one_lt.ne hord
  · have := ZMod.val_lt (x : ZMod m)
    omega

/-- If `d > 2/(c - 1) + 1` and `2 ≤ d < m`, then `1 < (m + 1) d / (m (d - 1)) < c`. -/
theorem limit_bounds {c : ℝ} (hc : 1 < c) {m d : ℕ} (hd2 : 2 ≤ d) (hdm : d < m)
    (hN : 2 / (c - 1) + 1 < d) :
    1 < ((m : ℝ) + 1) * d / ((m : ℝ) * (d - 1)) ∧ ((m : ℝ) + 1) * d / ((m : ℝ) * (d - 1)) < c := by
  have hd1 : (1 : ℝ) < d := Nat.one_lt_cast.mpr (by omega)
  have hdm' : (d : ℝ) < m := Nat.cast_lt.mpr hdm
  have hm0 : (0 : ℝ) < m := by linarith
  have hpos : (0 : ℝ) < (m : ℝ) * (d - 1) := mul_pos hm0 (by linarith)
  have hcd : 2 < ((d : ℝ) - 1) * (c - 1) :=
    (div_lt_iff₀ (by linarith)).mp (by linarith)
  constructor
  · rw [one_lt_div hpos]
    nlinarith
  · rw [div_lt_iff₀ hpos]
    nlinarith [mul_lt_mul_of_pos_left hcd hm0]

/-- The heart of the proof of Conjecture 1: for every `c > 1` there is a non-cyclic ZM-group
`G = ZM(m, d^t, r)` with `1 < f(G) < c`. -/
theorem exists_zm_between {c : ℝ} (hc : 1 < c) :
    ∃ m n r : ℕ, IsZMTriple m n r ∧ IsZMGroup (ZM m n r) ∧ ¬IsCyclic (ZM m n r) ∧
      1 < invOrderSum (ZM m n r) ∧ invOrderSum (ZM m n r) < c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (c - 1) + 1)
  obtain ⟨d, m, hd, hm, hNd, hdm, hdvd⟩ := exists_prime_pair N
  obtain ⟨r, hr2, hrm, hord⟩ := exists_r_orderOf hm hd hdvd
  obtain ⟨hL1, hLc⟩ := limit_bounds hc hd.two_le hdm (hN.trans_le (Nat.cast_le.mpr hNd))
  have hev := (proposition1 hm.pos hd.one_lt).eventually (Ioo_mem_nhds hL1 hLc)
  obtain ⟨t, ht1, ht⟩ := ((eventually_ge_atTop 1).and hev).exists
  obtain ⟨hf1, hfc⟩ := Set.mem_Ioo.mp ht
  have hm2 : 2 < m := by
    have := hd.two_le
    omega
  have hT := corollary2_isZMTriple hm hm2 hr2 hrm hord hd (by omega : 0 < t)
  have hf := corollary2 hm hm2 hr2 hrm hord hd (by omega : 0 < t) (MulEquiv.refl _)
  have hr1 : (r : ZMod m) ≠ 1 := fun h ↦ by
    rw [h, orderOf_one] at hord
    exact hd.one_lt.ne hord
  refine ⟨m, d ^ t, r, hT, isZMGroup_zm hT, not_isCyclic_zm hT hr1, ?_, ?_⟩
  · rw [hf]
    exact hf1
  · rw [hf]
    exact hfc

universe u

/-- **Conjecture 1** (Tărnăuceanu; proved in the paper). There is no constant `c > 1` such that
`f(G) > c` for all finite non-cyclic groups `G`. (The statement quantifies over groups in an
arbitrary universe `u`.) -/
theorem conjecture1 :
    ¬∃ c : ℝ, 1 < c ∧ ∀ (G : Type u) [Group G] [Finite G], ¬IsCyclic G → c < invOrderSum G := by
  rintro ⟨c, hc, h⟩
  obtain ⟨m, n, r, -, hZM, hnc, -, hlt⟩ := exists_zm_between hc
  have := hZM.finite
  let e : ULift.{u} (ZM m n r) ≃* ZM m n r := MulEquiv.ulift
  have h1 := h (ULift.{u} (ZM m n r)) ((MulEquiv.isCyclic e).not.mpr hnc)
  rw [invOrderSum_congr e] at h1
  exact lt_asymm h1 hlt

/-- Non-vacuity: `2` has multiplicative order `2` modulo `3`. -/
theorem orderOf_two_zmod_three : orderOf ((2 : ℕ) : ZMod 3) = 2 :=
  orderOf_eq_prime (by decide) (by decide)

/-- Non-vacuity of Corollary 1: its hypotheses hold for `ZM(3, 2, 2) ≅ S₃`. -/
example : invOrderSum (ZM 3 2 2) = 1 / ((3 : ℝ) * 2) * (((3 : ℝ) ^ 2 + 1) *
    (ArithmeticFunction.sigma 1 2 : ℕ) - 3 * (3 - 1) * (2 : ℕ) *
    (ArithmeticFunction.sigma 1 (2 / 2) : ℕ)) :=
  corollary1 isZMTriple_3_2_2 Nat.prime_three orderOf_two_zmod_three (MulEquiv.refl _)

/-- Non-vacuity of Corollary 2: its hypotheses hold for `m = 3`, `r = 2`, `d = 2`, `t = 1`. -/
example : invOrderSum (ZM 3 (2 ^ 1) 2) = cor2Expr 3 2 1 :=
  corollary2 Nat.prime_three (by norm_num) le_rfl (by norm_num) orderOf_two_zmod_three
    Nat.prime_two one_pos (MulEquiv.refl _)

end Papers.arxiv_2612_17519
