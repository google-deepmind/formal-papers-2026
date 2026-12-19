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

public import Papers.arxiv_2612_17519.Count
public import Papers.arxiv_2612_17519.Model
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Theorem 1 (ii): the formula for `f(ZM(m, n, r))`

Theorem 1 of the paper has two sentences; we call them Theorem 1 (i) (`f(G) ≤ 2` implies that
`G` is a ZM-group; not formalized) and Theorem 1 (ii) (the "Moreover" formula for
`f(ZM(m, n, r))`).
The paper quotes Theorem 1 (ii) from Tărnăuceanu's paper without proof. We prove it here by
counting the subgroups of the model `ℤ/m ⋊ ℤ/n` of `ZM(m, n, r)` (see `Model.lean`).

A subgroup `H` is determined by `B = H ∩ ⟨a⟩`, of some order `d ∣ m`, and by its image in
`ℤ/n`, of some order `e ∣ n`; then `|H| = de`. The subgroups with given `(d, e)` are counted
with `card_isCls_mul_card` (`Count.lean`): there are `gcd(m/d, S_e)` of them, where
`S_e = ∑_{i < e} (r^{n/e})^i`. Substituting `m₁ = m/d`, `n₁ = n/e` gives the paper's formula,
since `S_e = (r^n - 1)/(r^{n₁} - 1)`.
-/

public section

namespace Papers.arxiv_2612_17519

open Multiplicative SemidirectProduct Subgroup

theorem card_multiplicative_zmod (k : ℕ) : Nat.card (Multiplicative (ZMod k)) = k := by
  rw [Nat.card_congr toAdd, Nat.card_zmod]

section model

variable {m n : ℕ} [NeZero n] {u : ZMod m} {hu : u ^ n = 1}

theorem right_pow_eq (y : Model m n u hu) (k : ℕ) : (y ^ k).right = rightHom y ^ k :=
  map_pow (rightHom : Model m n u hu →* _) y k

/-- The `ℤ/m`-coordinate of a power: `(x, q)^k = ((∑_{i<k} u^{q^i}) x, q^k)`. -/
theorem toAdd_pow_left (y : Model m n u hu) (k : ℕ) :
    toAdd (y ^ k).left =
      (∑ i ∈ Finset.range k, u ^ ZMod.val (toAdd (rightHom y ^ i))) * toAdd y.left := by
  induction k with
  | zero => rw [pow_zero, one_left, toAdd_one, Finset.sum_range_zero, zero_mul]
  | succ k ih =>
    rw [pow_succ, mul_left, toAdd_mul, ih, zmAct_apply, toAdd_ofAdd, right_pow_eq,
      Finset.sum_range_succ, add_mul]

variable (hu) in
/-- `B_d = {x ∈ ⟨a⟩ : x^d = 1}`, the subgroup of order `d` of `⟨a⟩ ≅ ℤ/m` (for `d ∣ m`). -/
@[expose] def bSub (d : ℕ) : Subgroup (Model m n u hu) :=
  (powMonoidHom d : Multiplicative (ZMod m) →* Multiplicative (ZMod m)).ker.map inl

theorem mem_bSub {d : ℕ} {x : Model m n u hu} :
    x ∈ bSub hu d ↔ rightHom x = 1 ∧ x ^ d = 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨rightHom_inl y, ?_⟩
    rw [← map_pow, ← powMonoidHom_apply, MonoidHom.mem_ker.mp hy, map_one]
  · rintro ⟨h1, h2⟩
    have hx : x ∈ (inl : Multiplicative (ZMod m) →* Model m n u hu).range := by
      rw [range_inl_eq_ker_rightHom]
      exact h1
    obtain ⟨y, rfl⟩ := hx
    refine ⟨y, ?_, rfl⟩
    refine (MonoidHom.mem_ker (f := (powMonoidHom d : Multiplicative (ZMod m) →* _))).mpr ?_
    rw [powMonoidHom_apply]
    apply inl_injective (φ := zmAct m n u hu)
    rw [map_pow, h2, map_one]

instance bSub_normal (d : ℕ) : (bSub hu d).Normal :=
  ⟨fun x hx g ↦ by
    obtain ⟨h1, h2⟩ := mem_bSub.mp hx
    refine mem_bSub.mpr ⟨?_, ?_⟩
    · rw [map_mul, map_mul, h1, mul_one, map_inv, mul_inv_cancel]
    · rw [conj_pow, h2, mul_one, mul_inv_cancel]⟩

theorem bSub_le_ker (d : ℕ) : bSub hu d ≤ (rightHom : Model m n u hu →* _).ker :=
  fun _ hx ↦ MonoidHom.mem_ker.mpr (mem_bSub.mp hx).left

theorem card_bSub [NeZero m] {d : ℕ} (hd : d ∣ m) : Nat.card (bSub hu d) = d := by
  rw [bSub, Subgroup.card_map_of_injective inl_injective, IsCyclic.card_powMonoidHom_ker,
    card_multiplicative_zmod, Nat.gcd_eq_right hd]

theorem card_ker_rightHom : Nat.card (rightHom : Model m n u hu →* _).ker = m := by
  rw [← range_inl_eq_ker_rightHom, MonoidHom.range_eq_map,
    Subgroup.card_map_of_injective inl_injective, Subgroup.card_top, card_multiplicative_zmod]

end model

/-- The generator `n/e` of the subgroup of order `e` of `ℤ/n`. -/
@[expose] def gElt (n e : ℕ) : Multiplicative (ZMod n) := ofAdd ((n / e : ℕ) : ZMod n)

theorem orderOf_gElt {n e : ℕ} [NeZero n] (he : e ∣ n) : orderOf (gElt n e) = e := by
  rw [gElt, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ (NeZero.ne n),
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd he), Nat.div_div_self he (NeZero.ne n)]

theorem gElt_pow_orderOf {n e : ℕ} [NeZero n] (he : e ∣ n) : gElt n e ^ e = 1 := by
  have h := pow_orderOf_eq_one (gElt n e)
  rwa [orderOf_gElt he] at h

theorem val_gElt_pow {n e : ℕ} [NeZero n] (he : e ∣ n) {i : ℕ} (hi : i < e) :
    ZMod.val (toAdd (gElt n e ^ i)) = i * (n / e) := by
  have hpos : 0 < n / e :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) he) (Nat.pos_of_dvd_of_pos he (NeZero.pos n))
  have hlt : i * (n / e) < n :=
    calc i * (n / e) < e * (n / e) := Nat.mul_lt_mul_of_pos_right hi hpos
      _ = n := Nat.mul_div_cancel' he
  rw [gElt, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul, ZMod.val_natCast,
    Nat.mod_eq_of_lt hlt]

/-- `S_e = ∑_{i < e} (r^{n/e})^i`. -/
@[expose] def geomS (r n e : ℕ) : ℕ := ∑ i ∈ Finset.range e, (r ^ (n / e)) ^ i

section count

variable {m n r : ℕ} [NeZero n] (hr : (r : ZMod m) ^ n = 1)

theorem sum_gElt {e : ℕ} (he : e ∣ n) :
    ∑ i ∈ Finset.range e, (r : ZMod m) ^ ZMod.val (toAdd (gElt n e ^ i)) =
      (geomS r n e : ZMod m) := by
  rw [geomS, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [val_gElt_pow he (Finset.mem_range.mp hi), Nat.cast_pow, Nat.cast_pow, ← pow_mul,
    Nat.mul_comm i]

theorem pow_eq_inl {e : ℕ} (he : e ∣ n) {y : Model m n (r : ZMod m) hr}
    (hy : rightHom y = gElt n e) : y ^ e = inl (y.left ^ geomS r n e) := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [left_inl]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow_left, hy, sum_gElt he, toAdd_pow, nsmul_eq_mul]
  · rw [right_inl, right_pow_eq, hy, gElt_pow_orderOf he]

theorem isLift_iff {d e : ℕ} (he : e ∣ n) {y : Model m n (r : ZMod m) hr} :
    IsLift rightHom (bSub hr d) (gElt n e) y ↔
      rightHom y = gElt n e ∧ y.left ^ (d * geomS r n e) = 1 := by
  constructor
  · rintro ⟨hmap, hpow⟩
    refine ⟨hmap, ?_⟩
    rw [orderOf_gElt he, pow_eq_inl hr he hmap] at hpow
    obtain ⟨_, h2⟩ := mem_bSub.mp hpow
    rw [Nat.mul_comm, pow_mul]
    apply inl_injective (φ := zmAct m n (r : ZMod m) hr)
    rw [map_pow, map_one]
    exact h2
  · rintro ⟨hmap, hpow⟩
    refine ⟨hmap, ?_⟩
    rw [orderOf_gElt he, pow_eq_inl hr he hmap]
    refine mem_bSub.mpr ⟨rightHom_inl _, ?_⟩
    rw [← map_pow, ← pow_mul, Nat.mul_comm, hpow, map_one]

/-- The lifts of `gElt n e` are the `(x, n/e)` with `x^{d S_e} = 1`. -/
@[expose] def liftEquivKer {d e : ℕ} (he : e ∣ n) :
    {y // IsLift rightHom (bSub hr d) (gElt n e) y} ≃
      (powMonoidHom (d * geomS r n e) :
        Multiplicative (ZMod m) →* Multiplicative (ZMod m)).ker where
  toFun y := ⟨y.val.left, by
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    exact ((isLift_iff hr he).mp y.prop).right⟩
  invFun x := ⟨⟨x.val, gElt n e⟩, (isLift_iff hr he).mpr ⟨rfl, by
    have hx := (MonoidHom.mem_ker
      (f := (powMonoidHom (d * geomS r n e) : Multiplicative (ZMod m) →* _))).mp x.prop
    rwa [powMonoidHom_apply] at hx⟩⟩
  left_inv y := Subtype.ext (SemidirectProduct.ext rfl ((isLift_iff hr he).mp y.prop).left.symm)
  right_inv _ := rfl

theorem card_isLift [NeZero m] {d e : ℕ} (he : e ∣ n) :
    Nat.card {y // IsLift rightHom (bSub hr d) (gElt n e) y} = m.gcd (d * geomS r n e) := by
  rw [Nat.card_congr (liftEquivKer hr he), IsCyclic.card_powMonoidHom_ker,
    card_multiplicative_zmod]

/-- There are `gcd(m/d, S_e)` subgroups `H` with `H ∩ ⟨a⟩ = B_d` and image `⟨n/e⟩`. -/
theorem card_isCls [NeZero m] {d e : ℕ} (hd : d ∣ m) (he : e ∣ n) :
    Nat.card {H // IsCls rightHom (bSub hr d) (gElt n e) H} = (m / d).gcd (geomS r n e) := by
  have h1 := card_isCls_mul_card rightHom (bSub hr d) (gElt n e) (bSub_le_ker d)
  rw [card_bSub hd, card_isLift hr he] at h1
  have h2 := Nat.gcd_mul_left d (m / d) (geomS r n e)
  rw [Nat.mul_div_cancel' hd] at h2
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos m)
  exact Nat.eq_of_mul_eq_mul_left hdpos (by rw [Nat.mul_comm, h1, h2])

end count

section classify

variable {m n : ℕ} [NeZero m] [NeZero n] {u : ZMod m} {hu : u ^ n = 1}

theorem eq_bSub {d : ℕ} (hd : d ∣ m) {K : Subgroup (Model m n u hu)}
    (hK : K ≤ (rightHom : Model m n u hu →* _).ker) (hc : Nat.card K = d) : K = bSub hu d := by
  refine Subgroup.eq_of_le_of_card_ge (fun x hx ↦ mem_bSub.mpr ⟨MonoidHom.mem_ker.mp (hK hx), ?_⟩)
    (by rw [card_bSub hd, hc])
  rw [← hc]
  exact orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard K hx)

theorem eq_zpowers_gElt {e : ℕ} (he : e ∣ n) {K : Subgroup (Multiplicative (ZMod n))}
    (hc : Nat.card K = e) : K = zpowers (gElt n e) := by
  rw [IsCyclic.subgroup_eq_iff_card_eq, hc, Nat.card_zpowers, orderOf_gElt he]

/-- The type `(|H ∩ ⟨a⟩|, |image of H in ℤ/n|)` of a subgroup `H` of the model. -/
@[expose] noncomputable def clsType (H : Subgroup (Model m n u hu)) : ℕ × ℕ :=
  (Nat.card (H ⊓ (rightHom : Model m n u hu →* _).ker : Subgroup _), Nat.card (H.map rightHom))

theorem clsType_eq_iff {d e : ℕ} (hd : d ∣ m) (he : e ∣ n) (H : Subgroup (Model m n u hu)) :
    clsType H = (d, e) ↔ IsCls rightHom (bSub hu d) (gElt n e) H := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ⟨eq_bSub hd inf_le_right h1, eq_zpowers_gElt he h2⟩
  · rintro ⟨h1, h2⟩
    rw [clsType, h1, h2, card_bSub hd, Nat.card_zpowers, orderOf_gElt he]

theorem clsType_mem (H : Subgroup (Model m n u hu)) :
    clsType H ∈ m.divisors ×ˢ n.divisors := by
  have h1 : Nat.card (H ⊓ (rightHom : Model m n u hu →* _).ker : Subgroup _) ∣ m :=
    (Subgroup.card_dvd_of_le inf_le_right).trans (dvd_of_eq card_ker_rightHom)
  have h2 : Nat.card (H.map rightHom) ∣ n :=
    (Subgroup.card_subgroup_dvd_card _).trans (dvd_of_eq (card_multiplicative_zmod n))
  exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h1, NeZero.ne m⟩,
    Nat.mem_divisors.mpr ⟨h2, NeZero.ne n⟩⟩

omit [NeZero m] in
theorem card_eq_of_clsType {d e : ℕ} {H : Subgroup (Model m n u hu)}
    (h : clsType H = (d, e)) : Nat.card H = d * e := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [card_eq_card_inf_ker_mul rightHom H, h1, h2]

end classify

section sum

variable {m n r : ℕ} [NeZero m] [NeZero n] (hr : (r : ZMod m) ^ n = 1)

theorem sum_fiber [Fintype (Subgroup (Model m n (r : ZMod m) hr))] {d e : ℕ} (hd : d ∣ m)
    (he : e ∣ n) :
    ∑ H ∈ Finset.univ.filter (fun H : Subgroup (Model m n (r : ZMod m) hr) ↦ clsType H = (d, e)),
      1 / (Nat.card H : ℝ) = ((m / d).gcd (geomS r n e) : ℝ) / ((d : ℝ) * e) := by
  classical
  have h1 : ∑ H ∈ Finset.univ.filter (fun H : Subgroup (Model m n (r : ZMod m) hr) ↦
      clsType H = (d, e)), 1 / (Nat.card H : ℝ) =
      ∑ _H ∈ Finset.univ.filter (fun H : Subgroup (Model m n (r : ZMod m) hr) ↦
        clsType H = (d, e)), 1 / ((d : ℝ) * e) :=
    Finset.sum_congr rfl fun H hH ↦ by
      rw [card_eq_of_clsType (Finset.mem_filter.mp hH).right, Nat.cast_mul]
  have h2 : (Finset.univ.filter (fun H : Subgroup (Model m n (r : ZMod m) hr) ↦
      clsType H = (d, e))).card = (m / d).gcd (geomS r n e) := by
    rw [Finset.filter_congr fun H _ ↦ clsType_eq_iff hd he H, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, card_isCls hr hd he]
  rw [h1, Finset.sum_const, nsmul_eq_mul, h2, mul_one_div]

/-- `f` of the model, as a sum over the types `(d, e)` of subgroups. -/
theorem invOrderSum_model :
    invOrderSum (Model m n (r : ZMod m) hr) =
      ∑ d ∈ m.divisors, ∑ e ∈ n.divisors, ((m / d).gcd (geomS r n e) : ℝ) / ((d : ℝ) * e) := by
  classical
  have := Fintype.ofFinite (Subgroup (Model m n (r : ZMod m) hr))
  rw [invOrderSum_eq_sum, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (g := clsType) fun H _ ↦ clsType_mem H]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨d, e⟩ := p
  obtain ⟨hd, he⟩ := Finset.mem_product.mp hp
  exact sum_fiber hr (Nat.mem_divisors.mp hd).left (Nat.mem_divisors.mp he).left

end sum

/-- The paper's standing conditions force `m = 1` when `r ≤ 1`. -/
theorem m_eq_one_of_le_one {m n r : ℕ} (hT : IsZMTriple m n r) (hr : r ≤ 1) : m = 1 := by
  interval_cases r
  · have h := hT.pow_modEq_one
    rw [zero_pow hT.n_pos.ne'] at h
    exact Nat.dvd_one.mp ((Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp h)
  · have h := hT.coprime_m_r_sub_one
    rw [Nat.cast_one, sub_self, Int.gcd_zero_right, Int.natAbs_natCast] at h
    exact h

theorem gcd_geomS {m n r m₁ n₁ : ℕ} (hT : IsZMTriple m n r) (hm₁ : m₁ ∣ m) (hn₁ : n₁ ∣ n) :
    m₁.gcd (geomS r n (n / n₁)) = m₁.gcd ((r ^ n - 1) / (r ^ n₁ - 1)) := by
  rcases le_or_gt r 1 with hr | hr
  · have h1 : m₁ = 1 := by
      have h := hm₁
      rw [m_eq_one_of_le_one hT hr] at h
      exact Nat.dvd_one.mp h
    rw [h1, Nat.gcd_one_left, Nat.gcd_one_left]
  · have hn₁pos : n₁ ≠ 0 := (Nat.pos_of_dvd_of_pos hn₁ hT.n_pos).ne'
    have h2 : 2 ≤ r ^ n₁ := hr.trans_le (Nat.le_self_pow hn₁pos r)
    rw [geomS, Nat.div_div_self hn₁ hT.n_pos.ne', Nat.geomSum_eq h2, ← pow_mul,
      Nat.mul_div_cancel' hn₁]

/-- One summand of the formula after the substitution `d = m/m₁`, `e = n/n₁`. -/
theorem summand_eq {m n r m₁ n₁ : ℕ} (hT : IsZMTriple m n r) (hm₁ : m₁ ∣ m) (hn₁ : n₁ ∣ n) :
    ((m / (m / m₁)).gcd (geomS r n (n / n₁)) : ℝ) / (((m / m₁ : ℕ) : ℝ) * (n / n₁ : ℕ)) =
      1 / ((m : ℝ) * n) * ((m₁ : ℝ) * n₁ * (m₁.gcd ((r ^ n - 1) / (r ^ n₁ - 1)) : ℕ)) := by
  have hm₁0 : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hm₁ hT.m_pos).ne'
  have hn₁0 : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hn₁ hT.n_pos).ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.m_pos.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.n_pos.ne'
  rw [Nat.div_div_self hm₁ hT.m_pos.ne', gcd_geomS hT hm₁ hn₁, Nat.cast_div hm₁ hm₁0,
    Nat.cast_div hn₁ hn₁0]
  field_simp

/-- **Theorem 1 (ii)** (quoted in the paper from Tărnăuceanu; proved here). For a group
`G ≅ ZM(m, n, r)` (with the paper's conditions on `(m, n, r)`),
`f(G) = (1/(mn)) ∑_{m₁ ∣ m, n₁ ∣ n} m₁ n₁ gcd(m₁, (r^n - 1)/(r^{n₁} - 1))`.

The quotient `(r^n - 1)/(r^{n₁} - 1)` is natural-number division; it is exact when `r ≥ 2`, and
when `r ≤ 1` the conditions force `m = 1`, so that every `gcd(m₁, ·)` is `1`. -/
theorem theorem1_ii {m n r : ℕ} (hT : IsZMTriple m n r) {G : Type*} [Group G]
    (e : G ≃* ZM m n r) :
    invOrderSum G = 1 / ((m : ℝ) * n) *
      ∑ m₁ ∈ m.divisors, ∑ n₁ ∈ n.divisors,
        (m₁ : ℝ) * n₁ * (m₁.gcd ((r ^ n - 1) / (r ^ n₁ - 1)) : ℕ) := by
  have : NeZero m := ⟨hT.m_pos.ne'⟩
  have : NeZero n := ⟨hT.n_pos.ne'⟩
  have hr := natCast_pow_eq_one hT.pow_modEq_one
  rw [invOrderSum_congr (e.trans (zmMulEquiv hr rfl)), invOrderSum_model hr,
    ← Nat.sum_div_divisors m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  rw [← Nat.sum_div_divisors n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  exact summand_eq hT (Nat.mem_divisors.mp hm₁).left (Nat.mem_divisors.mp hn₁).left

end Papers.arxiv_2612_17519
