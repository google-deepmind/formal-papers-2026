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


public import Papers.arxiv_2612_17519.Formula
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Algebra.Field.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-!
# Corollaries 1 and 2

* `corollary1`: the formula for `f(ZM(m, n, r))` when `m` is prime, in terms of `σ` and of the
  multiplicative order `d` of `r` modulo `m` (quoted in the paper from Tărnăuceanu; derived here
  from Theorem 1 (ii)).
* `corollary2_isZMTriple`, `corollary2`: Corollary 2 (the triple `(m, d^t, r)` satisfies the
  conditions, and the closed formula for `f`).
* `isZMGroup_zm`: every `ZM(m, n, r)` with the paper's conditions is a ZM-group (all Sylow
  subgroups cyclic), as the paper uses when calling `ZM(m_s, d_s^t, r_s)` a ZM-group.
-/

public section

namespace Papers.arxiv_2612_17519

theorem orderOf_dvd_of_isZMTriple {m n r : ℕ} (hT : IsZMTriple m n r) :
    orderOf (r : ZMod m) ∣ n :=
  orderOf_dvd_of_pow_eq_one (natCast_pow_eq_one hT.pow_modEq_one)

theorem cast_geomS {m n r n₁ : ℕ} (hT : IsZMTriple m n r) (hn₁ : n₁ ∣ n) :
    ((geomS r n (n / n₁) : ℕ) : ZMod m) =
      ∑ i ∈ Finset.range (n / n₁), ((r : ZMod m) ^ n₁) ^ i := by
  rw [geomS, Nat.div_div_self hn₁ hT.n_pos.ne']
  push_cast
  rfl

theorem gcd_geomS_of_dvd {m n r n₁ : ℕ} (hT : IsZMTriple m n r) (hm : m.Prime) (hn₁ : n₁ ∣ n)
    (hd : orderOf (r : ZMod m) ∣ n₁) : m.gcd (geomS r n (n / n₁)) = 1 := by
  have hS := cast_geomS (m := m) hT hn₁
  rw [orderOf_dvd_iff_pow_eq_one.mp hd] at hS
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hS
  refine Nat.Coprime.gcd_eq_one (hm.coprime_iff_not_dvd.mpr fun h ↦ hm.one_lt.ne' ?_)
  rw [← ZMod.natCast_eq_zero_iff, hS, ZMod.natCast_eq_zero_iff] at h
  have h1 := Nat.dvd_gcd (dvd_refl m) (h.trans (Nat.div_dvd_of_dvd hn₁))
  rw [Nat.Coprime.gcd_eq_one hT.coprime_m_n] at h1
  exact Nat.dvd_one.mp h1

theorem gcd_geomS_of_not_dvd {m n r n₁ : ℕ} (hT : IsZMTriple m n r) (hm : m.Prime)
    (hn₁ : n₁ ∣ n) (hd : ¬orderOf (r : ZMod m) ∣ n₁) : m.gcd (geomS r n (n / n₁)) = m := by
  have : Fact m.Prime := ⟨hm⟩
  have hx : (r : ZMod m) ^ n₁ - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hd (orderOf_dvd_of_pow_eq_one h)
  have hg := geom_sum_mul ((r : ZMod m) ^ n₁) (n / n₁)
  rw [← pow_mul, Nat.mul_div_cancel' hn₁, natCast_pow_eq_one hT.pow_modEq_one, sub_self,
    ← cast_geomS hT hn₁] at hg
  refine Nat.gcd_eq_left ((ZMod.natCast_eq_zero_iff _ _).mp ?_)
  exact (mul_eq_zero.mp hg).resolve_right hx

/-- For `m` prime, `gcd(m, (r^n - 1)/(r^{n₁} - 1))` is `1` if `d ∣ n₁` and `m` otherwise, where
`d` is the multiplicative order of `r` modulo `m`. -/
theorem gcd_prime_eq {m n r n₁ : ℕ} (hT : IsZMTriple m n r) (hm : m.Prime) (hn₁ : n₁ ∣ n) :
    m.gcd ((r ^ n - 1) / (r ^ n₁ - 1)) = if orderOf (r : ZMod m) ∣ n₁ then 1 else m := by
  rw [← gcd_geomS hT dvd_rfl hn₁]
  split_ifs with hd
  · exact gcd_geomS_of_dvd hT hm hn₁ hd
  · exact gcd_geomS_of_not_dvd hT hm hn₁ hd

/-- `∑_{a ∣ n, d ∣ a} a = d σ(n/d)`. -/
theorem sum_filter_dvd {n d : ℕ} (hn : n ≠ 0) (hd : 0 < d) (hdn : d ∣ n) :
    ∑ a ∈ n.divisors with d ∣ a, a = d * ArithmeticFunction.sigma 1 (n / d) := by
  rw [ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
  refine Finset.sum_nbij' (· / d) (d * ·) (fun a ha ↦ ?_) (fun b hb ↦ ?_) (fun a ha ↦ ?_)
    (fun b _ ↦ Nat.mul_div_cancel_left b hd) (fun a ha ↦ ?_)
  · obtain ⟨ha, hda⟩ := Finset.mem_filter.mp ha
    obtain ⟨han, -⟩ := Nat.mem_divisors.mp ha
    refine Nat.mem_divisors.mpr ⟨Nat.div_dvd_div hda han, ?_⟩
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hd).ne'
  · obtain ⟨hb, -⟩ := Nat.mem_divisors.mp hb
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn⟩, dvd_mul_right d b⟩
    exact Nat.mul_dvd_of_dvd_div hdn hb
  · exact Nat.mul_div_cancel' (Finset.mem_filter.mp ha).right
  · exact (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).right).symm

theorem sum_prime_eq {m n r : ℕ} (hT : IsZMTriple m n r) (hm : m.Prime) :
    ∑ n₁ ∈ n.divisors, (m : ℝ) * n₁ * (m.gcd ((r ^ n - 1) / (r ^ n₁ - 1)) : ℕ) =
      (m : ℝ) ^ 2 * (ArithmeticFunction.sigma 1 n : ℕ) -
        m * (m - 1) * ∑ n₁ ∈ n.divisors with orderOf (r : ZMod m) ∣ n₁, (n₁ : ℝ) := by
  rw [Finset.sum_filter, ArithmeticFunction.sigma_one_apply, Nat.cast_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  rw [gcd_prime_eq hT hm (Nat.mem_divisors.mp hn₁).left]
  split_ifs <;> push_cast <;> ring

/-- **Corollary 1** (quoted in the paper from Tărnăuceanu; derived here from Theorem 1 (ii)).
If `G ≅ ZM(m, n, r)` with `m` prime, then
`f(G) = (1/(mn)) [(m² + 1) σ(n) - m(m - 1) d σ(n/d)]`, where `d` is the multiplicative order of
`r` modulo `m`. -/
theorem corollary1 {m n r d : ℕ} (hT : IsZMTriple m n r) (hm : m.Prime)
    (hd : orderOf (r : ZMod m) = d) {G : Type*} [Group G] (e : G ≃* ZM m n r) :
    invOrderSum G = 1 / ((m : ℝ) * n) *
      (((m : ℝ) ^ 2 + 1) * (ArithmeticFunction.sigma 1 n : ℕ) -
        m * (m - 1) * d * (ArithmeticFunction.sigma 1 (n / d) : ℕ)) := by
  have hdn := orderOf_dvd_of_isZMTriple hT
  have hd0 : 0 < orderOf (r : ZMod m) := Nat.pos_of_dvd_of_pos hdn hT.n_pos
  have hsum : ∑ n₁ ∈ n.divisors with orderOf (r : ZMod m) ∣ n₁, (n₁ : ℝ) =
      (orderOf (r : ZMod m) : ℝ) * (ArithmeticFunction.sigma 1 (n / orderOf (r : ZMod m)) : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (sum_filter_dvd hT.n_pos.ne' hd0 hdn)
    push_cast at h
    exact h
  rw [theorem1_ii hT e, hm.divisors, Finset.sum_pair hm.one_lt.ne, sum_prime_eq hT hm, hsum,
    ← hd, ArithmeticFunction.sigma_one_apply n, Nat.cast_sum]
  simp only [Nat.gcd_one_left, Nat.cast_one, one_mul, mul_one]
  ring

/-- The hypotheses of Corollary 2 make `(m, d^t, r)` a triple satisfying the paper's conditions
(the first part of the proof of Corollary 2). -/
theorem corollary2_isZMTriple {m r d t : ℕ} (hm : m.Prime) (hm2 : 2 < m) (hr2 : 2 ≤ r)
    (hrm : r ≤ m - 1) (hd : orderOf (r : ZMod m) = d) (hdp : d.Prime) (ht : 0 < t) :
    IsZMTriple m (d ^ t) r := by
  have : Fact m.Prime := ⟨hm⟩
  have hr0 : (r : ZMod m) ≠ 0 := fun h ↦ by
    have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff r m).mp h) (by omega)
    omega
  have hdm : d ∣ m - 1 := hd ▸ ZMod.orderOf_dvd_card_sub_one hr0
  have hcop : Nat.Coprime m d := (Nat.coprime_primes hm hdp).mpr fun h ↦ by
    have := Nat.le_of_dvd (by omega) hdm
    omega
  have hsub : (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) := by omega
  refine ⟨hm.pos, pow_pos hdp.pos t, Nat.Coprime.pow_right t hcop, ?_, ?_⟩
  · rw [hsub, Int.gcd_natCast_natCast]
    refine Nat.Coprime.gcd_eq_one (hm.coprime_iff_not_dvd.mpr fun h ↦ ?_)
    have := Nat.eq_zero_of_dvd_of_lt h (by omega)
    omega
  · refine (ZMod.natCast_eq_natCast_iff _ _ m).mp ?_
    rw [Nat.cast_pow, Nat.cast_one]
    exact orderOf_dvd_iff_pow_eq_one.mp (hd ▸ dvd_pow_self d ht.ne')

/-- **Corollary 2.** Let `m > 2` be prime, `2 ≤ r ≤ m - 1`, let the multiplicative order `d` of
`r` modulo `m` be prime, and `n = d^t` with `t ≥ 1`. If `G ≅ ZM(m, n, r)`, then
`f(G) = (1/(m d^t)) [(m² + 1)(d^{t+1} - 1)/(d - 1) - m(m - 1) d (d^t - 1)/(d - 1)]`. -/
theorem corollary2 {m r d t : ℕ} (hm : m.Prime) (hm2 : 2 < m) (hr2 : 2 ≤ r) (hrm : r ≤ m - 1)
    (hd : orderOf (r : ZMod m) = d) (hdp : d.Prime) (ht : 0 < t) {G : Type*} [Group G]
    (e : G ≃* ZM m (d ^ t) r) :
    invOrderSum G = cor2Expr m d t := by
  rw [corollary1 (corollary2_isZMTriple hm hm2 hr2 hrm hd hdp ht) hm hd e]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hd1 : (d : ℝ) ≠ 1 := by exact_mod_cast hdp.one_lt.ne'
  rw [pow_succ d s, Nat.mul_div_cancel _ hdp.pos, ← pow_succ,
    ArithmeticFunction.sigma_one_apply_prime_pow hdp,
    ArithmeticFunction.sigma_one_apply_prime_pow hdp, cor2Expr]
  push_cast
  rw [geom_sum_eq hd1, geom_sum_eq hd1]
  ring

/-- Every `ZM(m, n, r)` with the paper's conditions is a ZM-group: it is finite and all its
Sylow subgroups are cyclic. -/
theorem isZMGroup_zm {m n r : ℕ} (hT : IsZMTriple m n r) : IsZMGroup (ZM m n r) := by
  have : NeZero m := ⟨hT.m_pos.ne'⟩
  have : NeZero n := ⟨hT.n_pos.ne'⟩
  have hr := natCast_pow_eq_one hT.pow_modEq_one
  let e := zmMulEquiv (n := n) hr rfl
  have hcop :
      (Nat.card (Multiplicative (ZMod m))).Coprime (Nat.card (Multiplicative (ZMod n))) := by
    rw [card_multiplicative_zmod, card_multiplicative_zmod]
    exact hT.coprime_m_n
  have : IsZGroup (Model m n (r : ZMod m) hr) :=
    isZGroup_of_coprime SemidirectProduct.range_inl_eq_ker_rightHom.ge hcop
  exact ⟨Finite.of_equiv _ e.symm.toEquiv, IsZGroup.of_injective (f := e.toMonoidHom) e.injective⟩

end Papers.arxiv_2612_17519
