/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Asgharzadeh, Elham Mahdavi,
   "Eggert's formula", arXiv:2612.28571 (v1), https://arxiv.org/abs/2612.28571. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_28571.Derivation
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# The socle, the subspace `Z`, and Lemma 1.3 (abstract form)

Let `R` be a commutative algebra over a field `K` of prime characteristic `p` and `A` an ideal
of `R` (in the paper, `R = K ⊕ A` is the unitization of the nilpotent algebra `A`).

* `soc K A`: the socle `S = Soc(A) = {a ∈ A : aA = 0}` as a `K`-subspace.
* `zSub K p A`: the subspace `Z = {z ∈ A : zᵖ ∈ S}`.
* `Admissible K p A u x D`: the properties of the derivation `D = D_x` of the paper that the
  proofs of Lemmas 1.3 and 1.4 use: `D u = x`, `D A ⊆ A`, `D K ⊆ K` and `D Z ⊆ Z`.
* `pow_eq_zero_of_mul_eq_zero`, `mem_zSub_of_mul_eq_zero`: the two inclusions of Lemma 1.3,
  `ker T^{p-2} ⊆ {x : xᵖ = 0}` and `ker T^{p-1} ⊆ Z`, for an arbitrary `u ∈ A` provided every
  `x ∈ A` is `D u` for some derivation `D`.
-/

public section

namespace Papers.arxiv_2612_28571

open Function

section Socle

variable (K : Type*) {R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- The socle `Soc(A) = {a ∈ A : aA = 0}` of an ideal `A`, as a `K`-subspace. -/
def soc (A : Ideal R) : Submodule K R where
  carrier := {a | a ∈ A ∧ ∀ b ∈ A, a * b = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨A.add_mem ha hb, fun c hc => by rw [add_mul, ha' c hc, hb' c hc, add_zero]⟩
  zero_mem' := ⟨A.zero_mem, fun b _ => zero_mul b⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨?_, fun b hb => ?_⟩
    · rw [Algebra.smul_def]
      exact A.mul_mem_left _ ha
    · rw [smul_mul_assoc, ha' b hb, smul_zero]

theorem mem_soc {A : Ideal R} {a : R} : a ∈ soc K A ↔ a ∈ A ∧ ∀ b ∈ A, a * b = 0 :=
  Iff.rfl

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- The subspace `Z = {z ∈ A : zᵖ ∈ Soc(A)}`. -/
def zSub (A : Ideal R) : Submodule K R where
  carrier := {z | z ∈ A ∧ z ^ p ∈ soc K A}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨A.add_mem ha hb, ?_⟩
    rw [add_pow_char]
    exact add_mem ha' hb'
  zero_mem' := by
    refine ⟨A.zero_mem, ?_⟩
    rw [zero_pow hp.out.ne_zero]
    exact zero_mem _
  smul_mem' := by
    rintro c z ⟨hz, hz'⟩
    refine ⟨?_, ?_⟩
    · rw [Algebra.smul_def]
      exact A.mul_mem_left _ hz
    · rw [smul_pow]
      exact Submodule.smul_mem _ _ hz'

theorem mem_zSub {A : Ideal R} {z : R} : z ∈ zSub K p A ↔ z ∈ A ∧ z ^ p ∈ soc K A :=
  Iff.rfl

/-- The properties of the derivation `D_x` (with `D_x u = x`) used in Lemmas 1.3 and 1.4:
it maps `u` to `x`, preserves `A`, maps `K` into `K`, and preserves `Z`. -/
structure Admissible {k₀ : Type*} [CommRing k₀] [Algebra k₀ R] (A : Ideal R) (u x : R)
    (D : Derivation k₀ R R) : Prop where
  map_u : D u = x
  map_ideal : ∀ a ∈ A, D a ∈ A
  map_scalar : ∀ c : K, ∃ c' : K, D (algebraMap K R c) = algebraMap K R c'
  map_zSub : ∀ z ∈ zSub K p A, D z ∈ zSub K p A

end Socle

section Derivations

variable {k₀ R : Type*} [CommRing k₀] [CommRing R] [Algebra k₀ R]
variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

omit hp in
/-- A derivation kills `p`-th powers in characteristic `p`. -/
theorem derivation_pow_char (D : Derivation k₀ R R) (a : R) : D (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [CharP R p] in
/-- `Dᵖ a = D^{p-1} (D a)`. -/
theorem iterate_prime_apply (D : Derivation k₀ R R) (a : R) :
    (⇑D)^[p] a = (⇑D)^[p - 1] (D a) := by
  rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_le]

omit hp [CharP R p] in
/-- If `D s = 0`, then `Dᵏ (s w) = s Dᵏ w`. -/
theorem iterate_mul_of_map_eq_zero (D : Derivation k₀ R R) {s : R} (hs : D s = 0) (k : ℕ)
    (w : R) : (⇑D)^[k] (s * w) = s * (⇑D)^[k] w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply, Derivation.leibniz, hs, smul_zero, add_zero,
      smul_eq_mul, ih]

/-- In characteristic `p`, `((p - 1 : ℕ) : R) = -1`. -/
theorem cast_pred_eq_neg_one : ((p - 1 : ℕ) : R) = -1 := by
  rw [Nat.cast_sub hp.out.one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]

end Derivations

section Lemma13

variable {K k₀ R : Type*} [Field K] [CommRing k₀] [CommRing R] [Algebra K R] [Algebra k₀ R]
variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

omit [Algebra K R] in
/-- From `u^{p-2} x = 0` and `D u = x`: `u^{p-2} Dᵖ u = 0`. -/
theorem pow_sub_two_mul_iterate_eq_zero (D : Derivation k₀ R R) {u x : R} (hDu : D u = x)
    (hx : u ^ (p - 2) * x = 0) : u ^ (p - 2) * (⇑D)^[p] u = 0 := by
  have h1 : D (u ^ (p - 1)) = 0 := by
    rw [Derivation.leibniz_pow, hDu, show p - 1 - 1 = p - 2 by omega, smul_eq_mul, hx,
      smul_zero]
  have h2 : iterateDerivation p D (u ^ (p - 1)) = 0 := by
    rw [coe_iterateDerivation, iterate_prime_apply, h1, iterate_map_zero]
  rw [Derivation.leibniz_pow, show p - 1 - 1 = p - 2 by omega, nsmul_eq_mul,
    cast_pred_eq_neg_one, smul_eq_mul, coe_iterateDerivation, neg_one_mul, neg_eq_zero] at h2
  exact h2

omit [Algebra K R] in
/-- **Lemma 1.3**, first inclusion: if `D u = x` and `u^{p-2} x = 0`, then `xᵖ = 0`. -/
theorem pow_eq_zero_of_mul_eq_zero (D : Derivation k₀ R R) {u x : R} (hDu : D u = x)
    (hx : u ^ (p - 2) * x = 0) : x ^ p = 0 := by
  have hp2 := hp.out.two_le
  have hpow : u ^ (p - 1) = u * u ^ (p - 2) := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
  have hy := pow_sub_two_mul_iterate_eq_zero p D hDu hx
  have hd := dagger p D u
  rw [hDu, hpow, mul_assoc, hx, mul_zero, iterate_map_zero, mul_assoc, hy, mul_zero,
    zero_sub, zero_eq_neg] at hd
  exact hd

/-- **Lemma 1.3**, second inclusion: if every element of `A` is `D u` for some derivation `D`,
then `x ∈ A` and `u^{p-1} x = 0` imply `x ∈ Z`. -/
theorem mem_zSub_of_mul_eq_zero (A : Ideal R) {u x : R}
    (hD : ∀ a ∈ A, ∃ D : Derivation k₀ R R, D u = a) (hx : x ∈ A)
    (hux : u ^ (p - 1) * x = 0) : x ∈ zSub K p A := by
  obtain ⟨D, hDu⟩ := hD x hx
  have hup : u ^ p = u * u ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
  have hd := dagger p D u
  rw [hDu, hux, iterate_map_zero, iterate_prime_apply p D u, hDu] at hd
  have hxp : x ^ p = u ^ (p - 1) * (⇑D)^[p - 1] x := (sub_eq_zero.mp hd.symm).symm
  have hsx : u ^ p * x = 0 := by rw [hup, mul_assoc, hux, mul_zero]
  have hsy : u ^ p * (⇑D)^[p - 1] x = 0 := by
    rw [← iterate_mul_of_map_eq_zero D (derivation_pow_char p D u), hsx, iterate_map_zero]
  have hux' : u * x ^ p = 0 := by rw [hxp, ← mul_assoc, ← hup, hsy]
  refine (mem_zSub K p).mpr ⟨hx, (mem_soc K).mpr ⟨A.pow_mem_of_mem hx p hp.out.pos,
    fun a ha => ?_⟩⟩
  obtain ⟨D', hD'u⟩ := hD a ha
  have h := congrArg D' hux'
  rw [Derivation.leibniz, derivation_pow_char, smul_zero, zero_add, hD'u, smul_eq_mul,
    map_zero] at h
  exact h

/-- **Lemma 1.3.** If every `x ∈ A` is `D u` for some derivation `D` (in the paper, `D = D_x`),
then for `T` = multiplication by `u` on `A`: `ker T^{p-2} ⊆ {x : xᵖ = 0}` and `ker T^{p-1} ⊆ Z`. -/
theorem lemma_1_3 (A : Ideal R) {u : R} (hD : ∀ a ∈ A, ∃ D : Derivation k₀ R R, D u = a) {x : R}
    (hx : x ∈ A) : (u ^ (p - 2) * x = 0 → x ^ p = 0) ∧ (u ^ (p - 1) * x = 0 → x ∈ zSub K p A) := by
  obtain ⟨D, hDu⟩ := hD x hx
  exact ⟨pow_eq_zero_of_mul_eq_zero p D hDu, mem_zSub_of_mul_eq_zero p A hD hx⟩

end Lemma13
end Papers.arxiv_2612_28571
