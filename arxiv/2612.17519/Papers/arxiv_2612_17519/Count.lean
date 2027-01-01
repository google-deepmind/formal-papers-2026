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

public import Papers.arxiv_2612_17519.Defs
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.Index

/-!
# Counting subgroups through a homomorphism

Auxiliary group theory for the proof of Theorem 1 (ii) (the paper proves Theorem 1 (ii) by
counting the subgroups of `ZM(m, n, r)`; this file isolates the abstract part of that count).

Let `π : G →* Q`, let `B ≤ ker π` be normal in `G` and let `g ∈ Q`. The subgroups `H` with
`H ⊓ ker π = B` and `π(H) = ⟨g⟩` are counted by the elements `h` with `π h = g` and
`h ^ ord(g) ∈ B`: each such `h` generates such a subgroup together with `B`, and each such
subgroup arises from exactly `|B|` elements (`card_isCls_mul_card`).

We also record `|H| = |H ⊓ ker π| · |π(H)|`, the invariance of `f(G)` under isomorphism and the
expression of `f(G)` as a finite sum.
-/

public section

namespace Papers.arxiv_2612_17519

open Subgroup Pointwise

variable {G Q : Type*} [Group G] [Group Q]

section abstract

variable (π : G →* Q) (B : Subgroup G) (g : Q)

/-- Subgroups `H` with `H ⊓ ker π = B` and `π(H) = ⟨g⟩`. -/
structure IsCls (H : Subgroup G) : Prop where
  inf_ker : H ⊓ π.ker = B
  map_eq : H.map π = zpowers g

/-- Elements `h` with `π h = g` and `h ^ ord(g) ∈ B`. -/
structure IsLift (h : G) : Prop where
  map_eq : π h = g
  pow_mem : h ^ orderOf g ∈ B

variable {π B g}

theorem sup_inf_ker [B.Normal] (hB : B ≤ π.ker) {h : G} (hh : IsLift π B g h) :
    (B ⊔ zpowers h) ⊓ π.ker = B := by
  refine le_antisymm (fun x hx ↦ ?_) (le_inf le_sup_left hB)
  obtain ⟨hx1, hx2⟩ := Subgroup.mem_inf.mp hx
  have hx1' : x ∈ (B : Set G) * (zpowers h : Set G) := by
    rw [← Subgroup.normal_mul]
    exact hx1
  obtain ⟨a, ha, c, hc, rfl⟩ := Set.mem_mul.mp hx1'
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  have hk : g ^ k = 1 := by
    have h2 := MonoidHom.mem_ker.mp hx2
    rwa [map_mul, MonoidHom.mem_ker.mp (hB ha), one_mul, map_zpow, hh.map_eq] at h2
  obtain ⟨j, rfl⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hk
  rw [zpow_mul, zpow_natCast]
  exact B.mul_mem ha (B.zpow_mem hh.pow_mem j)

theorem map_sup_zpowers (hB : B ≤ π.ker) {h : G} (hh : π h = g) :
    (B ⊔ zpowers h).map π = zpowers g := by
  rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff B).mpr hB, bot_sup_eq, MonoidHom.map_zpowers, hh]

theorem isCls_sup [B.Normal] (hB : B ≤ π.ker) {h : G} (hh : IsLift π B g h) :
    IsCls π B g (B ⊔ zpowers h) :=
  ⟨sup_inf_ker hB hh, map_sup_zpowers hB hh.map_eq⟩

theorem le_of_isCls {H : Subgroup G} (hH : IsCls π B g H) : B ≤ H := by
  rw [← hH.inf_ker]
  exact inf_le_left

theorem le_ker_of_isCls {H : Subgroup G} (hH : IsCls π B g H) : B ≤ π.ker := by
  rw [← hH.inf_ker]
  exact inf_le_right

theorem isLift_of_mem {H : Subgroup G} (hH : IsCls π B g H) {h : G} (hmem : h ∈ H)
    (hπ : π h = g) : IsLift π B g h := by
  refine ⟨hπ, ?_⟩
  rw [← hH.inf_ker]
  refine Subgroup.mem_inf.mpr ⟨H.pow_mem hmem _, ?_⟩
  rw [MonoidHom.mem_ker, map_pow, hπ, pow_orderOf_eq_one]

theorem sup_zpowers_eq {H : Subgroup G} (hH : IsCls π B g H) {h : G} (hmem : h ∈ H)
    (hπ : π h = g) : B ⊔ zpowers h = H := by
  refine le_antisymm (sup_le (le_of_isCls hH) (Subgroup.zpowers_le.mpr hmem)) fun x hx ↦ ?_
  have hxg : π x ∈ zpowers g := by
    rw [← hH.map_eq]
    exact Subgroup.mem_map_of_mem π hx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxg
  have hB' : x * (h ^ k)⁻¹ ∈ B := by
    rw [← hH.inf_ker]
    refine Subgroup.mem_inf.mpr ⟨H.mul_mem hx (H.inv_mem (H.zpow_mem hmem k)), ?_⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hπ, hk, mul_inv_cancel]
  rw [← inv_mul_cancel_right x (h ^ k)]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hB')
    (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers h k))

/-- In a subgroup `H` of the class, the elements over `g` form a coset of `B`. -/
theorem card_fiber {H : Subgroup G} (hH : IsCls π B g H) :
    Nat.card {h // h ∈ H ∧ π h = g} = Nat.card B := by
  have hg : g ∈ H.map π := by
    rw [hH.map_eq]
    exact Subgroup.mem_zpowers g
  obtain ⟨h0, hh0, hπ0⟩ := Subgroup.mem_map.mp hg
  symm
  exact Nat.card_congr
    { toFun := fun b ↦ ⟨b * h0, H.mul_mem (le_of_isCls hH b.prop) hh0, by
        rw [map_mul, MonoidHom.mem_ker.mp (le_ker_of_isCls hH b.prop), one_mul, hπ0]⟩
      invFun := fun x ↦ ⟨x.val * h0⁻¹, by
        rw [← hH.inf_ker]
        refine Subgroup.mem_inf.mpr ⟨H.mul_mem x.prop.left (H.inv_mem hh0), ?_⟩
        rw [MonoidHom.mem_ker, map_mul, map_inv, x.prop.right, hπ0, mul_inv_cancel]⟩
      left_inv := fun b ↦ Subtype.ext (mul_inv_cancel_right b.val h0)
      right_inv := fun x ↦ Subtype.ext (inv_mul_cancel_right x.val h0) }

variable (π B g) in
/-- `h ↦ (B ⊔ ⟨h⟩, h)` identifies the lifts with pairs (subgroup of the class, element of it
over `g`). -/
def liftEquiv [B.Normal] (hB : B ≤ π.ker) :
    {h // IsLift π B g h} ≃
      Σ H : {H : Subgroup G // IsCls π B g H}, {h // h ∈ H.val ∧ π h = g} where
  toFun h := ⟨⟨B ⊔ zpowers h.val, isCls_sup hB h.prop⟩,
    ⟨h.val, Subgroup.mem_sup_right (Subgroup.mem_zpowers _), h.prop.map_eq⟩⟩
  invFun x := ⟨x.snd.val, isLift_of_mem x.fst.prop x.snd.prop.left x.snd.prop.right⟩
  left_inv _ := rfl
  right_inv x := Sigma.subtype_ext
    (Subtype.ext (sup_zpowers_eq x.fst.prop x.snd.prop.left x.snd.prop.right)) rfl

variable (π B g) in
/-- The number of subgroups of the class times `|B|` is the number of lifts. -/
theorem card_isCls_mul_card [Finite G] [B.Normal] (hB : B ≤ π.ker) :
    Nat.card {H : Subgroup G // IsCls π B g H} * Nat.card B =
      Nat.card {h // IsLift π B g h} := by
  have := Fintype.ofFinite {H : Subgroup G // IsCls π B g H}
  rw [Nat.card_congr (liftEquiv π B g hB), Nat.card_sigma,
    Finset.sum_congr rfl fun H _ ↦ card_fiber H.prop, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Nat.card_eq_fintype_card]

end abstract

/-- `|H| = |H ⊓ ker π| · |π(H)|`. -/
theorem card_eq_card_inf_ker_mul (π : G →* Q) (H : Subgroup G) :
    Nat.card H = Nat.card (H ⊓ π.ker : Subgroup G) * Nat.card (H.map π) := by
  rw [← Subgroup.card_ker_mul_card_range (π.domRestrict H), MonoidHom.ker_domRestrict,
    MonoidHom.domRestrict_range, ← Subgroup.inf_subgroupOf_left,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv]

/-- `f` is invariant under isomorphism. -/
theorem invOrderSum_congr {G' : Type*} [Group G'] (e : G ≃* G') :
    invOrderSum G = invOrderSum G' := by
  rw [invOrderSum, invOrderSum, ← finsum_comp_equiv e.mapSubgroup.toEquiv]
  refine finsum_congr fun H ↦ ?_
  exact congrArg (fun k : ℕ ↦ 1 / (k : ℝ)) (Subgroup.card_mapSubgroup H e).symm

/-- When `Subgroup G` is a `Fintype`, `f(G)` is a finite sum over all subgroups. -/
theorem invOrderSum_eq_sum [Fintype (Subgroup G)] :
    invOrderSum G = ∑ H : Subgroup G, 1 / (Nat.card H : ℝ) := by
  rw [invOrderSum, finsum_eq_sum_of_fintype]

end Papers.arxiv_2612_17519
