module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic

/-!
# Comparing equal and distinct endpoints of a pinned path

The finite counting estimate behind Claim 4.10. In a color-class fiber admitting
a cycle completion, there are at least as many distinct-endpoint path
colorings as equal-endpoint path colorings.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph

private theorem exists_outside_of_card_lt {C : Type*} [Fintype C] (S : Finset C)
    (hS : S.card < Fintype.card C) : ∃ c, c ∉ S := by
  classical
  by_contra! h
  have hsub : Finset.univ ⊆ S := fun c _ ↦ h c
  exact (not_le_of_gt hS) (by simpa using Finset.card_le_card hsub)

/-- Proper colorings with the two specified pins and the specified revealed color class. -/
abbrev ComparisonColoringFiber {V C : Type*} (G : SimpleGraph V)
    (u v : V) (ξ ζ c : C) (I : Set V) :=
  {σ : G.Coloring C // σ u = ξ ∧ σ v = ζ ∧ ∀ i, σ i = c ↔ i ∈ I}

private theorem endpoint_count_of_swap {V C : Type*} [Finite V] [Fintype C]
    {G : SimpleGraph V} {u v l r : V} {ξ ζ c : C} {I S : Set V} (hq : 3 ≤ Fintype.card C)
    (hl : l ∈ S) (hr : r ∉ S) (hul : u ∉ S) (hvl : v ∉ S) (hc : l ∉ I)
    (hcross : ∀ ⦃i j⦄, G.Adj i j → i ∈ S → j ∉ S → i ∈ I ∨ j ∈ I) :
    Nat.card {σ : ComparisonColoringFiber G u v ξ ζ c I // σ.val l = σ.val r} ≤
      Nat.card {σ : ComparisonColoringFiber G u v ξ ζ c I // σ.val l ≠ σ.val r} := by
  classical
  let _ := Fintype.ofFinite V
  let J := ComparisonColoringFiber G u v ξ ζ c I
  have hex (a : C) : ∃ b, b ≠ a ∧ b ≠ c := by
    have hcard : ({a, c} : Finset C).card < Fintype.card C :=
      Finset.card_le_two.trans_lt (by omega)
    simpa using exists_outside_of_card_lt ({a, c} : Finset C) hcard
  let b (a : C) := Classical.choose (hex a)
  have hb (a : C) : b a ≠ a ∧ b a ≠ c := Classical.choose_spec (hex a)
  let a (σ : J) := σ.val r
  let transform (σ : J) (i : V) :=
    if i ∈ S then Equiv.swap (a σ) (b (a σ)) (σ.val i) else σ.val i
  have hcfix (σ : J) (he : σ.val l = σ.val r) : Equiv.swap (a σ) (b (a σ)) c = c :=
    Equiv.swap_apply_of_ne_of_ne (Ne.symm (fun h ↦ hc ((σ.property.2.2 l).mp (he.trans h))))
      (hb _).2.symm
  have hclass (σ : J) (he : σ.val l = σ.val r) (i : V) : transform σ i = c ↔ i ∈ I := by
    by_cases hi : i ∈ S
    · simp only [transform, ite_eq_left hi]
      constructor
      · intro hh
        exact (σ.property.2.2 i).mp ((Equiv.swap (a σ) (b (a σ))).injective
          (hh.trans (hcfix σ he).symm))
      · intro hi'
        rw [(σ.property.2.2 i).mpr hi', hcfix σ he]
    · simp only [transform, ite_eq_right hi]
      exact σ.property.2.2 i
  have hcross' (σ : J) (he : σ.val l = σ.val r) {i j : V} (hij : G.Adj i j)
      (hijc : i ∈ I ∨ j ∈ I) : transform σ i ≠ transform σ j := by
    intro hh
    rcases hijc with hic | hjc
    · have hjc := (hclass σ he j).mp (hh.symm.trans ((hclass σ he i).mpr hic))
      exact σ.val.valid hij (((σ.property.2.2 i).mpr hic).trans
        ((σ.property.2.2 j).mpr hjc).symm)
    · have hic := (hclass σ he i).mp (hh.trans ((hclass σ he j).mpr hjc))
      exact σ.val.valid hij (((σ.property.2.2 i).mpr hic).trans
        ((σ.property.2.2 j).mpr hjc).symm)
  have hproper (σ : J) (he : σ.val l = σ.val r) {i j : V} (hij : G.Adj i j) :
      transform σ i ≠ transform σ j := by
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · intro hh
        apply σ.val.valid hij
        exact (Equiv.swap (a σ) (b (a σ))).injective
          (by simpa only [transform, ite_eq_left hi, ite_eq_left hj] using hh)
      · exact hcross' σ he hij (hcross hij hi hj)
    · by_cases hj : j ∈ S
      · exact hcross' σ he hij (hcross hij.symm hj hi).symm
      · simpa only [transform, ite_eq_right hi, ite_eq_right hj] using σ.val.valid hij
  let f (σ : {σ : J // σ.val l = σ.val r}) : {σ : J // σ.val l ≠ σ.val r} := by
    refine ⟨⟨Coloring.mk (transform σ.val) (hproper σ.val σ.property),
      ?_, ?_, hclass σ.val σ.property⟩, ?_⟩
    · change transform σ.val u = ξ
      simpa only [transform, ite_eq_right hul] using σ.val.property.1
    · change transform σ.val v = ζ
      simpa only [transform, ite_eq_right hvl] using σ.val.property.2.1
    · change transform σ.val l ≠ transform σ.val r
      simpa only [transform, ite_eq_left hl, ite_eq_right hr, σ.property, a, Equiv.swap_apply_left]
        using (hb (a σ.val)).1
  apply Nat.card_le_card_of_injective f
  intro σ τ he
  have ht (i : V) : transform σ.val i = transform τ.val i :=
    congrArg (fun η : {σ : J // σ.val l ≠ σ.val r} ↦ η.val.val i) he
  have ha : a σ.val = a τ.val := by simpa only [transform, ite_eq_right hr, a] using ht r
  apply Subtype.ext
  apply Subtype.ext
  apply RelHom.ext
  intro i
  by_cases hi : i ∈ S
  · simpa only [transform, ite_eq_left hi, ha, Equiv.apply_eq_iff_eq] using ht i
  · simpa only [transform, ite_eq_right hi] using ht i

private theorem endpoint_count_of_revealed_endpoint {V C : Type*}
    {G : SimpleGraph V} {u v l r : V} {ξ ζ c : C} {I : Set V}
    (hl : l ∈ I) (hr : r ∉ I) :
    Nat.card {σ : ComparisonColoringFiber G u v ξ ζ c I // σ.val l = σ.val r} ≤
      Nat.card {σ : ComparisonColoringFiber G u v ξ ζ c I // σ.val l ≠ σ.val r} := by
  let J := ComparisonColoringFiber G u v ξ ζ c I
  have : IsEmpty {σ : J // σ.val l = σ.val r} :=
    ⟨fun σ ↦ hr ((σ.val.property.2.2 r).mp
      (σ.property.symm.trans ((σ.val.property.2.2 l).mpr hl)))⟩
  simp

variable {n : ℕ} {C : Type*} [Fintype C]

private theorem endpoint_count_of_nonempty_class {u v : Fin (n + 3)} {ξ ζ c : C}
    {I : Set (Fin (n + 3))} (hq : 3 ≤ Fintype.card C) (huv : (pathGraph (n + 3)).Adj u v)
    (hI : I.Nonempty)
    (hgood : Nonempty {σ : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c I //
      σ.val 0 ≠ σ.val (Fin.last (n + 2))}) :
    Nat.card {σ : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c I //
        σ.val 0 = σ.val (Fin.last (n + 2))} ≤
      Nat.card {σ : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c I //
        σ.val 0 ≠ σ.val (Fin.last (n + 2))} := by
  have hIedge : ¬ ((0 : Fin (n + 3)) ∈ I ∧ Fin.last (n + 2) ∈ I) := by
    rintro ⟨hl, hr⟩
    obtain ⟨σ⟩ := hgood
    exact σ.property (((σ.val.property.2.2 0).mpr hl).trans
      ((σ.val.property.2.2 (Fin.last (n + 2))).mpr hr).symm)
  by_cases hL : (0 : Fin (n + 3)) ∈ I
  · exact endpoint_count_of_revealed_endpoint hL (fun hR ↦ hIedge ⟨hL, hR⟩)
  by_cases hR : Fin.last (n + 2) ∈ I
  · simpa only [eq_comm, ne_comm] using endpoint_count_of_revealed_endpoint
      (G := pathGraph (n + 3)) (u := u) (v := v) (ξ := ξ) (ζ := ζ) (c := c) hR hL
  obtain ⟨s, hs⟩ := hI
  have hsL : 0 < s.val := Nat.pos_of_ne_zero fun h ↦ hL ((Fin.ext h : s = 0) ▸ hs)
  have hsR : s.val < n + 2 := by
    have hne : s.val ≠ n + 2 := fun h ↦ hR ((Fin.ext h : s = Fin.last (n + 2)) ▸ hs)
    have := s.isLt
    omega
  have hside : (s.val ≤ u.val ∧ s.val ≤ v.val) ∨ (u.val ≤ s.val ∧ v.val ≤ s.val) := by
    rcases pathGraph_adj.mp huv with h | h <;> omega
  rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · apply endpoint_count_of_swap (S := {i | i.val < s.val}) hq hsL
      (by
        change ¬ (Fin.last (n + 2)).val < s.val
        exact not_lt_of_ge hsR.le) (Nat.not_lt.mpr hu) (Nat.not_lt.mpr hv) hL
    intro i j hij hi hj
    have hi' : i.val < s.val := hi
    have hj' : ¬ j.val < s.val := hj
    have hjval : j.val = s.val := by rcases pathGraph_adj.mp hij with h | h <;> omega
    exact Or.inr ((Fin.ext hjval : j = s).symm ▸ hs)
  · have hswap := endpoint_count_of_swap (G := pathGraph (n + 3)) (u := u) (v := v)
      (ξ := ξ) (ζ := ζ) (c := c) (I := I) (S := {i | s.val < i.val})
      (l := Fin.last (n + 2)) (r := 0) hq hsR
      (by simp) (Nat.not_lt.mpr hu) (Nat.not_lt.mpr hv) hR (by
        intro i j hij hi hj
        have hi' : s.val < i.val := hi
        have hj' : ¬ s.val < j.val := hj
        have hjval : j.val = s.val := by rcases pathGraph_adj.mp hij with h | h <;> omega
        exact Or.inr ((Fin.ext hjval : j = s).symm ▸ hs))
    simpa only [eq_comm, ne_comm] using hswap

private theorem endpoint_count_of_recolor {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v l r k : V} {ξ ζ c : C} (hq : 4 ≤ Fintype.card C)
    (hlr : l ≠ r) (hlu : l ≠ u) (hlv : l ≠ v) (hk : ∀ i, G.Adj l i → i = k) :
    Nat.card {σ : ComparisonColoringFiber G u v ξ ζ c ∅ // σ.val l = σ.val r} ≤
      Nat.card {σ : ComparisonColoringFiber G u v ξ ζ c ∅ // σ.val l ≠ σ.val r} := by
  classical
  let _ := Fintype.ofFinite V
  let J := ComparisonColoringFiber G u v ξ ζ c ∅
  have hex (σ : J) : ∃ d, d ≠ σ.val r ∧ d ≠ σ.val k ∧ d ≠ c := by
    have hcard : ({σ.val r, σ.val k, c} : Finset C).card < Fintype.card C :=
      Finset.card_le_three.trans_lt (by omega)
    simpa using exists_outside_of_card_lt ({σ.val r, σ.val k, c} : Finset C) hcard
  let d (σ : J) := Classical.choose (hex σ)
  have hd (σ : J) : d σ ≠ σ.val r ∧ d σ ≠ σ.val k ∧ d σ ≠ c :=
    Classical.choose_spec (hex σ)
  let transform (σ : J) (x : V) := if x = l then d σ else σ.val x
  have hproper (σ : J) {i j : V} (hij : G.Adj i j) : transform σ i ≠ transform σ j := by
    by_cases hi : i = l
    · subst i
      have hj := hij.ne.symm
      simp only [transform, ite_true, ite_eq_right hj]
      rw [hk j hij]
      exact (hd σ).2.1
    · by_cases hj : j = l
      · subst j
        simp only [transform, ite_true, ite_eq_right hi]
        rw [hk i hij.symm]
        exact (hd σ).2.1.symm
      · simpa only [transform, ite_eq_right hi, ite_eq_right hj] using σ.val.valid hij
  let f (σ : {σ : J // σ.val l = σ.val r}) : {σ : J // σ.val l ≠ σ.val r} := by
    refine ⟨⟨Coloring.mk (transform σ.val) (hproper σ.val), ?_, ?_, ?_⟩, ?_⟩
    · change transform σ.val u = ξ
      simpa only [transform, ite_eq_right hlu.symm] using σ.val.property.1
    · change transform σ.val v = ζ
      simpa only [transform, ite_eq_right hlv.symm] using σ.val.property.2.1
    · intro x
      change transform σ.val x = c ↔ x ∈ (∅ : Set V)
      by_cases hx : x = l
      · simp [transform, hx, (hd σ.val).2.2]
      · simpa only [transform, ite_eq_right hx] using σ.val.property.2.2 x
    · change transform σ.val l ≠ transform σ.val r
      simpa only [transform, ite_true, ite_eq_right hlr.symm] using (hd σ.val).1
  apply Nat.card_le_card_of_injective f
  intro σ τ he
  have hrest (i : V) (hi : i ≠ l) : σ.val.val i = τ.val.val i := by
    have hh : transform σ.val i = transform τ.val i :=
      congrArg (fun η : {σ : J // σ.val l ≠ σ.val r} ↦ η.val.val i) he
    simpa only [transform, ite_eq_right hi] using hh
  apply Subtype.ext
  apply Subtype.ext
  apply RelHom.ext
  intro i
  by_cases hi : i = l
  · subst i
    exact σ.property.trans ((hrest r hlr.symm).trans τ.property.symm)
  · exact hrest i hi

private theorem two_colors_unique {u v : Fin (n + 3)} {ξ ζ c : C}
    (hq : Fintype.card C = 3)
    (σ τ : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c ∅) : σ = τ := by
  classical
  have hc (x : Fin (n + 3)) (η : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c ∅) :
      η.val x ≠ c := fun h ↦ (η.property.2.2 x).mp h
  have hu (x : Fin (n + 3)) : σ.val x = τ.val x := by
    have hx := preconnected_pathGraph (n + 3) u x
    rw [reachable_iff_reflTransGen] at hx
    induction hx with
    | refl => exact σ.property.1.trans τ.property.1.symm
    | @tail y z _ hyz ih =>
      let s : Finset C := ({σ.val y, c} : Finset C)ᶜ
      have hs : s.card = 1 := by
        rw [show s = ({σ.val y, c} : Finset C)ᶜ from rfl, Finset.card_compl,
          Finset.card_pair (hc y σ), hq]
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hs
      have hσ : σ.val z ∈ s := by
        simp [s, (σ.val.valid hyz).symm, hc z σ]
      have hτ : τ.val z ∈ s := by
        simp [s, ih, (τ.val.valid hyz).symm, hc z τ]
      exact (Finset.mem_singleton.mp (hd ▸ hσ)).trans (Finset.mem_singleton.mp (hd ▸ hτ)).symm
  exact Subtype.ext (RelHom.ext hu)

private theorem endpoint_count_of_empty_class {u v : Fin (n + 3)} {ξ ζ c : C}
    (hq : 3 ≤ Fintype.card C) (huv : (pathGraph (n + 3)).Adj u v)
    (hgood : Nonempty {σ : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c ∅ //
      σ.val 0 ≠ σ.val (Fin.last (n + 2))}) :
    Nat.card {σ : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c ∅ //
        σ.val 0 = σ.val (Fin.last (n + 2))} ≤
      Nat.card {σ : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c ∅ //
        σ.val 0 ≠ σ.val (Fin.last (n + 2))} := by
  rcases hq.eq_or_lt with hq | hq
  · obtain ⟨σ⟩ := hgood
    have : IsEmpty {τ : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c ∅ //
        τ.val 0 = τ.val (Fin.last (n + 2))} :=
      ⟨fun τ ↦ σ.property (two_colors_unique hq.symm τ.val σ.val ▸ τ.property)⟩
    simp
  have hL : (0 : Fin (n + 3)) ≠ Fin.last (n + 2) := by
    rw [Fin.ne_iff_vne, Fin.val_zero, Fin.val_last]
    omega
  by_cases hp : (0 : Fin (n + 3)) ≠ u ∧ 0 ≠ v
  · apply endpoint_count_of_recolor (k := (1 : Fin (n + 3))) (by omega) hL hp.1 hp.2
    intro i hi
    apply Fin.ext
    have := pathGraph_adj.mp hi
    simp only [Fin.val_zero] at this
    simp only [Fin.val_one]
    omega
  · have hp' : Fin.last (n + 2) ≠ u ∧ Fin.last (n + 2) ≠ v := by
      have hpv : 0 = u.val ∨ 0 = v.val := by
        by_cases hu : (0 : Fin (n + 3)) = u
        · exact Or.inl (congrArg Fin.val hu)
        · have hv : (0 : Fin (n + 3)) = v := not_not.mp fun hv ↦ hp ⟨hu, hv⟩
          exact Or.inr (congrArg Fin.val hv)
      constructor <;> intro hlast <;> have hlast' := congrArg Fin.val hlast <;>
        simp only [Fin.val_last] at hlast' <;>
        rcases hpv with h0 | h0 <;> rcases pathGraph_adj.mp huv with h | h <;> omega
    let k := (Fin.last (n + 1)).castSucc
    have hk (i : Fin (n + 3)) (hi : (pathGraph (n + 3)).Adj (Fin.last (n + 2)) i) :
        i = k := by
      apply Fin.ext
      have hil := i.isLt
      simp only [k, Fin.val_castSucc, Fin.val_last]
      rcases pathGraph_adj.mp hi with h | h <;> simp only [Fin.val_last] at h <;> omega
    simpa only [eq_comm, ne_comm] using endpoint_count_of_recolor
      (G := pathGraph (n + 3)) (ξ := ξ) (ζ := ζ) (c := c)
      (r := (0 : Fin (n + 3))) (by omega) hL.symm hp'.1 hp'.2 hk

/-- At least half of a pinned path's color-class fiber closes to a cycle whenever
the fiber has at least one cycle completion. -/
theorem pinnedPath_endpoint_count_le {u v : Fin (n + 3)} {ξ ζ c : C}
    {I : Set (Fin (n + 3))} (hq : 3 ≤ Fintype.card C)
    (huv : (pathGraph (n + 3)).Adj u v)
    (hgood : Nonempty {σ : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c I //
      σ.val 0 ≠ σ.val (Fin.last (n + 2))}) :
    Nat.card {σ : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c I //
        σ.val 0 = σ.val (Fin.last (n + 2))} ≤
      Nat.card {σ : ComparisonColoringFiber (pathGraph (n + 3)) u v ξ ζ c I //
        σ.val 0 ≠ σ.val (Fin.last (n + 2))} := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact endpoint_count_of_empty_class hq huv hgood
  · exact endpoint_count_of_nonempty_class hq huv hI hgood

end

end Papers.arxiv_2607_10119
