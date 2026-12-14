/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Defs

/-!
# Cuts, separators, and basic terminal connectivity lemmas

Formalizes Definition 2.3 (cuts and separators) from Section 2 of the paper, together with basic
properties of terminal paths, vertex-disjoint terminal path families, terminal connectivity
`κ_G(v)`, weak duality between path families and cuts, and connectivity bounds under vertex
removal and subgraph inclusion.

## Main definitions

* `Cut`: a triple `(L, S, R)` of finite vertex sets (Definition 2.3).
* `Cut.size`: the size `|S|` of a cut (Definition 2.3).
* `Cut.Separates`: the predicate that `(L, S, R)` is a partition of `V` separating `v` from `T`
  (Definition 2.3).
* `Cut.IsMinCut`: a cut separating `v` from `T` of size `κ_G(v)`.

## Main results

* `IsDisjointTerminalPaths.arcDisjoint`: a vertex-disjoint family of terminal paths is also
  arc-disjoint.
* `IsDisjointTerminalPaths.card_le_cut_size`, `terminalConnectivity_le_cut_size`: weak duality
  between disjoint terminal path families and cuts separating `v` from `T`.
* `terminalConnectivity_le_removeVertex_add_one`: removing one terminal lowers `κ_G(v)` by at most
  one.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Helper lemmas for terminal paths and `terminalConnectivity` -/

namespace IsTerminalPath

/-- The endpoint `t` of a terminal path belongs to `T`. -/
theorem mem_terminals {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) : t ∈ T :=
  hp.left

/-- A terminal path is a simple directed path from `v` to `t`. -/
theorem isDipath {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) : G.IsDipath v t p :=
  hp.right.left

/-- No vertex of a terminal path before its last vertex belongs to `T`. -/
theorem not_mem_terminals_dropLast {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) : ∀ x ∈ p.dropLast, x ∉ T :=
  hp.right.right

/-- A terminal path has no duplicate vertices. -/
theorem nodup {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) : p.Nodup :=
  hp.isDipath.left

/-- A terminal path begins at `v`. -/
theorem head?_eq {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) : p.head? = some v :=
  hp.isDipath.right.left

/-- A terminal path ends at `t`. -/
theorem getLast?_eq {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) : p.getLast? = some t :=
  hp.isDipath.right.right.left

/-- Consecutive vertices of a terminal path are adjacent in `G`. -/
theorem isChain {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) : p.IsChain G.Adj :=
  hp.isDipath.right.right.right

/-- The start vertex `v` belongs to a terminal path. -/
theorem mem_start {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) : v ∈ p :=
  List.mem_of_head? hp.head?_eq

/-- The end terminal `t` belongs to a terminal path. -/
theorem mem_end {G : Digraph V} {T : Finset V} {v t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) : t ∈ p :=
  List.mem_of_getLast? hp.getLast?_eq

end IsTerminalPath

/-- Both endpoints of an arc in `p.zip p.tail` belong to `p`. -/
private theorem mem_of_mem_zip_tail {p : List V} {e : V × V} (he : e ∈ p.zip p.tail) :
    e.1 ∈ p ∧ e.2 ∈ p := by
  have hfst : e.1 ∈ p := (List.of_mem_zip he).left
  have hsnd : e.2 ∈ p.tail := (List.of_mem_zip he).right
  exact ⟨hfst, List.mem_of_mem_tail hsnd⟩

/-- Consecutive vertices of a duplicate-free list are distinct. -/
private theorem ne_of_mem_zip_tail_of_nodup :
    ∀ {p : List V} {e : V × V}, p.Nodup → e ∈ p.zip p.tail → e.1 ≠ e.2
  | [], _, _, he => by simp only [List.tail_nil, List.zip_nil_right, List.not_mem_nil] at he
  | [_], _, _, he => by simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil] at he
  | x :: y :: rest, e, hnd, he => by
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    rcases he with rfl | he'
    · intro hxy
      dsimp only at hxy
      exact hx (hxy ▸ List.mem_cons_self)
    · exact ne_of_mem_zip_tail_of_nodup hnd' he'

/-- In any family of vertex-disjoint terminal paths, the number of paths is at most `|T|`. -/
theorem IsDisjointTerminalPaths.card_le_card_terminals {G : Digraph V} {T : Finset V} {v : V}
    {r : ℕ} {P : Fin r → List V} (hP : IsDisjointTerminalPaths G T v P) : r ≤ T.card := by
  choose t ht using hP.isTerminalPath
  let f : Fin r → {x // x ∈ T} := fun i => ⟨t i, (ht i).mem_terminals⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hti : t i = t j := congrArg Subtype.val hij
    exact hP.ends_ne hne ((ht i).getLast?_eq.trans (hti ▸ (ht j).getLast?_eq.symm))
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_fin, Fintype.card_coe] using hcard

/-- The set of achievable disjoint terminal path counts is nonempty (zero paths always exist). -/
theorem nonempty_terminalConnectivity (G : Digraph V) (T : Finset V) (v : V) :
    {r | ∃ P : Fin r → List V, IsDisjointTerminalPaths G T v P}.Nonempty :=
  ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩

/-- The set of achievable disjoint terminal path counts is bounded above by `|T|`. -/
theorem bddAbove_terminalConnectivity (G : Digraph V) (T : Finset V) (v : V) :
    BddAbove {r | ∃ P : Fin r → List V, IsDisjointTerminalPaths G T v P} :=
  ⟨T.card, fun _ ⟨_, hP⟩ => hP.card_le_card_terminals⟩

/-- Any vertex-disjoint family of `r` terminal paths witnesses `r ≤ κ_G(v)`. -/
theorem IsDisjointTerminalPaths.le_terminalConnectivity {G : Digraph V} {T : Finset V} {v : V}
    {r : ℕ} {P : Fin r → List V} (hP : IsDisjointTerminalPaths G T v P) :
    r ≤ terminalConnectivity G T v :=
  le_csSup (bddAbove_terminalConnectivity G T v) ⟨P, hP⟩

/-- There exists a vertex-disjoint family of `κ_G(v)` paths from `v` to `T`. -/
theorem exists_isDisjointTerminalPaths_terminalConnectivity (G : Digraph V) (T : Finset V)
    (v : V) :
    ∃ P : Fin (terminalConnectivity G T v) → List V, IsDisjointTerminalPaths G T v P :=
  Nat.sSup_mem (nonempty_terminalConnectivity G T v) (bddAbove_terminalConnectivity G T v)

/-- `κ_G(v) ≤ |T|` for every vertex `v`. -/
theorem terminalConnectivity_le_card_terminals (G : Digraph V) (T : Finset V) (v : V) :
    terminalConnectivity G T v ≤ T.card :=
  csSup_le (nonempty_terminalConnectivity G T v) fun _ ⟨_, hP⟩ => hP.card_le_card_terminals

/-- A family of vertex-disjoint terminal paths from `v` is also pairwise arc-disjoint. -/
theorem IsDisjointTerminalPaths.arcDisjoint {G : Digraph V} {T : Finset V} {v : V} {r : ℕ}
    {P : Fin r → List V} (hP : IsDisjointTerminalPaths G T v P) : Digraph.ArcDisjoint P := by
  intro i j hij e hei hej
  obtain ⟨h1i, h2i⟩ := mem_of_mem_zip_tail hei
  obtain ⟨h1j, h2j⟩ := mem_of_mem_zip_tail hej
  have he1 : e.1 = v := hP.eq_of_mem hij e.1 h1i h1j
  have he2 : e.2 = v := hP.eq_of_mem hij e.2 h2i h2j
  obtain ⟨_, hp⟩ := hP.isTerminalPath i
  exact ne_of_mem_zip_tail_of_nodup hp.nodup hei (he1.trans he2.symm)

/-- Adding edges does not decrease terminal connectivity. -/
theorem terminalConnectivity_mono_adj {G₁ G₂ : Digraph V} (hsub : ∀ x y, G₁.Adj x y → G₂.Adj x y)
    (T : Finset V) (v : V) :
    terminalConnectivity G₁ T v ≤ terminalConnectivity G₂ T v := by
  obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity G₁ T v
  refine IsDisjointTerminalPaths.le_terminalConnectivity (P := P) ⟨fun i => ?_, hP.ends_ne,
    hP.eq_of_mem⟩
  obtain ⟨t, hp⟩ := hP.isTerminalPath i
  exact ⟨t, hp.mem_terminals, ⟨hp.nodup, hp.head?_eq, hp.getLast?_eq, hp.isChain.imp hsub⟩,
    hp.not_mem_terminals_dropLast⟩

/-- Given a predicate holding for at most one index of `Fin r`, there is an injection from
`Fin (r - 1)` into `Fin r` avoiding all bad indices. -/
theorem exists_inj_avoiding_subsingleton {r : ℕ} (bad : Fin r → Prop)
    (huniq : ∀ i j, bad i → bad j → i = j) :
    ∃ f : Fin (r - 1) → Fin r, Function.Injective f ∧ ∀ k, ¬bad (f k) := by
  classical
  by_cases hex : ∃ i₀, bad i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    have hr : 1 ≤ r := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h => (h ▸ i₀).elim0)
    have hcast : r - 1 + 1 = r := Nat.sub_add_cancel hr
    let e : Fin (r - 1) → Fin r := fun k =>
      Fin.cast hcast ((Fin.cast hcast.symm i₀).succAbove k)
    refine ⟨e, ?_, fun k hk => ?_⟩
    · intro a b hab
      exact Fin.succAbove_right_injective (Fin.cast_injective hcast hab)
    · have heq : e k = i₀ := huniq (e k) i₀ hk hi₀
      have hne : (Fin.cast hcast.symm i₀).succAbove k ≠ Fin.cast hcast.symm i₀ :=
        Fin.succAbove_ne _ k
      have heq' := congrArg (Fin.cast hcast.symm) heq
      exact hne (by simpa only [e, Fin.cast_cast, Fin.cast_eq_self] using heq')
  · exact ⟨Fin.castLE (Nat.sub_le r 1), Fin.castLE_injective _, fun k hk => hex ⟨_, hk⟩⟩

/-- A terminal path avoiding `t` remains a terminal path in `removeVertex G t`. -/
private theorem isTerminalPath_removeVertex_of_not_mem [DecidableEq V] {G : Digraph V}
    {T : Finset V} {v t u : V} {p : List V} (hp : IsTerminalPath G T v u p) (ht : t ∉ p) :
    IsTerminalPath (removeVertex G t) (T.erase t) v u p := by
  refine ⟨Finset.mem_erase.mpr ⟨fun hut => ht (hut ▸ hp.mem_end), hp.mem_terminals⟩,
    ⟨hp.nodup, hp.head?_eq, hp.getLast?_eq, ?_⟩,
    fun x hx hx' => hp.not_mem_terminals_dropLast x hx (Finset.mem_of_mem_erase hx')⟩
  rw [Digraph.isChain_iff_forall_mem_zip_tail]
  intro e he
  obtain ⟨h1, h2⟩ := mem_of_mem_zip_tail he
  have hadj : G.Adj e.1 e.2 :=
    (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.isChain) e he
  exact ⟨hadj, fun h1t => ht (h1t ▸ h1), fun h2t => ht (h2t ▸ h2)⟩

/-- Removing a terminal `t ∈ T` lowers the terminal connectivity of `v ∉ T` by at most one. -/
theorem terminalConnectivity_le_removeVertex_add_one [DecidableEq V] (G : Digraph V)
    (T : Finset V) {v t : V} (hv : v ∉ T) (ht : t ∈ T) :
    terminalConnectivity G T v ≤ terminalConnectivity (removeVertex G t) (T.erase t) v + 1 := by
  obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity G T v
  have huniq : ∀ i j, t ∈ P i → t ∈ P j → i = j := by
    intro i j hi hj
    by_contra hne
    have htv : t = v := hP.eq_of_mem hne t hi hj
    exact hv (htv ▸ ht)
  obtain ⟨f, hfinj, hfavoid⟩ := exists_inj_avoiding_subsingleton (fun i => t ∈ P i) huniq
  have hsub : IsDisjointTerminalPaths (removeVertex G t) (T.erase t) v (fun k => P (f k)) := by
    refine ⟨fun k => ?_, fun a b hab => hP.ends_ne (hfinj.ne hab),
      fun a b hab => hP.eq_of_mem (hfinj.ne hab)⟩
    obtain ⟨u, hp⟩ := hP.isTerminalPath (f k)
    exact ⟨u, isTerminalPath_removeVertex_of_not_mem hp (hfavoid k)⟩
  have hle := hsub.le_terminalConnectivity
  omega

/-- Any element in the tail of a list of length at least two has an immediate predecessor in
`p.zip p.tail`. -/
private theorem exists_pred_mem_zip_tail {t : V} :
    ∀ {x y : V} {ys : List V}, t ∈ y :: ys →
      ∃ a, (a, t) ∈ (x :: y :: ys).zip (x :: y :: ys).tail
  | x, y, [], htail => by
    have hty : t = y := List.mem_singleton.mp htail
    exact ⟨x, by simp only [hty, List.tail_cons, List.zip_cons_cons, List.mem_cons, true_or]⟩
  | x, y, z :: zs, htail => by
    rcases List.mem_cons.mp htail with rfl | hrest
    · exact ⟨x, by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, true_or]⟩
    · obtain ⟨a, ha⟩ := exists_pred_mem_zip_tail (x := y) hrest
      exact ⟨a, List.mem_cons_of_mem _ ha⟩

/-- Removing a terminal `t` does not increase the terminal connectivity of a vertex `v ≠ t`. -/
theorem terminalConnectivity_removeVertex_le [DecidableEq V] (G : Digraph V) (T : Finset V)
    {v t : V} (hvt : v ≠ t) :
    terminalConnectivity (removeVertex G t) (T.erase t) v ≤ terminalConnectivity G T v := by
  obtain ⟨P, hP⟩ :=
    exists_isDisjointTerminalPaths_terminalConnectivity (removeVertex G t) (T.erase t) v
  refine IsDisjointTerminalPaths.le_terminalConnectivity (P := P) ⟨fun i => ?_, hP.ends_ne,
    hP.eq_of_mem⟩
  obtain ⟨u, hp⟩ := hP.isTerminalPath i
  have ht_not_mem : t ∉ P i := by
    intro hmem
    rcases hp_eq : P i with _ | ⟨x, xs⟩
    · exact List.not_mem_nil (hp_eq ▸ hmem)
    · rcases xs with _ | ⟨y, ys⟩
      · have hxv : x = v :=
          Option.some.inj (by simpa only [hp_eq, List.head?_cons] using hp.head?_eq)
        have htx : t = x := List.mem_singleton.mp (hp_eq ▸ hmem)
        exact hvt (hxv.symm.trans htx.symm)
      · have hchain : (x :: y :: ys).IsChain (removeVertex G t).Adj := hp_eq ▸ hp.isChain
        rw [Digraph.isChain_iff_forall_mem_zip_tail] at hchain
        rcases List.mem_cons.mp (hp_eq ▸ hmem) with rfl | htail
        · exact (hchain (t, y) (by simp only [List.tail_cons, List.zip_cons_cons,
            List.mem_cons, true_or])).right.left rfl
        · obtain ⟨a, ha⟩ := exists_pred_mem_zip_tail (x := x) htail
          exact (hchain (a, t) ha).right.right rfl
  refine ⟨u, Finset.mem_of_mem_erase hp.mem_terminals,
    ⟨hp.nodup, hp.head?_eq, hp.getLast?_eq, hp.isChain.imp fun _ _ h => h.left⟩,
    fun x hx hxT => ?_⟩
  by_cases hxt : x = t
  · exact ht_not_mem (hxt ▸ List.dropLast_subset _ hx)
  · exact hp.not_mem_terminals_dropLast x hx (Finset.mem_erase.mpr ⟨hxt, hxT⟩)

/-! ### Definition 2.3: Cuts and separators -/

/-- A cut `C = (L, S, R)` of `V` (Definition 2.3), consisting of its left side `L`, separator `S`,
and right side `R`. -/
@[ext]
structure Cut (V : Type*) where
  /-- The left side `L(C)` of the cut. -/
  L : Finset V
  /-- The separator `S(C)` of the cut. -/
  S : Finset V
  /-- The right side `R(C)` of the cut. -/
  R : Finset V
  deriving DecidableEq

/-- The size `|C| = |S(C)|` of a cut `C` (Definition 2.3). -/
@[expose] def Cut.size (C : Cut V) : ℕ :=
  C.S.card

/-- `C = (L, S, R)` is a cut separating `v` from `T` in `G` (Definition 2.3): `L`, `S`, `R`
partition `V`, `v ∈ R`, `T ∩ R = ∅`, and there is no directed edge from `R` to `L`. -/
structure Cut.Separates (C : Cut V) (G : Digraph V) (T : Finset V) (v : V) : Prop where
  /-- `L(C)` and `S(C)` are disjoint. -/
  disjoint_LS : Disjoint C.L C.S
  /-- `L(C)` and `R(C)` are disjoint. -/
  disjoint_LR : Disjoint C.L C.R
  /-- `S(C)` and `R(C)` are disjoint. -/
  disjoint_SR : Disjoint C.S C.R
  /-- Every vertex belongs to `L(C)`, `S(C)`, or `R(C)`. -/
  cover : ∀ x : V, x ∈ C.L ∨ x ∈ C.S ∨ x ∈ C.R
  /-- `v` lies on the right side `R(C)`. -/
  mem_R : v ∈ C.R
  /-- No terminal lies on the right side (`T ∩ R(C) = ∅`). -/
  disjoint_T_R : Disjoint T C.R
  /-- There is no directed edge from `R(C)` to `L(C)`. -/
  no_edge : ∀ x ∈ C.R, ∀ y ∈ C.L, ¬G.Adj x y

/-- `C` is a minimum cut separating `v` from `T`: it separates `v` from `T` and has size
`κ_G(v)`. -/
@[expose] def Cut.IsMinCut (C : Cut V) (G : Digraph V) (T : Finset V) (v : V) : Prop :=
  C.Separates G T v ∧ C.size = terminalConnectivity G T v

namespace Cut.Separates

variable {C : Cut V} {G : Digraph V} {T : Finset V} {v : V}

/-- If `C` separates `v` from `T`, then `v ∉ T`. -/
theorem not_mem_T (hC : C.Separates G T v) : v ∉ T :=
  fun hv => Finset.disjoint_left.mp hC.disjoint_T_R hv hC.mem_R

/-- A vertex lies in `L(C)` if and only if it lies in neither `S(C)` nor `R(C)`. -/
theorem mem_L_iff (hC : C.Separates G T v) {x : V} : x ∈ C.L ↔ x ∉ C.S ∧ x ∉ C.R := by
  constructor
  · intro hx
    exact ⟨Finset.disjoint_left.mp hC.disjoint_LS hx, Finset.disjoint_left.mp hC.disjoint_LR hx⟩
  · rintro ⟨hxS, hxR⟩
    rcases hC.cover x with hxL | hxS' | hxR'
    · exact hxL
    · exact absurd hxS' hxS
    · exact absurd hxR' hxR

/-- A vertex lies in `S(C)` if and only if it lies in neither `L(C)` nor `R(C)`. -/
theorem mem_S_iff (hC : C.Separates G T v) {x : V} : x ∈ C.S ↔ x ∉ C.L ∧ x ∉ C.R := by
  constructor
  · intro hx
    exact ⟨Finset.disjoint_right.mp hC.disjoint_LS hx, Finset.disjoint_left.mp hC.disjoint_SR hx⟩
  · rintro ⟨hxL, hxR⟩
    rcases hC.cover x with hxL' | hxS | hxR'
    · exact absurd hxL' hxL
    · exact hxS
    · exact absurd hxR' hxR

/-- A vertex lies in `R(C)` if and only if it lies in neither `L(C)` nor `S(C)`. -/
theorem mem_R_iff (hC : C.Separates G T v) {x : V} : x ∈ C.R ↔ x ∉ C.L ∧ x ∉ C.S := by
  constructor
  · intro hx
    exact ⟨Finset.disjoint_right.mp hC.disjoint_LR hx, Finset.disjoint_right.mp hC.disjoint_SR hx⟩
  · rintro ⟨hxL, hxS⟩
    rcases hC.cover x with hxL' | hxS' | hxR
    · exact absurd hxL' hxL
    · exact absurd hxS' hxS
    · exact hxR

/-- Every terminal belongs to `L(C) ∪ S(C)`. -/
theorem subset_L_union_S [DecidableEq V] (hC : C.Separates G T v) : T ⊆ C.L ∪ C.S := by
  intro t ht
  rw [Finset.mem_union]
  rcases hC.cover t with htL | htS | htR
  · exact Or.inl htL
  · exact Or.inr htS
  · exact absurd htR (Finset.disjoint_left.mp hC.disjoint_T_R ht)

/-- The three parts `L(C)`, `S(C)`, `R(C)` cover the whole vertex set. -/
theorem union_eq_univ [Fintype V] [DecidableEq V] (hC : C.Separates G T v) :
    C.L ∪ C.S ∪ C.R = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  rcases hC.cover x with hxL | hxS | hxR
  · exact Or.inl (Or.inl hxL)
  · exact Or.inl (Or.inr hxS)
  · exact Or.inr hxR

/-- Two valid cuts with the same left and right sides are equal. -/
theorem ext_LR {C₁ C₂ : Cut V} (h₁ : C₁.Separates G T v) (h₂ : C₂.Separates G T v)
    (hL : C₁.L = C₂.L) (hR : C₁.R = C₂.R) : C₁ = C₂ := by
  ext x
  · rw [hL]
  · rw [h₁.mem_S_iff, h₂.mem_S_iff, hL, hR]
  · rw [hR]

/-- Any directed walk starting in `R(C)` and ending outside `R(C)` must hit the separator `S(C)`. -/
private theorem exists_mem_S_of_isChain (hC : C.Separates G T v) :
    ∀ {p : List V} {a b : V}, p.IsChain G.Adj → p.head? = some a → p.getLast? = some b →
      a ∈ C.R → b ∉ C.R → ∃ x ∈ p, x ∈ C.S
  | [], _, _, _, hhead, _, _, _ => by simp only [List.head?_nil, reduceCtorEq] at hhead
  | [x], a, b, _, hhead, hlast, ha, hb => by
    have hxa : x = a := Option.some.inj hhead
    have hxb : x = b := Option.some.inj hlast
    exact absurd (hxb ▸ hxa.symm ▸ ha) hb
  | x :: y :: rest, a, b, hchain, hhead, hlast, ha, hb => by
    have hxa : x = a := Option.some.inj hhead
    rw [List.isChain_cons_cons] at hchain
    rcases hC.cover y with hyL | hyS | hyR
    · exact absurd hchain.left (hC.no_edge x (hxa ▸ ha) y hyL)
    · exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, hyS⟩
    · have hlast' : (y :: rest).getLast? = some b := by
        simpa only [List.getLast?_cons_cons] using hlast
      obtain ⟨z, hz, hzS⟩ := hC.exists_mem_S_of_isChain hchain.right rfl hlast' hyR hb
      exact ⟨z, List.mem_cons_of_mem _ hz, hzS⟩

/-- Every directed path from `v` to a terminal `t ∈ T` hits the separator `S(C)`. -/
theorem exists_mem_S_of_isTerminalPath (hC : C.Separates G T v) {t : V} {p : List V}
    (hp : IsTerminalPath G T v t p) : ∃ x ∈ p, x ∈ C.S :=
  hC.exists_mem_S_of_isChain hp.isChain hp.head?_eq hp.getLast?_eq hC.mem_R
    (Finset.disjoint_left.mp hC.disjoint_T_R hp.mem_terminals)

end Cut.Separates

/-- Weak duality: the size of a vertex-disjoint family of terminal paths from `v` is at most the
size of any cut separating `v` from `T`. -/
theorem IsDisjointTerminalPaths.card_le_cut_size {G : Digraph V} {T : Finset V} {v : V} {r : ℕ}
    {P : Fin r → List V} (hP : IsDisjointTerminalPaths G T v P) {C : Cut V}
    (hC : C.Separates G T v) : r ≤ C.size := by
  have hex : ∀ i, ∃ x ∈ P i, x ∈ C.S := fun i => by
    obtain ⟨t, hp⟩ := hP.isTerminalPath i
    exact hC.exists_mem_S_of_isTerminalPath hp
  choose x hxP hxS using hex
  let f : Fin r → {y // y ∈ C.S} := fun i => ⟨x i, hxS i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hxeq : x i = x j := congrArg Subtype.val hij
    have hxv : x i = v := hP.eq_of_mem hne (x i) (hxP i) (hxeq ▸ hxP j)
    exact Finset.disjoint_left.mp hC.disjoint_SR (hxS i) (hxv ▸ hC.mem_R)
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Cut.size, Fintype.card_fin, Fintype.card_coe] using hcard

/-- Weak duality for `κ_G(v)`: every cut separating `v` from `T` has size at least `κ_G(v)`. -/
theorem terminalConnectivity_le_cut_size {G : Digraph V} {T : Finset V} {v : V} {C : Cut V}
    (hC : C.Separates G T v) : terminalConnectivity G T v ≤ C.size :=
  csSup_le (nonempty_terminalConnectivity G T v) fun _ ⟨_, hP⟩ => hP.card_le_cut_size hC

end Papers.arxiv_2608_30945

end
