/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Basic.Graph
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.Unweighted.PathFamily

/-!
# Hall-deficient terminal sets and pre-terminal matchings (Lemmas 4.6, 4.7, and 4.8)

Formalization of Lemmas 4.6, 4.7, and 4.8 of Section 4.2 of arXiv:2608.30945v1:

* `IsMinimalHallDeficient`: a terminal subset `S ⊆ T` that is inclusion-minimal subject to
  `|S| > |PT(G, S)|`.
* `lemma_4_6` (Structure of a minimal Hall-deficient set): for any minimal Hall-deficient `S`
  and any `t ∈ S`, every subset of `S \ {t}` satisfies Hall's condition, there is a matching
  between `S \ {t}` and `PT(G, S)` saturating both sides, and `|PT(G, S)| = |S| - 1`.
* `lemma_4_7` (Hall-deficient terminals are not essential outside their neighbourhood): no
  terminal `t ∈ S` is essential for any non-terminal `v ∉ PT(G, S)`, proved by rerouting the
  last edges of paths ending in `S` along the saturating matching of Lemma 4.6.
* `lemma_4_8` (Pre-terminal matching): under the Flow-Essential Assignment Condition with
  strictly positive capacities, there is a matching from `PT(G, T)` to `T` saturating `T`.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-- `S ⊆ T` is inclusion-minimal subject to `|S| > |PT(G, S)|` (Section 4.2, Lemmas 4.6–4.7). -/
structure IsMinimalHallDeficient (G : Digraph V) (T S : Finset V) : Prop where
  /-- `S` is a subset of the terminal set `T`. -/
  subset : S ⊆ T
  /-- `S` is Hall-deficient: `|PT(G, S)| < |S|`. -/
  deficient : (preTerminals G T S).ncard < S.card
  /-- Every proper subset of `S` satisfies Hall's condition. -/
  minimal : ∀ S' ⊂ S, S'.card ≤ (preTerminals G T S').ncard

/-- The structural conclusions of Lemma 4.6 for a minimal Hall-deficient set `S ⊆ T`. -/
structure MinimalHallDeficientStructure [DecidableEq V] (G : Digraph V) (T S : Finset V) :
    Prop where
  /-- Every subset `S' ⊆ S \ {t}` satisfies Hall's condition `|S'| ≤ |PT(G, S')|`. -/
  hall_sub : ∀ t ∈ S, ∀ S' ⊆ S.erase t, S'.card ≤ (preTerminals G T S').ncard
  /-- For every `t ∈ S`, there is a matching between `S \ {t}` and `PT(G, S)` saturating both
  sides. -/
  exists_matching : ∀ t ∈ S,
    ∃ e : {u // u ∈ S.erase t} ≃ {p // p ∈ preTerminals G T S}, ∀ u, G.Adj (e u).1 u.1
  /-- `|PT(G, S)| = |S| - 1`. -/
  card_preTerminals : (preTerminals G T S).ncard = S.card - 1

/-- `f` is a matching from pre-terminals `PT(G, T)` to `T` saturating `T` (Lemma 4.8):
distinct pre-terminals `f t ∈ PT(G, T)` with directed edges `(f t, t)` for all `t ∈ T`. -/
structure IsPreTerminalMatching (G : Digraph V) (T : Finset V) (f : {t // t ∈ T} → V) : Prop where
  /-- Distinct terminals are matched to distinct pre-terminals. -/
  injective : Function.Injective f
  /-- Every matched vertex is a pre-terminal. -/
  mem_preTerminals : ∀ t, f t ∈ preTerminals G T T
  /-- Each matched pre-terminal has a directed edge to its terminal. -/
  adj : ∀ t, G.Adj (f t) t.1

/-! ### Hall's theorem for pre-terminals -/

/-- `preTerminals G T` is monotone in the terminal subset. -/
theorem preTerminals_mono {G : Digraph V} {T S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    preTerminals G T S₁ ⊆ preTerminals G T S₂ := by
  intro p ⟨hpT, t, ht, hadj⟩
  exact ⟨hpT, t, h ht, hadj⟩

/-- Hall's theorem specialized to the bipartite graph between `U` and `PT(G, U)`: Hall's
condition holds on all subsets of `U` iff there is an injective choice of adjacent non-terminals
for every `u ∈ U`. -/
private theorem hall_preTerminals_iff [Finite V] (G : Digraph V) (T U : Finset V) :
    (∀ S' ⊆ U, S'.card ≤ (preTerminals G T S').ncard) ↔
      ∃ f : {u // u ∈ U} → V, Function.Injective f ∧ ∀ u, f u ∉ T ∧ G.Adj (f u) u.1 := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let N : {u // u ∈ U} → Finset V :=
    fun u => Finset.univ.filter fun p => p ∉ T ∧ G.Adj p u.1
  have hbiUnion_coe : ∀ s : Finset {u // u ∈ U},
      ((s.biUnion N : Finset V) : Set V) = preTerminals G T (s.image Subtype.val) := by
    intro s
    ext p
    simp only [Finset.mem_coe, Finset.mem_biUnion, N, Finset.mem_filter, Finset.mem_univ,
      true_and, preTerminals, Set.mem_ofPred_eq, Finset.mem_image, Subtype.exists]
    exact ⟨fun ⟨u, hu, hus, hpT, hadj⟩ => ⟨hpT, u, ⟨u, hu, hus, rfl⟩, hadj⟩,
      fun ⟨hpT, u, ⟨_, hu, hus, rfl⟩, hadj⟩ => ⟨u, hu, hus, hpT, hadj⟩⟩
  have hhall : (∀ S' ⊆ U, S'.card ≤ (preTerminals G T S').ncard) ↔
      ∀ s : Finset {u // u ∈ U}, s.card ≤ (s.biUnion N).card := by
    constructor
    · intro h s
      have himg_sub : s.image Subtype.val ⊆ U := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        exact u.2
      have h1 := h (s.image Subtype.val) himg_sub
      rw [Finset.card_image_of_injective s Subtype.val_injective, ← hbiUnion_coe s,
        Set.ncard_coe_finset] at h1
      exact h1
    · intro h S' hS'
      let s : Finset {u // u ∈ U} := Finset.univ.filter fun u => u.1 ∈ S'
      have himg : s.image Subtype.val = S' := by
        ext x
        simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_univ, true_and,
          Subtype.exists]
        exact ⟨fun ⟨_, _, hx, heq⟩ => heq ▸ hx, fun hx => ⟨x, hS' hx, hx, rfl⟩⟩
      have h1 := h s
      rw [← Finset.card_image_of_injective s Subtype.val_injective, himg,
        ← Set.ncard_coe_finset (s.biUnion N), hbiUnion_coe s, himg] at h1
      exact h1
  rw [hhall, Finset.all_card_le_biUnion_card_iff_exists_injective N]
  simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]

/-! ### Lemma 4.6: Structure of a minimal Hall-deficient set -/

/-- For a minimal Hall-deficient set `S ⊆ T` and any `t ∈ S`, `|PT(G, S)| = |S| - 1`. -/
private theorem minimalHallDeficient_card_eq [Finite V] {G : Digraph V} {T S : Finset V}
    (hS : IsMinimalHallDeficient G T S) {t : V} (ht : t ∈ S) :
    (preTerminals G T S).ncard = S.card - 1 := by
  classical
  have hssub : S.erase t ⊂ S := Finset.erase_ssubset ht
  have hlow : (S.erase t).card ≤ (preTerminals G T (S.erase t)).ncard := hS.minimal _ hssub
  have hmono : (preTerminals G T (S.erase t)).ncard ≤ (preTerminals G T S).ncard :=
    Set.ncard_le_ncard (preTerminals_mono (Finset.erase_subset t S)) (Set.toFinite _)
  have her : (S.erase t).card = S.card - 1 := Finset.card_erase_of_mem ht
  have hdef := hS.deficient
  omega

/-- **Lemma 4.6** (Section 4.2, Structure of a minimal Hall-deficient set):
If `S ⊆ T` is inclusion-minimal subject to `|S| > |PT(G, S)|`, then for every `t ∈ S`:
1. every subset `S' ⊆ S \ {t}` satisfies `|S'| ≤ |PT(G, S')|`;
2. there is a matching between `S \ {t}` and `PT(G, S)` saturating both sides; and
3. `|PT(G, S)| = |S| - 1`. -/
theorem lemma_4_6 [Finite V] [DecidableEq V] (G : Digraph V) (T S : Finset V)
    (hS : IsMinimalHallDeficient G T S) :
    MinimalHallDeficientStructure G T S := by
  have : Fintype V := Fintype.ofFinite V
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hS.deficient)
  have hhall_sub : ∀ t ∈ S, ∀ S' ⊆ S.erase t, S'.card ≤ (preTerminals G T S').ncard := by
    intro t ht S' hS'
    exact hS.minimal S' (lt_of_le_of_lt hS' (Finset.erase_ssubset ht))
  have hcard : (preTerminals G T S).ncard = S.card - 1 := by
    obtain ⟨t₀, ht₀⟩ := hS_ne
    exact minimalHallDeficient_card_eq hS ht₀
  refine ⟨hhall_sub, ?_, hcard⟩
  intro t ht
  obtain ⟨f, hfinj, hfspec⟩ := (hall_preTerminals_iff G T (S.erase t)).mp (hhall_sub t ht)
  have hfmem : ∀ u : {u // u ∈ S.erase t}, f u ∈ preTerminals G T S := fun u =>
    ⟨(hfspec u).left, u.1, Finset.mem_of_mem_erase u.2, (hfspec u).right⟩
  let g : {u // u ∈ S.erase t} → {p // p ∈ preTerminals G T S} := fun u => ⟨f u, hfmem u⟩
  have hginj : Function.Injective g := fun u₁ u₂ h => hfinj (congrArg Subtype.val h)
  classical
  have hcard_eq : Fintype.card {u // u ∈ S.erase t} =
      Fintype.card {p // p ∈ preTerminals G T S} := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem ht, ← hcard,
      Set.ncard_eq_toFinset_card' (preTerminals G T S), ← Set.toFinset_card]
  have hgbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hginj, hcard_eq⟩
  exact ⟨Equiv.ofBijective g hgbij, fun u => (hfspec u).right⟩

/-! ### Lemma 4.7: Hall-deficient terminals are not essential outside their neighbourhood -/

/-- Rerouting a single path of a disjoint family along a saturating matching between
`PT(G, S)` and `S \ {t}`: paths ending outside `S` stay unchanged, while paths ending in `S`
have their last edge replaced by the matching edge out of their penultimate vertex. -/
private noncomputable def reroutePath [DecidableEq V] {G : Digraph V} {T S : Finset V}
    {v t : V} (e : {u // u ∈ S.erase t} ≃ {p // p ∈ preTerminals G T S})
    (hvT : v ∉ T) {u : V} {p : List V} (hp : IsTerminalPath G T v u p) : List V :=
  if huS : u ∈ S then
    let u_pen := p.dropLast.getLast (hp.dropLast_ne_nil hvT)
    let hpt : u_pen ∈ preTerminals G T S :=
      ⟨hp.penultimate_not_mem hvT, u, huS, hp.penultimate_adj hvT⟩
    p.dropLast ++ [(e.symm ⟨u_pen, hpt⟩).1]
  else
    p

/-- Properties of `reroutePath`: it is a terminal path avoiding endpoint `t`, its `dropLast`
coincides with `p.dropLast`, and when `u ∈ S` its endpoint is the matched terminal in `S \ {t}`. -/
private theorem reroutePath_spec [DecidableEq V] {G : Digraph V} {T S : Finset V}
    {v t : V} (hSsub : S ⊆ T) (ht : t ∈ S)
    (e : {u // u ∈ S.erase t} ≃ {p // p ∈ preTerminals G T S})
    (he_adj : ∀ u, G.Adj (e u).1 u.1)
    (hvT : v ∉ T) {u : V} {p : List V} (hp : IsTerminalPath G T v u p) :
    let q := reroutePath e hvT hp
    ∃ w ∈ T, IsTerminalPath G T v w q ∧ w ≠ t ∧ q.dropLast = p.dropLast ∧
      (u ∉ S → w = u) ∧
      (∀ huS : u ∈ S,
        let hpt : p.dropLast.getLast (hp.dropLast_ne_nil hvT) ∈ preTerminals G T S :=
          ⟨hp.penultimate_not_mem hvT, u, huS, hp.penultimate_adj hvT⟩
        w = (e.symm ⟨p.dropLast.getLast (hp.dropLast_ne_nil hvT), hpt⟩).1) := by
  by_cases huS : u ∈ S
  · let u_pen := p.dropLast.getLast (hp.dropLast_ne_nil hvT)
    let hpt : u_pen ∈ preTerminals G T S :=
      ⟨hp.penultimate_not_mem hvT, u, huS, hp.penultimate_adj hvT⟩
    have hq : reroutePath e hvT hp = p.dropLast ++ [(e.symm ⟨u_pen, hpt⟩).1] := by
      rw [reroutePath, dite_eq_left_of_eq_true (eq_true huS)]
    let w_sub := e.symm ⟨u_pen, hpt⟩
    have hwT : w_sub.1 ∈ T := hSsub (Finset.mem_of_mem_erase w_sub.2)
    have hw_ne : w_sub.1 ≠ t := (Finset.mem_erase.mp w_sub.2).left
    have hadj_w : G.Adj u_pen w_sub.1 := by
      have h1 := he_adj w_sub
      have h2 : (e w_sub).1 = u_pen := congrArg Subtype.val (e.apply_symm_apply ⟨u_pen, hpt⟩)
      rwa [h2] at h1
    refine ⟨w_sub.1, hwT, hq.symm ▸ hp.rerouteLast hvT hwT hadj_w, hw_ne, ?_,
      fun h => absurd huS h, fun _ => rfl⟩
    rw [hq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ []), List.dropLast_singleton,
      List.append_nil]
  · have hq : reroutePath e hvT hp = p := by
      rw [reroutePath, dite_eq_right_of_eq_false (eq_false huS)]
    refine ⟨u, hp.left, hq.symm ▸ hp, fun heq => huS (heq ▸ ht), by rw [hq], fun _ => rfl,
      fun h => absurd h huS⟩

/-- Rerouting an entire disjoint terminal-path family along `e` preserves pairwise
vertex-disjointness and distinctness of endpoints, while avoiding terminal `t`. -/
private theorem reroute_family [DecidableEq V] {G : Digraph V} {T S : Finset V}
    {v t : V} {r : ℕ} {P : Fin r → List V}
    (hSsub : S ⊆ T) (ht : t ∈ S) (hvT : v ∉ T) (hvPT : v ∉ preTerminals G T S)
    (e : {u // u ∈ S.erase t} ≃ {p // p ∈ preTerminals G T S})
    (he_adj : ∀ u, G.Adj (e u).1 u.1)
    (hP : IsDisjointTerminalPaths G T v P) :
    ∃ Q : Fin r → List V,
      IsDisjointTerminalPaths (removeVertex G t) (T.erase t) v Q := by
  choose U hU using hP.isTerminalPath
  let Q : Fin r → List V := fun i => reroutePath e hvT (hU i)
  choose W hWT hQpath hWne hQdl hWout hWin using
    fun i => reroutePath_spec hSsub ht e he_adj hvT (hU i)
  have hends : Pairwise fun i j => (Q i).getLast? ≠ (Q j).getLast? := by
    intro i j hij heq
    rw [(hQpath i).getLast?_eq, (hQpath j).getLast?_eq, Option.some.injEq] at heq
    by_cases hi : U i ∈ S <;> by_cases hj : U j ∈ S
    · rw [hWin i hi, hWin j hj] at heq
      have hpen_eq : (P i).dropLast.getLast ((hU i).dropLast_ne_nil hvT) =
          (P j).dropLast.getLast ((hU j).dropLast_ne_nil hvT) :=
        congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
      have heqv := hP.eq_of_mem hij _
        (List.mem_of_mem_dropLast (List.getLast_mem ((hU i).dropLast_ne_nil hvT)))
        (hpen_eq.symm ▸ List.mem_of_mem_dropLast (List.getLast_mem ((hU j).dropLast_ne_nil hvT)))
      exact hvPT ⟨hvT, U i, hi, heqv ▸ (hU i).penultimate_adj hvT⟩
    · rw [hWin i hi, hWout j hj] at heq
      exact hj (heq ▸ Finset.mem_of_mem_erase (e.symm _).2)
    · rw [hWout i hi, hWin j hj] at heq
      exact hi (heq.symm ▸ Finset.mem_of_mem_erase (e.symm _).2)
    · rw [hWout i hi, hWout j hj] at heq
      exact hP.ends_ne hij ((hU i).getLast?_eq.trans
        ((congrArg some heq).trans (hU j).getLast?_eq.symm))
  have hQdisj : IsDisjointTerminalPaths G T v Q := by
    refine ⟨fun i => ⟨W i, hQpath i⟩, hends, fun i j hij x hxi hxj => ?_⟩
    rcases (hQpath i).mem_dropLast_or_eq hxi with hdi | rfl
    · rcases (hQpath j).mem_dropLast_or_eq hxj with hdj | rfl
      · rw [hQdl i] at hdi; rw [hQdl j] at hdj
        exact hP.eq_of_mem hij x (List.mem_of_mem_dropLast hdi) (List.mem_of_mem_dropLast hdj)
      · exact absurd (hWT j) ((hQpath i).not_mem_terminals_dropLast _ hdi)
    · rcases (hQpath j).mem_dropLast_or_eq hxj with hdj | hweq
      · exact absurd (hWT i) ((hQpath j).not_mem_terminals_dropLast _ hdj)
      · exact absurd ((hQpath i).getLast?_eq.trans
          ((congrArg some hweq).trans (hQpath j).getLast?_eq.symm)) (hends hij)
  have havoid : ∀ i, (Q i).getLast? ≠ some t := fun i heq =>
    hWne i (Option.some.inj ((hQpath i).getLast?_eq.symm.trans heq))
  exact ⟨Q, (isDisjointTerminalPaths_removeVertex_iff (hSsub ht)).mpr ⟨hQdisj, havoid⟩⟩

/-- **Lemma 4.7** (Section 4.2, Hall-deficient terminals are not essential outside their
neighbourhood): If `S ⊆ T` is inclusion-minimal subject to `|S| > |PT(G, S)|`, then no terminal
`t ∈ S` is essential for any non-terminal `v ∉ PT(G, S)`. -/
theorem lemma_4_7 [Finite V] [DecidableEq V] (G : Digraph V) (T S : Finset V)
    (hS : IsMinimalHallDeficient G T S) {t v : V}
    (ht : t ∈ S) (hvT : v ∉ T) (hvPT : v ∉ preTerminals G T S) :
    ¬ IsEssential G T t v := by
  intro hess
  obtain ⟨e, he_adj⟩ := (lemma_4_6 G T S hS).exists_matching t ht
  obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity G T v
  obtain ⟨Q, hQ⟩ := reroute_family hS.subset ht hvT hvPT e he_adj hP
  have hle : terminalConnectivity G T v ≤ terminalConnectivity (removeVertex G t) (T.erase t) v :=
    hQ.le_terminalConnectivity
  have heq := hess.connectivity_eq
  omega

/-- Equivalent form of Lemma 4.7: if `t ∈ S` is essential for `v` where `S` is minimal
Hall-deficient, then `v ∈ PT(G, S)`. -/
theorem mem_preTerminals_of_isEssential [Finite V] [DecidableEq V] {G : Digraph V}
    {T S : Finset V} (hS : IsMinimalHallDeficient G T S) {t v : V}
    (ht : t ∈ S) (hess : IsEssential G T t v) :
    v ∈ preTerminals G T S := by
  by_contra hvPT
  exact lemma_4_7 G T S hS ht hess.not_mem hvPT hess

/-! ### Lemma 4.8: Existence of a matching from pre-terminals to terminals -/

/-- Any Hall-deficient subset of `T` contains an inclusion-minimal Hall-deficient subset of `T`. -/
private theorem exists_minimalHallDeficient {G : Digraph V} {T S₀ : Finset V}
    (hsub : S₀ ⊆ T) (hdef : (preTerminals G T S₀).ncard < S₀.card) :
    ∃ S, IsMinimalHallDeficient G T S := by
  classical
  let D : Finset (Finset V) :=
    T.powerset.filter fun S => (preTerminals G T S).ncard < S.card
  have hDne : D.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hdef⟩⟩
  obtain ⟨S, hSm, hSmin⟩ := Finset.exists_min_image D Finset.card hDne
  obtain ⟨hSpow, hSdef⟩ := Finset.mem_filter.mp hSm
  refine ⟨S, Finset.mem_powerset.mp hSpow, hSdef, ?_⟩
  intro S' hssub
  by_contra hlt
  push Not at hlt
  have hS'_mem : S' ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hssub.subset.trans (Finset.mem_powerset.mp hSpow)), hlt⟩
  have hle : S.card ≤ S'.card := hSmin S' hS'_mem
  have hlt_card : S'.card < S.card := Finset.card_lt_card hssub
  omega

/-- **Lemma 4.8** (Section 4.2): If `(G, T, c, σ)` satisfies the Flow-Essential Assignment
Condition and every terminal has positive capacity `c t > 0`, then there is a matching from
`PT(G, T)` to `T` saturating `T`, i.e. distinct pre-terminals `f t ∈ PT(G, T)` with edges
`(f t, t)` for all `t ∈ T`. -/
theorem lemma_4_8 [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c : V → ℕ) (σ : V → V)
    (hσ : IsFlowEssentialAssignment G T c σ) (hc : ∀ t ∈ T, 0 < c t) :
    ∃ f : {t // t ∈ T} → V, IsPreTerminalMatching G T f := by
  by_contra hno
  have hnot_hall : ¬ (∀ S' ⊆ T, S'.card ≤ (preTerminals G T S').ncard) := by
    intro hhall
    obtain ⟨f, hfinj, hfspec⟩ := (hall_preTerminals_iff G T T).mp hhall
    exact hno ⟨f, hfinj, fun t => ⟨(hfspec t).left, t.1, t.2, (hfspec t).right⟩,
      fun t => (hfspec t).right⟩
  push Not at hnot_hall
  obtain ⟨S₀, hS₀sub, hS₀def⟩ := hnot_hall
  obtain ⟨S, hS⟩ := exists_minimalHallDeficient hS₀sub hS₀def
  have hne_assgn : ∀ u : {u // u ∈ S}, (assignedTo T σ u.1).Nonempty := by
    intro u
    have hpos : 0 < (assignedTo T σ u.1).card := by
      rw [hσ.right u.1 (hS.subset u.2)]
      exact hc u.1 (hS.subset u.2)
    exact Finset.card_pos.mp hpos
  let v : {u // u ∈ S} → V := fun u => (hne_assgn u).choose
  have hv_mem : ∀ u : {u // u ∈ S}, v u ∈ assignedTo T σ u.1 := fun u => (hne_assgn u).choose_spec
  have hv_inj : Function.Injective v := by
    intro u₁ u₂ heq
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp (hv_mem u₁)
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp (hv_mem u₂)
    exact Subtype.ext (h1.symm.trans ((congrArg σ heq).trans h2))
  have hv_pt : ∀ u : {u // u ∈ S}, v u ∈ preTerminals G T S := by
    intro u
    obtain ⟨hvT, hσv⟩ := (Finset.mem_filter.mp (hv_mem u)).right
    have hess : IsEssential G T u.1 (v u) := hσv ▸ hσ.left (v u) hvT
    exact mem_preTerminals_of_isEssential hS u.2 hess
  classical
  let v' : {u // u ∈ S} → {p // p ∈ preTerminals G T S} := fun u => ⟨v u, hv_pt u⟩
  have hle : Fintype.card {u // u ∈ S} ≤ Fintype.card {p // p ∈ preTerminals G T S} :=
    Fintype.card_le_of_injective v' (fun u₁ u₂ h => hv_inj (congrArg Subtype.val h))
  rw [Fintype.card_coe, ← Set.toFinset_card,
    ← Set.ncard_eq_toFinset_card' (preTerminals G T S)] at hle
  have hdef := hS.deficient
  omega

end Papers.arxiv_2608_30945

end
