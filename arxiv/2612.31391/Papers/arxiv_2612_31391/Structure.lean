/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, "Sharp Bounds for the Reduced
   Sigma Index of Trees", arXiv:2612.31391 (v1), https://arxiv.org/abs/2612.31391.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_31391.Defs
import Papers.arxiv_2612_31391.Identities
public import Papers.arxiv_2612_31391.Rooted
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Lemma 2.3 and the path and star characterizations

* `lemma_2_3`: Lemma 2.3 (degree sum, no two adjacent leaves, the vertices of degree at least
  two induce a subtree, `n₁ ≥ Δ`);
* `numLeaves_eq`: the identity `n₁ = 2 + ∑_v max(d(v) - 2, 0)` from the proof of Lemma 2.3, and
  its consequences `two_le_numLeaves`, `degree_le_two_of_numLeaves_eq_two`;
* `isStarGraph_iff`: a tree is a star iff at most one vertex has degree at least two;
* `isPathGraph_iff`: a tree of order at least two is a path iff all degrees are at most two.
-/

public section

namespace Papers.arxiv_2612_31391

open SimpleGraph Finset

variable {V : Type*} {T : SimpleGraph V}

/-! ### Lemma 2.3 -/

/-- Lemma 2.3, first claim: in a tree of order `n`, `∑_v d(v) = 2(n - 1)`. -/
theorem sum_degree_eq [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) :
    ∑ v, T.degree v = 2 * (Fintype.card V - 1) := by
  rw [sum_degrees_eq_twice_card_edges, ← hT.card_edgeFinset, Nat.add_sub_cancel]

/-- The degree sum of a tree, as an integer identity. -/
theorem sum_degree_int_eq [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) :
    ∑ v, (T.degree v : ℤ) = 2 * (Fintype.card V : ℤ) - 2 := by
  have h := hT.card_edgeFinset
  rw [sum_degree_int T]
  omega

/-- A leaf has only one neighbour. -/
theorem eq_of_adj_of_degree_eq_one [Fintype V] [DecidableRel T.Adj] {a b c : V}
    (ha : T.degree a = 1) (hb : T.Adj a b) (hc : T.Adj a c) : b = c := by
  have h : #(T.neighborFinset a) ≤ 1 := by rw [card_neighborFinset_eq_degree, ha]
  exact card_le_one.mp h b ((mem_neighborFinset T a b).mpr hb) c
    ((mem_neighborFinset T a c).mpr hc)

/-- Lemma 2.3, second claim: in a tree of order `n ≥ 3` no two leaves are adjacent. -/
theorem not_adj_of_degree_eq_one [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 3 ≤ Fintype.card V) {a b : V} (ha : T.degree a = 1) (hb : T.degree b = 1) :
    ¬ T.Adj a b := by
  classical
  intro hab
  have hlt : #({a, b} : Finset V) < #(univ : Finset V) := by
    rw [card_univ]
    exact card_le_two.trans_lt (by omega)
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hwa : w ≠ a := fun h => hw (by simp [h])
  have hwb : w ≠ b := fun h => hw (by simp [h])
  have h1 := dist_pos a hT hwa
  have hd : 2 ≤ T.dist a w := by
    by_contra hlt2
    have hadj : T.Adj a w := dist_eq_one_iff_adj.mp (by omega)
    exact hwb (eq_of_adj_of_degree_eq_one ha hadj hab)
  have hy := dist_iterate_par a hT w (T.dist a w - 2) (by omega)
  have hy0 : (par T a)^[T.dist a w - 2] w ≠ a := ne_root_of_dist_pos (T := T) a (by omega)
  have hp := dist_par a hT hy0
  have hpy : par T a ((par T a)^[T.dist a w - 2] w) ≠ a :=
    ne_root_of_dist_pos (T := T) a (by omega)
  have h2 := two_le_degree_par a hT hy0 hpy
  have hpb : par T a ((par T a)^[T.dist a w - 2] w) = b :=
    eq_of_adj_of_degree_eq_one ha (dist_eq_one_iff_adj.mp (by omega)) hab
  rw [hpb, hb] at h2
  omega

/-- A tree of order at least three has a vertex of degree at least two. -/
theorem exists_two_le_degree [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 3 ≤ Fintype.card V) : ∃ v, 2 ≤ T.degree v := by
  have h : ∑ _v : V, 1 < ∑ v, T.degree v := by
    rw [sum_degree_eq hT, sum_const, card_univ, smul_eq_mul, mul_one]
    omega
  obtain ⟨v, -, hv⟩ := exists_lt_of_sum_lt h
  exact ⟨v, hv⟩

/-- In a tree rooted at a vertex `s` of degree at least two, every vertex of degree at least two
is joined to `s` inside the subgraph induced by the vertices of degree at least two. -/
theorem reachable_induce_two_le_degree [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) {s : V}
    (hs : 2 ≤ T.degree s) :
    ∀ d w (hw : 2 ≤ T.degree w), T.dist s w = d →
      (T.induce {v | 2 ≤ T.degree v}).Reachable ⟨s, hs⟩ ⟨w, hw⟩
  | 0, w, hw, h => by
    obtain rfl := (dist_eq_zero_iff s hT).mp h
    exact Reachable.refl _
  | d + 1, w, hw, h => by
    have hws : w ≠ s := ne_root_of_dist_pos (T := T) s (by omega)
    have hpd := dist_par s hT hws
    have hadj := adj_par s hT hws
    by_cases hp : par T s w = s
    · rw [hp] at hadj
      have hi : (T.induce {v | 2 ≤ T.degree v}).Adj ⟨s, hs⟩ ⟨w, hw⟩ := induce_adj.mpr hadj.symm
      exact hi.reachable
    · have h2 := two_le_degree_par s hT hws hp
      have hi : (T.induce {v | 2 ≤ T.degree v}).Adj ⟨par T s w, h2⟩ ⟨w, hw⟩ :=
        induce_adj.mpr hadj.symm
      exact (reachable_induce_two_le_degree hT hs d _ h2 (by omega)).trans hi.reachable

/-- Lemma 2.3, third claim: in a tree of order `n ≥ 3` the vertices of degree at least two
induce a (nonempty, connected) subtree. -/
theorem isTree_induce_two_le_degree [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 3 ≤ Fintype.card V) : (T.induce {v | 2 ≤ T.degree v}).IsTree := by
  obtain ⟨s, hs⟩ := exists_two_le_degree hT hn
  have hpre : (T.induce {v | 2 ≤ T.degree v}).Preconnected := by
    rintro ⟨u, hu⟩ ⟨w, hw⟩
    exact (reachable_induce_two_le_degree hT hs _ u hu rfl).symm.trans
      (reachable_induce_two_le_degree hT hs _ w hw rfl)
  have : Nonempty ({v | 2 ≤ T.degree v} : Set V) := ⟨⟨s, hs⟩⟩
  exact ⟨⟨hpre⟩, hT.isAcyclic.induce _⟩

/-- The identity `n₁ = 2 + ∑_{d(v) ≥ 3} (d(v) - 2)` from the proof of Lemma 2.3, written as
`n₁ = 2 + ∑_v max(d(v) - 2, 0)`, for trees of order at least two. -/
theorem numLeaves_eq [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) :
    (numLeaves T : ℤ) = 2 + ∑ v, max ((T.degree v : ℤ) - 2) 0 := by
  have hpt : ∀ v, (T.degree v : ℤ) - 2 =
      max ((T.degree v : ℤ) - 2) 0 - (if T.degree v = 1 then 1 else 0) := by
    intro v
    have := one_le_degree hT hn v
    split_ifs with h
    · rw [h]
      norm_num
    · rw [max_eq_left (by omega)]
      ring
  have hb : ∑ v, (if T.degree v = 1 then (1 : ℤ) else 0) = numLeaves T := by
    rw [sum_boole]
    rfl
  have h2 : ∑ v, ((T.degree v : ℤ) - 2) = -2 := by
    rw [sum_sub_distrib, sum_degree_int_eq hT, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [sum_congr rfl fun v _ => hpt v, sum_sub_distrib, hb] at h2
  linarith

/-- Every tree of order at least two has at least two leaves. -/
theorem two_le_numLeaves [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) : 2 ≤ numLeaves T := by
  have h := numLeaves_eq hT hn
  have : 0 ≤ ∑ v, max ((T.degree v : ℤ) - 2) 0 := sum_nonneg fun v _ => le_max_right _ _
  omega

/-- Lemma 2.3, fourth claim: `n₁ ≥ Δ` (for trees of order at least two). -/
theorem maxDegree_le_numLeaves [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) : T.maxDegree ≤ numLeaves T := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v, hv⟩ := T.exists_maximal_degree_vertex
  have h := numLeaves_eq hT hn
  have h1 : max ((T.degree v : ℤ) - 2) 0 ≤ ∑ w, max ((T.degree w : ℤ) - 2) 0 :=
    single_le_sum (f := fun w => max ((T.degree w : ℤ) - 2) 0) (fun w _ => le_max_right _ _)
      (mem_univ v)
  have h2 := le_max_left ((T.degree v : ℤ) - 2) 0
  rw [hv]
  omega

/-- A tree with exactly two leaves has maximum degree at most two. -/
theorem degree_le_two_of_numLeaves_eq_two [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (h2 : numLeaves T = 2) (v : V) :
    T.degree v ≤ 2 := by
  have h := numLeaves_eq hT hn
  rw [h2] at h
  have hz : ∑ w, max ((T.degree w : ℤ) - 2) 0 = 0 := by omega
  have h0 := (sum_eq_zero_iff_of_nonneg (fun w _ => le_max_right _ _)).mp hz v (mem_univ v)
  have h3 := le_max_left ((T.degree v : ℤ) - 2) 0
  omega

/-- **Lemma 2.3.** Let `T` be a tree of order `n ≥ 3` with `n₁` leaves and maximum degree `Δ`.
Then `∑_v d(v) = 2(n - 1)`, no two leaves are adjacent, the vertices of degree at least two
induce a connected subtree, and `n₁ ≥ Δ`. -/
theorem lemma_2_3 [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 3 ≤ Fintype.card V) :
    ∑ v, T.degree v = 2 * (Fintype.card V - 1) ∧
      (∀ a b, T.degree a = 1 → T.degree b = 1 → ¬ T.Adj a b) ∧
      (T.induce {v | 2 ≤ T.degree v}).IsTree ∧ T.maxDegree ≤ numLeaves T :=
  ⟨sum_degree_eq hT, fun _ _ ha hb => not_adj_of_degree_eq_one hT hn ha hb,
    isTree_induce_two_le_degree hT hn, maxDegree_le_numLeaves hT (by omega)⟩

/-! ### Stars and paths -/

/-- If no non-root vertex has more than one child, children of the same vertex coincide. -/
theorem eq_of_par_eq [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) {ρ : V}
    (hdeg : ∀ w, w ≠ ρ → T.degree w ≤ 2) {x y : V} (hx : x ≠ ρ) (hy : y ≠ ρ)
    (hp : par T ρ x ≠ ρ) (hxy : par T ρ x = par T ρ y) : x = y := by
  classical
  have h := degree_eq_of_ne ρ hT hp
  have h2 := hdeg _ hp
  have hle : #({z | z ≠ ρ ∧ par T ρ z = par T ρ x} : Finset V) ≤ 1 := by omega
  exact card_le_one.mp hle x ((mem_filter_univ _).mpr ⟨hx, rfl⟩) y
    ((mem_filter_univ _).mpr ⟨hy, hxy.symm⟩)

/-- A tree in which every non-root vertex is a child of the root is the star centred at the
root. -/
theorem eq_starGraph_of_forall_par [Finite V] (hT : T.IsTree) {c : V}
    (h : ∀ w, w ≠ c → par T c w = c) : T = starGraph c := by
  ext a b
  rw [adj_iff_par c hT, starGraph_adj]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · have hbc : b = c := hb.trans (h a ha)
      exact ⟨fun e => ha (e.trans hbc), Or.inr hbc⟩
    · have hac : a = c := ha.trans (h b hb)
      exact ⟨fun e => hb (e.symm.trans hac), Or.inl hac⟩
  · rintro ⟨hab, hac | hbc⟩
    · have hb : b ≠ c := fun e => hab (hac.trans e.symm)
      exact Or.inr ⟨hb, hac.trans (h b hb).symm⟩
    · have ha : a ≠ c := fun e => hab (e.trans hbc.symm)
      exact Or.inl ⟨ha, hbc.trans (h a ha).symm⟩

/-- A tree is a star if and only if at most one vertex has degree at least two. -/
theorem isStarGraph_iff [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) :
    IsStarGraph T ↔ #{v | 2 ≤ T.degree v} ≤ 1 := by
  constructor
  · rintro ⟨c, rfl⟩
    classical
    have hdeg : ∀ v, v ≠ c → (starGraph c).degree v = 1 := fun v hv => by
      convert degree_starGraph_of_ne_center hv
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter_univ] at ha hb
    by_cases hac : a = c
    · by_cases hbc : b = c
      · exact hac.trans hbc.symm
      · have := hdeg b hbc
        omega
    · have := hdeg a hac
      omega
  · intro h
    have : Nonempty V := hT.connected.nonempty
    obtain ⟨c, hc⟩ := T.exists_maximal_degree_vertex
    refine ⟨c, eq_starGraph_of_forall_par hT fun w hw => ?_⟩
    by_contra hp
    have h2 := two_le_degree_par c hT hw hp
    have h3 : T.degree (par T c w) ≤ T.degree c := by
      rw [← hc]
      exact T.degree_le_maxDegree _
    exact hp (card_le_one.mp h _ ((mem_filter_univ _).mpr h2) c
      ((mem_filter_univ _).mpr (by omega)))

/-- Every vertex of the path `P_n` has degree at most two. -/
theorem degree_pathGraph_le {n : ℕ} (u : Fin n) [Fintype ((pathGraph n).neighborSet u)] :
    (pathGraph n).degree u ≤ 2 := by
  rw [← card_neighborSet_eq_degree]
  have hinj : Function.Injective fun v : (pathGraph n).neighborSet u =>
      decide (u.val + 1 = v.val.val) := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ h
    rw [mem_neighborSet, pathGraph_adj] at hv hw
    have h' := decide_eq_decide.mp h
    refine Subtype.ext (Fin.ext ?_)
    dsimp only at h' ⊢
    by_cases hu : u.val + 1 = v.val
    · have := h'.mp hu
      omega
    · have := mt h'.mpr hu
      omega
  exact (Fintype.card_le_of_injective _ hinj).trans (by rw [Fintype.card_bool])

/-- A tree of order at least two all of whose degrees are at most two is the path `P_n`. -/
theorem nonempty_iso_pathGraph [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) (h : ∀ v, T.degree v ≤ 2) :
    Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨ρ, hρ⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hc : ∀ x y, x ≠ ρ → y ≠ ρ → par T ρ x ≠ ρ → par T ρ x = par T ρ y → x = y :=
    fun _ _ hx hy hp hxy => eq_of_par_eq hT (fun w _ => h w) hx hy hp hxy
  have hinj : ∀ a b, T.dist ρ a = T.dist ρ b → a = b := by
    intro a b hab
    by_cases ha : a = ρ
    · have hb : T.dist ρ b = 0 := by rw [← hab, ha, dist_self]
      exact ha.trans ((dist_eq_zero_iff ρ hT).mp hb).symm
    · have hb : b ≠ ρ := fun hb =>
        ha ((dist_eq_zero_iff ρ hT).mp (by rw [hab, hb, dist_self]))
      have hpos := dist_pos ρ hT ha
      exact eq_of_top_eq_of_dist_eq ρ hT hc (T.dist ρ a - 1) a b (by omega) (by omega)
        (eq_of_adj_of_degree_eq_one hρ (adj_top ρ hT ha) (adj_top ρ hT hb))
  let f : V → Fin (Fintype.card V) := fun w => ⟨T.dist ρ w, dist_lt_card ρ hT w⟩
  have hfv : ∀ w, (f w).val = T.dist ρ w := fun w => rfl
  have hf : Function.Injective f := fun a b hab => hinj a b (congrArg Fin.val hab)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, (Fintype.card_fin _).symm⟩
  refine ⟨⟨Equiv.ofBijective f hbij, fun {a b} => ?_⟩⟩
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, pathGraph_adj, hfv, hfv]
  constructor
  · rintro (h1 | h1)
    · have hb : b ≠ ρ := ne_root_of_dist_pos (T := T) ρ (by omega)
      have hp := dist_par ρ hT hb
      have hpar : par T ρ b = a := hinj _ _ (by omega)
      have hadj := adj_par ρ hT hb
      rw [hpar] at hadj
      exact hadj.symm
    · have ha : a ≠ ρ := ne_root_of_dist_pos (T := T) ρ (by omega)
      have hp := dist_par ρ hT ha
      have hpar : par T ρ a = b := hinj _ _ (by omega)
      have hadj := adj_par ρ hT ha
      rw [hpar] at hadj
      exact hadj
  · intro hab
    rcases hT.dist_eq_dist_add_one_of_adj ρ hab with h1 | h1 <;> omega

/-- A tree of order at least two is the path `P_n` if and only if all its degrees are at most
two. -/
theorem isPathGraph_iff [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) : IsPathGraph T ↔ ∀ v, T.degree v ≤ 2 := by
  constructor
  · rintro ⟨φ⟩ v
    classical
    rw [← φ.degree_eq v]
    exact degree_pathGraph_le _
  · exact nonempty_iso_pathGraph hT hn

end Papers.arxiv_2612_31391
