/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Basic.Graph
public import Papers.arxiv_2608_30945.Statement.Relaxed
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Papers.arxiv_2608_30945.Relaxed.Hierarchy
import Papers.arxiv_2608_30945.Cuts.Basic

/-!
# All-edges-compact-critical example (Lemma A.16)

Constructs the explicit directed graph of Appendix A (Lemma A.16) with `|T| = 9` terminals,
`3 * C(9, 2) = 108` pre-terminals of out-degree `2`, and `216` forcing vertices of out-degree `9`
(one per pre-terminal-to-terminal edge), and proves:

* `IsAllEdgesCompactCritical`: bundles the four properties of Lemma A.16.
* `lemma_A_16`: the constructed instance satisfies `|T| = 9`, the compact connectivity condition,
  every pre-terminal has out-degree `2`, and deleting any edge destroys the compact connectivity
  condition.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

/-- The four properties of the all-edges-compact-critical example (Lemma A.16): `|T| = 9`, `G`
satisfies the compact connectivity condition with respect to `T` and `c`, every pre-terminal has
out-degree `2`, and deleting any edge destroys the compact connectivity condition. -/
structure IsAllEdgesCompactCritical {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c : V → ℕ) : Prop where
  /-- There are nine terminals. -/
  card_terminals : T.card = 9
  /-- `G` satisfies the compact connectivity condition with respect to `T` and `c`. -/
  compact_connected : SatisfiesCompactConnectivityCondition G T c
  /-- Every pre-terminal has out-degree exactly two. -/
  preTerminal_outDegree : ∀ p ∈ preTerminals G T T, outDegree G p = 2
  /-- Deleting any edge of `G` destroys the compact connectivity condition. -/
  all_edges_critical : ∀ u w, G.Adj u w →
    ¬ SatisfiesCompactConnectivityCondition (deleteEdge G u w) T c

/-! ### Explicit construction of the graph of Lemma A.16 -/

namespace CompactCritical

/-- An unordered pair of distinct terminal indices in `Fin 9`, canonically ordered `i < j`. -/
private abbrev TermPair := {p : Fin 9 × Fin 9 // p.fst < p.snd}

/-- An ordered pair of distinct terminal indices in `Fin 9`. -/
private abbrev OrderedPair := {p : Fin 9 × Fin 9 // p.fst ≠ p.snd}

/-- Canonical unordered pair `{x, y}` for distinct `x, y : Fin 9`. -/
private def mkPair (x y : Fin 9) (h : x ≠ y) : TermPair :=
  if hlt : x < y then ⟨(x, y), hlt⟩
  else ⟨(y, x), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

private theorem mkPair_mem_left {x y : Fin 9} (h : x ≠ y) :
    x = (mkPair x y h).val.fst ∨ x = (mkPair x y h).val.snd := by
  by_cases hlt : x < y
  · rw [mkPair, dite_eq_left_of_eq_true (eq_true hlt)]
    exact Or.inl rfl
  · rw [mkPair, dite_eq_right_of_eq_false (eq_false hlt)]
    exact Or.inr rfl

private theorem mkPair_mem_right {x y : Fin 9} (h : x ≠ y) :
    y = (mkPair x y h).val.fst ∨ y = (mkPair x y h).val.snd := by
  by_cases hlt : x < y
  · rw [mkPair, dite_eq_left_of_eq_true (eq_true hlt)]
    exact Or.inr rfl
  · rw [mkPair, dite_eq_right_of_eq_false (eq_false hlt)]
    exact Or.inl rfl

private theorem mkPair_eq_iff {x₁ y₁ x₂ y₂ : Fin 9} (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    mkPair x₁ y₁ h₁ = mkPair x₂ y₂ h₂ ↔ (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  constructor
  · intro heq
    by_cases hlt₁ : x₁ < y₁ <;> by_cases hlt₂ : x₂ < y₂
    · simp only [mkPair, dite_eq_left_of_eq_true (eq_true hlt₁),
        dite_eq_left_of_eq_true (eq_true hlt₂), Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact Or.inl heq
    · simp only [mkPair, dite_eq_left_of_eq_true (eq_true hlt₁),
        dite_eq_right_of_eq_false (eq_false hlt₂), Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact Or.inr heq
    · simp only [mkPair, dite_eq_right_of_eq_false (eq_false hlt₁),
        dite_eq_left_of_eq_true (eq_true hlt₂), Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact Or.inr ⟨heq.right, heq.left⟩
    · simp only [mkPair, dite_eq_right_of_eq_false (eq_false hlt₁),
        dite_eq_right_of_eq_false (eq_false hlt₂), Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact Or.inl ⟨heq.right, heq.left⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · by_cases hlt : x₁ < y₁
      · have hngt : ¬ y₁ < x₁ := not_lt_of_gt hlt
        simp only [mkPair, dite_eq_left_of_eq_true (eq_true hlt),
          dite_eq_right_of_eq_false (eq_false hngt)]
      · have hgt : y₁ < x₁ := lt_of_le_of_ne (le_of_not_gt hlt) h₁.symm
        simp only [mkPair, dite_eq_right_of_eq_false (eq_false hlt),
          dite_eq_left_of_eq_true (eq_true hgt)]

private theorem mkPair_of_termPair_left (p : TermPair) :
    mkPair p.val.fst p.val.snd (ne_of_lt p.property) = p := by
  simp only [mkPair, dite_eq_left_of_eq_true (eq_true p.property)]

private theorem mkPair_of_termPair_right (p : TermPair) :
    mkPair p.val.snd p.val.fst (ne_of_lt p.property).symm = p := by
  have hngt : ¬ p.val.snd < p.val.fst := not_lt_of_gt p.property
  simp only [mkPair, dite_eq_right_of_eq_false (eq_false hngt)]

/-- The seven indices in `Fin 9` different from `x` and `y`. -/
private def restIndices (x y : Fin 9) : List (Fin 9) :=
  (List.finRange 9).filter fun z => decide (z ≠ x ∧ z ≠ y)

private def idxA (x y : Fin 9) : Fin 9 := (restIndices x y).getD 0 0
private def idxB (x y : Fin 9) : Fin 9 := (restIndices x y).getD 1 0
private def idxC (x y : Fin 9) : Fin 9 := (restIndices x y).getD 2 0
private def idxD (x y : Fin 9) : Fin 9 := (restIndices x y).getD 3 0

/-- For every ordered pair of distinct indices `x ≠ y` in `Fin 9`, the six indices
`(a, b, c, d, x, y)` are pairwise distinct. -/
private theorem six_nodup :
    ∀ x y : Fin 9, x ≠ y →
      ([idxA x y, idxB x y, idxC x y, idxD x y, x, y] : List (Fin 9)).Nodup := by
  decide

/-- Bundled pairwise distinctness of `(a, b, c, d, x, y)`. -/
private structure SixNe (a b c d x y : Fin 9) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ax : a ≠ x
  ay : a ≠ y
  bc : b ≠ c
  bd : b ≠ d
  bx : b ≠ x
  by' : b ≠ y
  cd : c ≠ d
  cx : c ≠ x
  cy : c ≠ y
  dx : d ≠ x
  dy : d ≠ y
  xy : x ≠ y

private theorem sixNe_of_nodup {a b c d x y : Fin 9}
    (h : ([a, b, c, d, x, y] : List (Fin 9)).Nodup) : SixNe a b c d x y := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨hab, hac, had, hax, hay⟩, ⟨hbc, hbd, hbx, hby⟩, ⟨hcd, hcx, hcy⟩, ⟨hdx, hdy⟩,
    hxy, _⟩ := h
  exact ⟨hab, hac, had, hax, hay, hbc, hbd, hbx, hby, hcd, hcx, hcy, hdx, hdy, hxy⟩

private theorem sixNe_choose (e : OrderedPair) :
    SixNe (idxA e.val.fst e.val.snd) (idxB e.val.fst e.val.snd) (idxC e.val.fst e.val.snd)
      (idxD e.val.fst e.val.snd) e.val.fst e.val.snd :=
  sixNe_of_nodup (six_nodup e.val.fst e.val.snd e.property)

/-- Vertices of the Lemma A.16 counterexample: 9 terminals, 108 pre-terminals (`P_{i,j}` of size 3
for each unordered pair `{i, j}`), and 216 forcing vertices (`v_e` for each pre-terminal-to-terminal
edge `e = (p_{x,y}^r, t_y)`). -/
private inductive Vertex where
  | term : Fin 9 → Vertex
  | pre : TermPair → Fin 3 → Vertex
  | force : OrderedPair → Fin 3 → Vertex
  deriving DecidableEq

private def vertexEquiv : Vertex ≃ Fin 9 ⊕ (TermPair × Fin 3) ⊕ (OrderedPair × Fin 3) where
  toFun
    | .term i => Sum.inl i
    | .pre p r => Sum.inr (Sum.inl (p, r))
    | .force e r => Sum.inr (Sum.inr (e, r))
  invFun
    | Sum.inl i => .term i
    | Sum.inr (Sum.inl (p, r)) => .pre p r
    | Sum.inr (Sum.inr (e, r)) => .force e r
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with i | (⟨p, r⟩ | ⟨e, r⟩) <;> rfl

private instance : Fintype Vertex := Fintype.ofEquiv _ vertexEquiv.symm

/-- The terminal set `T = {t_0, ..., t_8}` of size 9. -/
private def terminals : Finset Vertex :=
  Finset.univ.image Vertex.term

private theorem card_terminals : terminals.card = 9 := by
  rw [terminals, Finset.card_image_of_injective _ (fun _ _ h => Vertex.term.inj h),
    Finset.card_univ, Fintype.card_fin]

private theorem mem_terminals_iff {v : Vertex} : v ∈ terminals ↔ ∃ i : Fin 9, v = .term i := by
  simp only [terminals, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

private theorem pre_not_mem_terminals (p : TermPair) (r : Fin 3) :
    Vertex.pre p r ∉ terminals := by
  rw [mem_terminals_iff]
  rintro ⟨_, h⟩
  cases h

private theorem force_not_mem_terminals (e : OrderedPair) (r : Fin 3) :
    Vertex.force e r ∉ terminals := by
  rw [mem_terminals_iff]
  rintro ⟨_, h⟩
  cases h

/-- The 9 out-neighbors `N^+(v_e) = P_{a,b} ∪ P_{a,c} ∪ {p_{d,x}^0, p_{d,x}^1, p_{x,y}^r}` of the
forcing vertex `v_e = Vertex.force e r`. -/
private def forceNbr (e : OrderedPair) (r : Fin 3) (i : Fin 9) : Vertex :=
  let h := sixNe_choose e
  match i with
  | ⟨0, _⟩ => .pre (mkPair (idxA e.val.fst e.val.snd) (idxB e.val.fst e.val.snd) h.ab) 0
  | ⟨1, _⟩ => .pre (mkPair (idxA e.val.fst e.val.snd) (idxB e.val.fst e.val.snd) h.ab) 1
  | ⟨2, _⟩ => .pre (mkPair (idxA e.val.fst e.val.snd) (idxB e.val.fst e.val.snd) h.ab) 2
  | ⟨3, _⟩ => .pre (mkPair (idxA e.val.fst e.val.snd) (idxC e.val.fst e.val.snd) h.ac) 0
  | ⟨4, _⟩ => .pre (mkPair (idxA e.val.fst e.val.snd) (idxC e.val.fst e.val.snd) h.ac) 1
  | ⟨5, _⟩ => .pre (mkPair (idxA e.val.fst e.val.snd) (idxC e.val.fst e.val.snd) h.ac) 2
  | ⟨6, _⟩ => .pre (mkPair (idxD e.val.fst e.val.snd) e.val.fst h.dx) 0
  | ⟨7, _⟩ => .pre (mkPair (idxD e.val.fst e.val.snd) e.val.fst h.dx) 1
  | ⟨8, _⟩ => .pre (mkPair e.val.fst e.val.snd h.xy) r

/-- Pairwise distinctness of the four unordered terminal pairs `{a,b}`, `{a,c}`, `{d,x}`, `{x,y}`
used in `forceNbr`. -/
private structure ForceNbrPairsNe (e : OrderedPair) : Prop where
  ab_ac : mkPair (idxA e.val.fst e.val.snd) (idxB e.val.fst e.val.snd) (sixNe_choose e).ab ≠
    mkPair (idxA e.val.fst e.val.snd) (idxC e.val.fst e.val.snd) (sixNe_choose e).ac
  ab_dx : mkPair (idxA e.val.fst e.val.snd) (idxB e.val.fst e.val.snd) (sixNe_choose e).ab ≠
    mkPair (idxD e.val.fst e.val.snd) e.val.fst (sixNe_choose e).dx
  ab_xy : mkPair (idxA e.val.fst e.val.snd) (idxB e.val.fst e.val.snd) (sixNe_choose e).ab ≠
    mkPair e.val.fst e.val.snd (sixNe_choose e).xy
  ac_dx : mkPair (idxA e.val.fst e.val.snd) (idxC e.val.fst e.val.snd) (sixNe_choose e).ac ≠
    mkPair (idxD e.val.fst e.val.snd) e.val.fst (sixNe_choose e).dx
  ac_xy : mkPair (idxA e.val.fst e.val.snd) (idxC e.val.fst e.val.snd) (sixNe_choose e).ac ≠
    mkPair e.val.fst e.val.snd (sixNe_choose e).xy
  dx_xy : mkPair (idxD e.val.fst e.val.snd) e.val.fst (sixNe_choose e).dx ≠
    mkPair e.val.fst e.val.snd (sixNe_choose e).xy

/-- The four unordered terminal pairs occurring in `forceNbr e r` are pairwise distinct. -/
private theorem forceNbr_pairs_ne (e : OrderedPair) : ForceNbrPairsNe e := by
  have h := sixNe_choose e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro heq <;> rw [mkPair_eq_iff] at heq <;> rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h.bc h2
  · exact h.ac h1
  · exact h.ad h1
  · exact h.ax h1
  · exact h.ax h1
  · exact h.ay h1
  · exact h.ad h1
  · exact h.ax h1
  · exact h.ax h1
  · exact h.ay h1
  · exact h.dx h1
  · exact h.dy h1

/-- The 9 out-neighbors of every forcing vertex are pairwise distinct. -/
private theorem forceNbr_injective (e : OrderedPair) (r : Fin 3) :
    Function.Injective (forceNbr e r) := by
  have hp := forceNbr_pairs_ne e
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [forceNbr, Vertex.pre.injEq] at hij <;>
    first
    | rfl
    | exact absurd hij.left hp.ab_ac
    | exact absurd hij.left hp.ab_ac.symm
    | exact absurd hij.left hp.ab_dx
    | exact absurd hij.left hp.ab_dx.symm
    | exact absurd hij.left hp.ab_xy
    | exact absurd hij.left hp.ab_xy.symm
    | exact absurd hij.left hp.ac_dx
    | exact absurd hij.left hp.ac_dx.symm
    | exact absurd hij.left hp.ac_xy
    | exact absurd hij.left hp.ac_xy.symm
    | exact absurd hij.left hp.dx_xy
    | exact absurd hij.left hp.dx_xy.symm
    | exact absurd hij.right (by decide)

private theorem forceNbr_not_mem_terminals (e : OrderedPair) (r : Fin 3) (i : Fin 9) :
    forceNbr e r i ∉ terminals := by
  fin_cases i <;> exact pre_not_mem_terminals _ _

private theorem forceNbr_ne_force (e : OrderedPair) (r : Fin 3) (i : Fin 9)
    (e' : OrderedPair) (r' : Fin 3) :
    forceNbr e r i ≠ Vertex.force e' r' := by
  fin_cases i <;> intro h <;> cases h

/-- The directed graph `G` of Lemma A.16. -/
private def graph : Digraph Vertex where
  Adj u w :=
    match u with
    | .term _ => False
    | .pre p _ => w = .term p.val.fst ∨ w = .term p.val.snd
    | .force e r => ∃ i : Fin 9, w = forceNbr e r i

/-- Every pre-terminal in `G` is a `.pre` vertex and has out-degree exactly `2`. -/
private theorem preTerminal_outDegree (u : Vertex)
    (hu : u ∈ preTerminals graph terminals terminals) :
    outDegree graph u = 2 := by
  obtain ⟨huT, t, htT, hadj⟩ := hu
  cases u with
  | term i => exact absurd (mem_terminals_iff.mpr ⟨i, rfl⟩) huT
  | force e r =>
    obtain ⟨i, rfl⟩ := hadj
    exact absurd htT (forceNbr_not_mem_terminals e r i)
  | pre p r =>
    have hset : {w | graph.Adj (.pre p r) w} = {Vertex.term p.val.fst, Vertex.term p.val.snd} := by
      ext w
      simp only [Set.mem_ofPred_eq, graph, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hne : Vertex.term p.val.fst ≠ Vertex.term p.val.snd := fun h =>
      ne_of_lt p.property (Vertex.term.inj h)
    rw [outDegree, hset, Set.ncard_pair hne]

/-! ### Witness path family: every forcing vertex `v_e` is compact-connected to `t_a` -/

/-- Terminal endpoint indices of the 9 paths witnessing that `v_e` is compact-connected to `t_a`. -/
private def forceEnd (e : OrderedPair) (i : Fin 9) : Fin 9 :=
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => idxA e.val.fst e.val.snd
  | ⟨6, _⟩ => idxD e.val.fst e.val.snd
  | ⟨7, _⟩ => e.val.fst
  | ⟨8, _⟩ => e.val.snd

private theorem adj_forceNbr_forceEnd (e : OrderedPair) (r : Fin 3) (i : Fin 9) :
    graph.Adj (forceNbr e r i) (.term (forceEnd e i)) := by
  have h := sixNe_choose e
  fin_cases i <;> simp only [forceNbr, forceEnd, graph]
  · rcases mkPair_mem_left h.ab with h1 | h2
    · exact Or.inl (congrArg Vertex.term h1)
    · exact Or.inr (congrArg Vertex.term h2)
  · rcases mkPair_mem_left h.ab with h1 | h2
    · exact Or.inl (congrArg Vertex.term h1)
    · exact Or.inr (congrArg Vertex.term h2)
  · rcases mkPair_mem_left h.ab with h1 | h2
    · exact Or.inl (congrArg Vertex.term h1)
    · exact Or.inr (congrArg Vertex.term h2)
  · rcases mkPair_mem_left h.ac with h1 | h2
    · exact Or.inl (congrArg Vertex.term h1)
    · exact Or.inr (congrArg Vertex.term h2)
  · rcases mkPair_mem_left h.ac with h1 | h2
    · exact Or.inl (congrArg Vertex.term h1)
    · exact Or.inr (congrArg Vertex.term h2)
  · rcases mkPair_mem_left h.ac with h1 | h2
    · exact Or.inl (congrArg Vertex.term h1)
    · exact Or.inr (congrArg Vertex.term h2)
  · rcases mkPair_mem_left h.dx with h1 | h2
    · exact Or.inl (congrArg Vertex.term h1)
    · exact Or.inr (congrArg Vertex.term h2)
  · rcases mkPair_mem_right h.dx with h1 | h2
    · exact Or.inl (congrArg Vertex.term h1)
    · exact Or.inr (congrArg Vertex.term h2)
  · rcases mkPair_mem_right h.xy with h1 | h2
    · exact Or.inl (congrArg Vertex.term h1)
    · exact Or.inr (congrArg Vertex.term h2)

/-- A 3-vertex path `[v, p, t]` is a terminal path when `v, p ∉ T`, `t ∈ T`, and `(v, p), (p, t)`
are edges. -/
private theorem isTerminalPath_triple {G : Digraph Vertex} {v p t : Vertex}
    (hv : v ∉ terminals) (hp : p ∉ terminals) (ht : t ∈ terminals) (hvp : v ≠ p)
    (h1 : G.Adj v p) (h2 : G.Adj p t) :
    IsTerminalPath G terminals v t [v, p, t] := by
  refine ⟨ht, ⟨?_, rfl, rfl, ?_⟩, ?_⟩
  · rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_singleton t⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hvp, fun h => hv (h ▸ ht)⟩
    · simp only [List.mem_singleton]
      exact fun h => hp (h ▸ ht)
  · rw [List.isChain_cons_cons, List.isChain_pair]
    exact ⟨h1, h2⟩
  · intro x hx
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hv
    · exact hp

/-- Among the 9 witness endpoints `forceEnd e i`, every terminal index different from `idxA` is hit
at most once. -/
private theorem forceEnd_eq_imp_eq {e : OrderedPair} {z i₁ i₂ : Fin 9}
    (hza : z ≠ idxA e.val.fst e.val.snd) (h1 : forceEnd e i₁ = z) (h2 : forceEnd e i₂ = z) :
    i₁ = i₂ := by
  have h := sixNe_choose e
  fin_cases i₁ <;> fin_cases i₂ <;> simp only [forceEnd] at h1 h2
  all_goals
    first
    | rfl
    | exact absurd h1.symm hza
    | exact absurd h2.symm hza
    | exact absurd (h1.trans h2.symm) h.dx
    | exact absurd (h2.trans h1.symm) h.dx
    | exact absurd (h1.trans h2.symm) h.dy
    | exact absurd (h2.trans h1.symm) h.dy
    | exact absurd (h1.trans h2.symm) h.xy
    | exact absurd (h2.trans h1.symm) h.xy

/-- Every forcing vertex `v_e` is compact-connected to `t_a`. -/
private theorem force_isCompactConnected (e : OrderedPair) (r : Fin 3) :
    IsCompactConnected graph terminals (.term (idxA e.val.fst e.val.snd)) (.force e r) := by
  let P : Fin terminals.card → List Vertex := fun j =>
    let i := Fin.cast card_terminals j
    [.force e r, forceNbr e r i, .term (forceEnd e i)]
  refine ⟨force_not_mem_terminals e r, Or.inr ⟨P, ⟨?_, ?_⟩, ?_⟩⟩
  · intro j
    let i := Fin.cast card_terminals j
    refine ⟨.term (forceEnd e i), mem_terminals_iff.mpr ⟨_, rfl⟩, ?_⟩
    exact isTerminalPath_triple (force_not_mem_terminals e r)
      (forceNbr_not_mem_terminals e r i) (mem_terminals_iff.mpr ⟨_, rfl⟩)
      (forceNbr_ne_force e r i e r).symm ⟨i, rfl⟩ (adj_forceNbr_forceEnd e r i)
  · intro j₁ j₂ hne x hx₁ hx₂
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hx₂ with h1 | h2 | h3
      · exact absurd h1 (forceNbr_ne_force e r _ e r)
      · exact absurd (Fin.cast_injective card_terminals (forceNbr_injective e r h2)) hne
      · exact absurd (h3 ▸ mem_terminals_iff.mpr ⟨_, rfl⟩) (forceNbr_not_mem_terminals e r _)
    · exact Or.inr (mem_terminals_iff.mpr ⟨_, rfl⟩)
  · intro t' ht' hne_t
    obtain ⟨z, rfl⟩ := mem_terminals_iff.mp ht'
    have hza : z ≠ idxA e.val.fst e.val.snd := fun hEq => hne_t (congrArg Vertex.term hEq)
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    have h1 : forceEnd e (Fin.cast card_terminals j₁) = z := by
      have hm := (Finset.mem_filter.mp hj₁).right
      simp only [P, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq,
        Vertex.term.injEq] at hm
      exact hm
    have h2 : forceEnd e (Fin.cast card_terminals j₂) = z := by
      have hm := (Finset.mem_filter.mp hj₂).right
      simp only [P, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq,
        Vertex.term.injEq] at hm
      exact hm
    exact Fin.cast_injective card_terminals (forceEnd_eq_imp_eq hza h1 h2)

/-! ### Witness assignment and compact connectivity condition for `G` -/

/-- Witness assignment `σ` for `G` (Lemma A.16): assigns `p_{i,j}^0, p_{i,j}^2` to `t_i`,
`p_{i,j}^1` to `t_j`, and each forcing vertex `v_e` to `t_a`. -/
private def witnessMap : Vertex → Vertex
  | .term i => .term i
  | .pre p ⟨1, _⟩ => .term p.val.snd
  | .pre p _ => .term p.val.fst
  | .force e _ => .term (idxA e.val.fst e.val.snd)

/-- Capacities `c_t = |σ⁻¹(t)|` defined from the witness assignment. -/
private def cap (t : Vertex) : ℕ :=
  (assignedTo terminals witnessMap t).card

private theorem witnessMap_mem_terminals (v : Vertex) (hv : v ∉ terminals) :
    witnessMap v ∈ terminals := by
  cases v with
  | term i => exact absurd (mem_terminals_iff.mpr ⟨i, rfl⟩) hv
  | pre p r =>
    fin_cases r <;> exact mem_terminals_iff.mpr ⟨_, rfl⟩
  | force e r => exact mem_terminals_iff.mpr ⟨_, rfl⟩

private theorem witnessMap_isCompactConnected (v : Vertex) (hv : v ∉ terminals) :
    IsCompactConnected graph terminals (witnessMap v) v := by
  cases v with
  | term i => exact absurd (mem_terminals_iff.mpr ⟨i, rfl⟩) hv
  | pre p r =>
    refine ⟨hv, Or.inl ?_⟩
    fin_cases r
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  | force e r => exact force_isCompactConnected e r

private theorem sum_card_assignedTo_eq {W : Type*} [Fintype W] [DecidableEq W]
    (T : Finset W) (σ : W → W) (hσ : ∀ v, v ∉ T → σ v ∈ T) :
    ∑ t ∈ T, (assignedTo T σ t).card = Fintype.card W - T.card := by
  have hdisj : Set.PairwiseDisjoint (T : Set W) (assignedTo T σ) := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    rw [assignedTo, Finset.mem_filter] at hv₁ hv₂
    exact hne (hv₁.right.right.symm.trans hv₂.right.right)
  have hunion : T.biUnion (assignedTo T σ) = Finset.univ \ T := by
    ext v
    simp only [Finset.mem_biUnion, assignedTo, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨_, _, hv, _⟩
      exact hv
    · intro hv
      exact ⟨σ v, hσ v hv, hv, rfl⟩
  rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ T)]
  simpa only [Finset.card_biUnion hdisj] using congrArg Finset.card hunion

private theorem sum_cap_eq : ∑ t ∈ terminals, cap t = Fintype.card Vertex - terminals.card :=
  sum_card_assignedTo_eq terminals witnessMap witnessMap_mem_terminals

private theorem compact_connected : SatisfiesCompactConnectivityCondition graph terminals cap :=
  (lemma_A_8 graph terminals cap sum_cap_eq).mpr
    ⟨witnessMap, witnessMap_mem_terminals, witnessMap_isCompactConnected, fun _ _ => rfl⟩

/-! ### Key forcing property and criticality of every edge -/

/-- Every terminal path from `v = .force e r` in any subgraph `G'` of `G` has length 3:
`[v, forceNbr e r i, .term z]` with both edges present in `G'`. -/
private theorem force_terminalPath_shape {G' : Digraph Vertex}
    (hsub : ∀ u w, G'.Adj u w → graph.Adj u w) {e : OrderedPair} {r : Fin 3}
    {t : Vertex} {q : List Vertex} (hq : IsTerminalPath G' terminals (.force e r) t q) :
    ∃ (i : Fin 9) (z : Fin 9), q = [.force e r, forceNbr e r i, .term z] ∧
      t = .term z ∧ G'.Adj (.force e r) (forceNbr e r i) ∧ G'.Adj (forceNbr e r i) (.term z) := by
  obtain ⟨z, rfl⟩ := mem_terminals_iff.mp hq.mem_terminals
  rcases hq_eq : q with _ | ⟨a, rest₁⟩
  · have hh := hq.head?_eq; rw [hq_eq] at hh; cases hh
  · have ha : a = .force e r := by
      have hh := hq.head?_eq; rw [hq_eq, List.head?_cons, Option.some.injEq] at hh; exact hh
    subst ha
    rcases rest₁ with _ | ⟨b, rest₂⟩
    · have hl := hq.getLast?_eq
      rw [hq_eq, List.getLast?_singleton, Option.some.injEq] at hl
      cases hl
    · have hchain := hq.isChain
      rw [hq_eq, List.isChain_cons_cons] at hchain
      obtain ⟨i, rfl⟩ := hsub _ _ hchain.left
      rcases rest₂ with _ | ⟨c, rest₃⟩
      · have hl := hq.getLast?_eq
        rw [hq_eq, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
        exact absurd (hl ▸ mem_terminals_iff.mpr ⟨z, rfl⟩) (forceNbr_not_mem_terminals e r i)
      · rw [List.isChain_cons_cons] at hchain
        have hcT : c ∈ terminals := by
          have hadj := hsub _ _ hchain.right.left
          fin_cases i <;> simp only [forceNbr, graph] at hadj <;>
            rcases hadj with rfl | rfl <;> exact mem_terminals_iff.mpr ⟨_, rfl⟩
        rcases rest₃ with _ | ⟨d, rest₄⟩
        · have hl := hq.getLast?_eq
          rw [hq_eq, List.getLast?_cons_cons, List.getLast?_cons_cons, List.getLast?_singleton,
            Option.some.injEq] at hl
          subst hl
          exact ⟨i, z, rfl, rfl, hchain.left, hchain.right.left⟩
        · have hc_dl : c ∈ q.dropLast := by
            rw [hq_eq, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
              List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
              List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          exact absurd hcT (hq.not_mem_terminals_dropLast c hc_dl)

/-- If two distinct paths in a compact-connection family for `v = .force e r` to `.term z₀` share
their terminal endpoint, that endpoint must be `z₀`. -/
private theorem force_dest_uniq {e : OrderedPair} {r : Fin 3} {z₀ : Fin 9}
    {P : Fin terminals.card → List Vertex} {mid endz : Fin terminals.card → Fin 9}
    (em : Fin terminals.card ≃ Fin 9)
    (hPeq : ∀ j, P j = [.force e r, forceNbr e r (mid j), .term (endz j)])
    (huniq : ∀ t' ∈ terminals, t' ≠ .term z₀ →
      (Finset.univ.filter fun j => (P j).getLast? = some t').card ≤ 1)
    {i₁ i₂ : Fin 9} (hne : i₁ ≠ i₂) (hdest : endz (em.symm i₁) = endz (em.symm i₂)) :
    endz (em.symm i₁) = z₀ := by
  by_contra hnez
  have hpair : ({em.symm i₁, em.symm i₂} : Finset (Fin terminals.card)) ⊆
      Finset.univ.filter fun j => (P j).getLast? = some (.term (endz (em.symm i₁))) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    rcases hj with rfl | rfl
    · rw [hPeq (em.symm i₁)]; rfl
    · rw [hPeq (em.symm i₂), ← hdest]; rfl
  have h2 : 2 ≤ (Finset.univ.filter fun j =>
      (P j).getLast? = some (.term (endz (em.symm i₁)))).card := by
    rw [← Finset.card_pair (em.symm.injective.ne hne)]
    exact Finset.card_le_card hpair
  have hle1 := huniq (.term (endz (em.symm i₁))) (mem_terminals_iff.mpr ⟨_, rfl⟩)
    (fun h => hnez (Vertex.term.inj h))
  omega

/-- Extracts from any compact connection of `v = .force e r` to `t₀ = .term z₀` in a subgraph `G'`
of `G`: every out-edge `(v, forceNbr e r i)` is present in `G'`, and there is a destination map
`dest : Fin 9 → Fin 9` such that each `(forceNbr e r i, .term (dest i))` is in `G'` and any two
distinct indices mapping to the same destination must map to `z₀`. -/
private theorem extract_force_dest {G' : Digraph Vertex}
    (hsub : ∀ u w, G'.Adj u w → graph.Adj u w) {e : OrderedPair} {r : Fin 3} {z₀ : Fin 9}
    (hcomp : IsCompactConnected G' terminals (.term z₀) (.force e r)) :
    (∀ i : Fin 9, G'.Adj (.force e r) (forceNbr e r i)) ∧
      ∃ dest : Fin 9 → Fin 9,
        (∀ i : Fin 9, G'.Adj (forceNbr e r i) (.term (dest i))) ∧
        ∀ i₁ i₂ : Fin 9, i₁ ≠ i₂ → dest i₁ = dest i₂ → dest i₁ = z₀ := by
  obtain ⟨_, hcase⟩ := hcomp
  rcases hcase with hadj | ⟨P, hP, huniq⟩
  · obtain ⟨i, hi⟩ := hsub _ _ hadj
    exact absurd (hi ▸ mem_terminals_iff.mpr ⟨z₀, rfl⟩) (forceNbr_not_mem_terminals e r i)
  · have hshape : ∀ j : Fin terminals.card, ∃ (i z : Fin 9),
        P j = [.force e r, forceNbr e r i, .term z] ∧
        G'.Adj (.force e r) (forceNbr e r i) ∧ G'.Adj (forceNbr e r i) (.term z) := fun j => by
      obtain ⟨t, _, hq⟩ := hP.left j
      obtain ⟨i, z, hqeq, _, h1, h2⟩ := force_terminalPath_shape hsub hq
      exact ⟨i, z, hqeq, h1, h2⟩
    choose mid endz hPeq hadj1 hadj2 using hshape
    have hmid_inj : Function.Injective mid := by
      intro j₁ j₂ hij
      by_contra hne
      have hmem₁ : forceNbr e r (mid j₁) ∈ P j₁ := by
        rw [hPeq j₁]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hmem₂ : forceNbr e r (mid j₁) ∈ P j₂ := by
        rw [hPeq j₂, hij]; exact List.mem_cons_of_mem _ List.mem_cons_self
      rcases hP.right hne _ hmem₁ hmem₂ with hEq | hT
      · exact forceNbr_ne_force e r (mid j₁) e r hEq
      · exact forceNbr_not_mem_terminals e r (mid j₁) hT
    have hcard_eq : Fintype.card (Fin terminals.card) = Fintype.card (Fin 9) := by
      rw [Fintype.card_fin, Fintype.card_fin, card_terminals]
    let em : Fin terminals.card ≃ Fin 9 :=
      Equiv.ofBijective mid
        ((Fintype.bijective_iff_injective_and_card mid).mpr ⟨hmid_inj, hcard_eq⟩)
    have hem_inv : ∀ i : Fin 9, mid (em.symm i) = i := fun i => em.apply_symm_apply i
    refine ⟨fun i => hem_inv i ▸ hadj1 (em.symm i), fun i => endz (em.symm i), fun i => ?_,
      fun _ _ hne hdest => force_dest_uniq em hPeq huniq hne hdest⟩
    have h2 := hadj2 (em.symm i)
    rw [hem_inv i] at h2
    exact h2

/-- Pigeonhole on 3 items taking values in `{u, v}`: if collisions force the value to equal `z₀`,
then `z₀ = u ∨ z₀ = v`. -/
private theorem triple_forces_target {z₀ u v : Fin 9} {d₀ d₁ d₂ : Fin 9}
    (h₀ : d₀ = u ∨ d₀ = v) (h₁ : d₁ = u ∨ d₁ = v) (h₂ : d₂ = u ∨ d₂ = v)
    (h01 : d₀ = d₁ → d₀ = z₀) (h02 : d₀ = d₂ → d₀ = z₀) (h12 : d₁ = d₂ → d₁ = z₀) :
    z₀ = u ∨ z₀ = v := by
  rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact Or.inl (h01 rfl).symm
  · exact Or.inl (h01 rfl).symm
  · exact Or.inl (h02 rfl).symm
  · exact Or.inr (h12 rfl).symm
  · exact Or.inl (h12 rfl).symm
  · exact Or.inr (h02 rfl).symm
  · exact Or.inr (h01 rfl).symm
  · exact Or.inr (h01 rfl).symm

/-- Adjacency of `forceNbr e r i` in `graph` constrains its terminal neighbor to the two terminals
of its unordered pair. -/
private theorem adj_pre_mkPair {x y z : Fin 9} {hxy : x ≠ y} {r : Fin 3}
    (hadj : graph.Adj (.pre (mkPair x y hxy) r) (.term z)) :
    z = x ∨ z = y := by
  by_cases hlt : x < y
  · simp only [graph, mkPair, dite_eq_left_of_eq_true (eq_true hlt), Vertex.term.injEq] at hadj
    exact hadj
  · simp only [graph, mkPair, dite_eq_right_of_eq_false (eq_false hlt), Vertex.term.injEq] at hadj
    exact hadj.symm

/-- The six out-neighbors `forceNbr e r 0 .. 5` (lying in `P_{a,b} ∪ P_{a,c}`) force the compact
connection target `z₀` of `.force e r` to equal `idxA e.val.fst e.val.snd`. -/
private theorem force_dest_target_eq_idxA {G' : Digraph Vertex}
    (hsub : ∀ u w, G'.Adj u w → graph.Adj u w) {e : OrderedPair} {r : Fin 3} {z₀ : Fin 9}
    {dest : Fin 9 → Fin 9}
    (hdest_adj : ∀ i : Fin 9, G'.Adj (forceNbr e r i) (.term (dest i)))
    (hdest_uniq : ∀ i₁ i₂ : Fin 9, i₁ ≠ i₂ → dest i₁ = dest i₂ → dest i₁ = z₀) :
    z₀ = idxA e.val.fst e.val.snd := by
  have h := sixNe_choose e
  have hz_ab : z₀ = idxA e.val.fst e.val.snd ∨ z₀ = idxB e.val.fst e.val.snd :=
    triple_forces_target
      (adj_pre_mkPair (hsub _ _ (hdest_adj 0)))
      (adj_pre_mkPair (hsub _ _ (hdest_adj 1)))
      (adj_pre_mkPair (hsub _ _ (hdest_adj 2)))
      (hdest_uniq 0 1 (by decide)) (hdest_uniq 0 2 (by decide)) (hdest_uniq 1 2 (by decide))
  have hz_ac : z₀ = idxA e.val.fst e.val.snd ∨ z₀ = idxC e.val.fst e.val.snd :=
    triple_forces_target
      (adj_pre_mkPair (hsub _ _ (hdest_adj 3)))
      (adj_pre_mkPair (hsub _ _ (hdest_adj 4)))
      (adj_pre_mkPair (hsub _ _ (hdest_adj 5)))
      (hdest_uniq 3 4 (by decide)) (hdest_uniq 3 5 (by decide)) (hdest_uniq 4 5 (by decide))
  rcases hz_ab with h1 | h1
  · exact h1
  · rcases hz_ac with h2 | h2
    · exact h2
    · exact absurd (h1.symm.trans h2) h.bc

/-- Key forcing property: if `v = .force e r` is compact-connected to `t₀ ∈ T` in a subgraph `G'`
of `G`, then `t₀ = .term a` and `G'` must contain the targeted edge `(p_{x,y}^r, t_y)`. -/
private theorem force_requires_target_edge {G' : Digraph Vertex}
    (hsub : ∀ u w, G'.Adj u w → graph.Adj u w) {e : OrderedPair} {r : Fin 3} {z₀ : Fin 9}
    (hcomp : IsCompactConnected G' terminals (.term z₀) (.force e r)) :
    G'.Adj (.pre (mkPair e.val.fst e.val.snd e.property) r) (.term e.val.snd) := by
  have h := sixNe_choose e
  obtain ⟨_, dest, hdest_adj, hdest_uniq⟩ := extract_force_dest hsub hcomp
  have hz₀ : z₀ = idxA e.val.fst e.val.snd := force_dest_target_eq_idxA hsub hdest_adj hdest_uniq
  have h6 : dest 6 = idxD e.val.fst e.val.snd ∨ dest 6 = e.val.fst :=
    adj_pre_mkPair (hsub _ _ (hdest_adj 6))
  have h7 : dest 7 = idxD e.val.fst e.val.snd ∨ dest 7 = e.val.fst :=
    adj_pre_mkPair (hsub _ _ (hdest_adj 7))
  have h67_ne : dest 6 ≠ dest 7 := by
    intro heq
    have hEqA : dest 6 = idxA e.val.fst e.val.snd := (hdest_uniq 6 7 (by decide) heq).trans hz₀
    rcases h6 with h6' | h6'
    · exact h.ad (hEqA.symm.trans h6')
    · exact h.ax (hEqA.symm.trans h6')
  have h8 : dest 8 = e.val.fst ∨ dest 8 = e.val.snd := adj_pre_mkPair (hsub _ _ (hdest_adj 8))
  have h8_eq : dest 8 = e.val.snd := by
    rcases h8 with h8x | h8y
    · rcases h6 with h6d | h6x
      · rcases h7 with h7d | h7x
        · exact absurd (h6d.trans h7d.symm) h67_ne
        · have hxA : dest 8 = idxA e.val.fst e.val.snd :=
            (hdest_uniq 8 7 (by decide) (h8x.trans h7x.symm)).trans hz₀
          exact absurd (h8x.symm.trans hxA).symm h.ax
      · have hxA : dest 8 = idxA e.val.fst e.val.snd :=
          (hdest_uniq 8 6 (by decide) (h8x.trans h6x.symm)).trans hz₀
        exact absurd (h8x.symm.trans hxA).symm h.ax
    · exact h8y
  have hadj8 := hdest_adj 8
  simp only [forceNbr, h8_eq] at hadj8
  exact hadj8

/-- Deleting any edge of `G` leaves some non-terminal compact-connected to no terminal, and hence
destroys the compact connectivity condition. -/
private theorem all_edges_critical (u w : Vertex) (huw : graph.Adj u w) :
    ¬ SatisfiesCompactConnectivityCondition (deleteEdge graph u w) terminals cap := by
  intro hcomp
  obtain ⟨σ, hσ⟩ := (lemma_A_8 (deleteEdge graph u w) terminals cap sum_cap_eq).mp hcomp
  have hsub : ∀ a b, (deleteEdge graph u w).Adj a b → graph.Adj a b := fun _ _ h => h.left
  cases u with
  | term _ => exact huw
  | force e r =>
    obtain ⟨i, rfl⟩ := huw
    obtain ⟨z₀, hz₀⟩ := mem_terminals_iff.mp (hσ.mem_terminals (.force e r)
      (force_not_mem_terminals e r))
    have hcc := hz₀ ▸ hσ.isCompactConnected (.force e r) (force_not_mem_terminals e r)
    have hadj := (extract_force_dest hsub hcc).left i
    exact hadj.right ⟨rfl, rfl⟩
  | pre p r =>
    rcases huw with rfl | rfl
    · let e : OrderedPair := ⟨(p.val.snd, p.val.fst), (ne_of_lt p.property).symm⟩
      obtain ⟨z₀, hz₀⟩ := mem_terminals_iff.mp (hσ.mem_terminals (.force e r)
        (force_not_mem_terminals e r))
      have hcc := hz₀ ▸ hσ.isCompactConnected (.force e r) (force_not_mem_terminals e r)
      have hadj := force_requires_target_edge hsub hcc
      rw [mkPair_of_termPair_right p] at hadj
      exact hadj.right ⟨rfl, rfl⟩
    · let e : OrderedPair := ⟨(p.val.fst, p.val.snd), ne_of_lt p.property⟩
      obtain ⟨z₀, hz₀⟩ := mem_terminals_iff.mp (hσ.mem_terminals (.force e r)
        (force_not_mem_terminals e r))
      have hcc := hz₀ ▸ hσ.isCompactConnected (.force e r) (force_not_mem_terminals e r)
      have hadj := force_requires_target_edge hsub hcc
      rw [mkPair_of_termPair_left p] at hadj
      exact hadj.right ⟨rfl, rfl⟩

end CompactCritical

/-- **Lemma A.16** (Appendix A): there exist a finite directed graph `G`, a terminal set `T` of
size `9`, and capacities `c` such that `G` satisfies the compact connectivity condition with
respect to `T` and `c`, every pre-terminal has out-degree `2`, and deleting any edge destroys the
compact connectivity condition. -/
theorem lemma_A_16 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (T : Finset V) (c : V → ℕ),
      IsAllEdgesCompactCritical G T c :=
  ⟨CompactCritical.Vertex, inferInstance, inferInstance, CompactCritical.graph,
    CompactCritical.terminals, CompactCritical.cap,
    ⟨CompactCritical.card_terminals, CompactCritical.compact_connected,
      CompactCritical.preTerminal_outDegree, CompactCritical.all_edges_critical⟩⟩

end Papers.arxiv_2608_30945

end
