/-
Copyright 2026 Duo-Lei Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Duo-Lei Wang, Anti-Ramsey Numbers of Linear Forests with Even-Order Paths,
arXiv:2612.35802v1, https://arxiv.org/abs/2612.35802v1
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
Graph-level interface to the author's companion Lean formalization in the Formal Papers package.
https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2612_35802.Positions
public import Papers.arxiv_2612_35802.Packing

/-!
# A disjoint union of Mathlib paths

Every occurrence in the list of orders contributes a separate summand, even if two
orders agree. Reading a vertex map along these paths produces precisely the disjoint
lists used in the combinatorial proof when the map is injective.
-/

@[expose] public section

namespace Papers.arxiv_2612_35802

/-- A separate copy of `Fin k` for each path of order `k`, in list order. -/
def PathVertex : List ℕ → Type
  | [] => Empty
  | k :: F => Fin k ⊕ PathVertex F

/-- The path on each summand has edges between consecutive indices only. -/
def pathUnion : (F : List ℕ) → SimpleGraph (PathVertex F)
  | [] => ⊥
  | k :: F => (SimpleGraph.pathGraph k).sum (pathUnion F)

/-- Enumerate all pattern vertices by the sum of the component orders. -/
def pathVertexEquiv : (F : List ℕ) → PathVertex F ≃ Fin F.sum
  | [] => Equiv.equivOfIsEmpty Empty (Fin 0)
  | k :: F => (Equiv.sumCongr (Equiv.refl (Fin k)) (pathVertexEquiv F)).trans finSumFinEquiv

variable {n : ℕ}

/-- Read each path from its first to its last vertex under a given vertex map. -/
def rows : (F : List ℕ) → (PathVertex F → Fin n) → List (List (Fin n))
  | [], _ => []
  | k :: F, f => List.ofFn (fun i : Fin k => f (.inl i)) :: rows F (fun j => f (.inr j))

theorem rows_lengths (F : List ℕ) (f : PathVertex F → Fin n) :
    (rows F f).map List.length = F := by
  induction F with
  | nil => rfl
  | cons k F ih => rw [rows, List.map_cons, List.length_ofFn, ih]

theorem mem_rows (F : List ℕ) (f : PathVertex F → Fin n) (x : Fin n) :
    x ∈ (rows F f).flatten ↔ ∃ i, f i = x := by
  induction F with
  | nil =>
    change x ∈ ([] : List (Fin n)) ↔ ∃ i : Empty, f i = x
    simp
  | cons k F ih =>
    rw [rows, List.flatten_cons, List.mem_append, List.mem_ofFn, ih]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨.inl i, hi⟩
      · exact ⟨.inr j, hj⟩
    · rintro ⟨i, hi⟩
      change Fin k ⊕ PathVertex F at i
      cases i with
      | inl i => exact .inl ⟨i, hi⟩
      | inr j => exact .inr ⟨j, hi⟩

theorem rows_nodup (F : List ℕ) (f : PathVertex F → Fin n) :
    (rows F f).flatten.Nodup ↔ Function.Injective f := by
  induction F with
  | nil =>
    change ([] : List (Fin n)).Nodup ↔ Function.Injective (f : Empty → Fin n)
    exact ⟨fun _ => Function.injective_of_subsingleton (α := Empty) f, fun _ => .nil⟩
  | cons k F ih =>
    rw [rows, List.flatten_cons, List.nodup_append, List.nodup_ofFn, ih]
    constructor
    · rintro ⟨ha, hb, hd⟩ i j he
      change Fin k ⊕ PathVertex F at i j
      rcases i with i | i <;> rcases j with j | j
      · exact congrArg Sum.inl (ha he)
      · exact (hd _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _
          ((mem_rows ..).mpr ⟨j, rfl⟩) he).elim
      · exact (hd _ (List.mem_ofFn.mpr ⟨j, rfl⟩) _
          ((mem_rows ..).mpr ⟨i, rfl⟩) he.symm).elim
      · exact congrArg Sum.inr (hb he)
    · intro hf
      refine ⟨fun _ _ e => Sum.inl.inj (hf e), fun _ _ e => Sum.inr.inj (hf e), ?_⟩
      intro a ha b hb he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨j, rfl⟩ := (mem_rows ..).mp hb
      exact Sum.inl_ne_inr (hf he)

theorem rows_of_orders {F : List ℕ} {ps : List (List (Fin n))}
    (h : ps.map List.length = F) : ∃ f : PathVertex F → Fin n, rows F f = ps := by
  subst F
  induction ps with
  | nil => exact ⟨Empty.elim, rfl⟩
  | cons p ps ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨Sum.elim p.get g, ?_⟩
    change List.ofFn p.get :: rows _ g = p :: ps
    rw [List.ofFn_get, hg]

/-- The complete simple graph on the labeled host vertices. -/
abbrev host (n : ℕ) : SimpleGraph (Fin n) := ⊤

/-- Regard an increasing pair as the corresponding actual edge of the complete graph. -/
def asEdge (e : Edge n) : (host n).edgeSet :=
  ⟨s(e.val.1, e.val.2), (SimpleGraph.top_adj _ _).mpr (Fin.ne_of_lt e.property)⟩

theorem asEdge_injective : Function.Injective (asEdge (n := n)) := by
  rintro ⟨⟨x, y⟩, h⟩ ⟨⟨u, v⟩, g⟩ e
  have eq : s(x, y) = s(u, v) := congrArg Subtype.val e
  change x.val < y.val at h
  change u.val < v.val at g
  rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · omega

theorem asEdge_surjective : Function.Surjective (asEdge (n := n)) := by
  rintro ⟨z, hz⟩
  induction z using Sym2.inductionOn with
  | mk x y =>
    have h : x ≠ y := (SimpleGraph.top_adj _ _).mp hz
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨⟨(x, y), h⟩, rfl⟩
    · exact ⟨⟨(y, x), h⟩, Subtype.ext Sym2.eq_swap⟩

/-- Equivalence between increasing pairs and the edge set in Mathlib. -/
noncomputable def edgeEquiv (n : ℕ) : Edge n ≃ (host n).edgeSet :=
  Equiv.ofBijective asEdge ⟨asEdge_injective, asEdge_surjective⟩

theorem between_iff {e : Edge n} {x y : Fin n} :
    e ∈ edgeBetween x y ↔ (asEdge e).val = s(x, y) := by
  constructor
  · exact fun h => Sym2.eq_iff.mpr (pairVertices h)
  · intro h
    obtain ⟨⟨u, v⟩, hu⟩ := e
    change u.val < v.val at hu
    change s(u, v) = s(x, y) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [edgeBetween, hu]
    · simp [edgeBetween, hu, Nat.not_lt.mpr (Nat.le_of_lt hu)]

theorem ofFn_edge_iff {k : ℕ} (g : Fin k → Fin n) (e : Edge n) :
    e ∈ pathEdges (List.ofFn g) ↔
      ∃ i j : Fin k, (SimpleGraph.pathGraph k).Adj i j ∧ (asEdge e).val = s(g i, g j) := by
  constructor
  · intro h
    obtain ⟨i, x, y, hx, hy, he⟩ := edgeIndex h
    rw [List.getElem?_ofFn] at hx hy
    split at hx
    · rename_i hi
      split at hy
      · rename_i hj
        obtain rfl := Option.some.inj hx
        obtain rfl := Option.some.inj hy
        exact ⟨⟨i, hi⟩, ⟨i + 1, hj⟩, SimpleGraph.pathGraph_adj.mpr (.inl rfl),
          between_iff.mp he⟩
      · cases hy
    · cases hx
  · have step (i j : Fin k) (h : i.val + 1 = j.val) (he : (asEdge e).val = s(g i, g j)) :
        e ∈ pathEdges (List.ofFn g) := by
      apply indexEdge (i := i.val) _ _ (between_iff.mpr he)
      · rw [List.getElem?_ofFn, dite_eq_left i.isLt]
      · rw [h, List.getElem?_ofFn, dite_eq_left j.isLt]
    rintro ⟨i, j, h, he⟩
    rcases SimpleGraph.pathGraph_adj.mp h with a | a
    · exact step i j a he
    · exact step j i a (he.trans Sym2.eq_swap)

/-- The union's edge image consists exactly of the consecutive edges in the rows. -/
theorem rows_edge_iff (F : List ℕ) (f : PathVertex F → Fin n) (e : Edge n) :
    e ∈ (rows F f).flatMap pathEdges ↔
      ∃ i j, (pathUnion F).Adj i j ∧ (asEdge e).val = s(f i, f j) := by
  induction F with
  | nil =>
    constructor
    · intro h
      exact (List.not_mem_nil h).elim
    · rintro ⟨i, _⟩
      change Empty at i
      cases i
  | cons k F ih =>
    rw [rows, List.flatMap_cons, List.mem_append, ofFn_edge_iff, ih]
    constructor
    · rintro (⟨i, j, hij, he⟩ | ⟨i, j, hij, he⟩)
      · exact ⟨.inl i, .inl j, SimpleGraph.sum_adj_inl.mpr hij, he⟩
      · exact ⟨.inr i, .inr j, SimpleGraph.sum_adj_inr.mpr hij, he⟩
    · rintro ⟨i, j, hij, he⟩
      change Fin k ⊕ PathVertex F at i j
      rw [pathUnion] at hij
      rcases i with i | i <;> rcases j with j | j
      · exact .inl ⟨i, j, SimpleGraph.sum_adj_inl.mp hij, he⟩
      · simp at hij
      · simp at hij
      · exact .inr ⟨i, j, SimpleGraph.sum_adj_inr.mp hij, he⟩

end Papers.arxiv_2612_35802
