module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Ilic, "A sharp lower bound for
   line graphs and counterexamples to two claw-free Randic conjectures", arXiv:2612.04870 (v1),
   https://arxiv.org/abs/2612.04870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_04870.Indices
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# The line graph inequality (Section 2)

For a finite simple graph `G` of order `n` with `δ(G) ≥ 2` we prove Theorem 1.4:
`R(L(G)) ≥ H(L(G)) ≥ R'(L(G)) ≥ n/2 ≥ R(G)`, with `H(L(G)) = n/2` (equivalently
`R(L(G)) = R(G)`) if and only if every component of `G` is a cycle.

The proof is the double count of the paper over the cliques `E_v` of `L(G)` formed by the
edges at a vertex `v`.

## Main declarations

- `scalar_inequality`: Lemma 2.1.
- `lineGraph_degree_eq`: the degree of `e = uv` in `L(G)` is `d(u) + d(v) - 2`.
- `line_graph_chain`: the chain (2) of Theorem 1.4.
- `harmonic_lineGraph_eq_half_card_iff`, `randic_lineGraph_eq_randic_iff`: the equality cases
  of Theorem 1.4 (`G.IsCycles`: every component of `G` is a cycle).

Remark 2.2 (`R(L(K_{1,3})) < R(K_{1,3})`) is formalized in `CycleConjecture.lean` as
`randic_lineGraph_star`.

## Source correspondence

Section 2 of `arXiv:2612.04870v1`: Lemma 2.1, Theorem 1.4 with the chain (2), and the
double count (3) used in its proof.
-/

public section

namespace Papers.arxiv_2612_04870

open Finset SimpleGraph

/-! ### Lemma 2.1 -/

/-- **Lemma 2.1.** For real `x, y ≥ μ > 0`,
`2/(x+y) ≥ 1/max{x,y} ≥ 1/x + 1/y - 1/μ`; the first inequality is an equality iff `x = y`, and
the second iff `min{x,y} = μ`. -/
theorem scalar_inequality {x y μ : ℝ} (hμ : 0 < μ) (hx : μ ≤ x) (hy : μ ≤ y) :
    1 / max x y ≤ 2 / (x + y) ∧ 1 / x + 1 / y - 1 / μ ≤ 1 / max x y ∧
      (2 / (x + y) = 1 / max x y ↔ x = y) ∧
      (1 / max x y = 1 / x + 1 / y - 1 / μ ↔ min x y = μ) := by
  have hx0 : 0 < x := hμ.trans_le hx
  have hy0 : 0 < y := hμ.trans_le hy
  wlog hxy : y ≤ x generalizing x y
  · have h := this hy hx hy0 hx0 (le_of_not_ge hxy)
    rw [max_comm, add_comm, min_comm, eq_comm (a := y)] at h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    refine ⟨h₁, by linarith, h₃, ?_⟩
    rw [← h₄]; constructor <;> intro h' <;> linarith
  rw [max_eq_left hxy, min_eq_right hxy]
  have h1 : 2 / (x + y) - 1 / x = (x - y) / (x * (x + y)) := by field_simp; ring
  have h2 : 1 / x - (1 / x + 1 / y - 1 / μ) = 1 / μ - 1 / y := by ring
  have hxy' : 0 ≤ (x - y) / (x * (x + y)) := div_nonneg (by linarith) (by positivity)
  have hμy : 1 / y ≤ 1 / μ := one_div_le_one_div_of_le hμ hy
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · constructor
    · intro h
      have : (x - y) / (x * (x + y)) = 0 := by linarith
      rcases div_eq_zero_iff.mp this with h | h
      · linarith
      · exfalso; have : 0 < x * (x + y) := by positivity
        linarith
    · intro h; subst h; field_simp; ring
  · constructor
    · intro h
      have : 1 / μ = 1 / y := by linarith
      rw [one_div, one_div, inv_inj] at this
      exact this.symm
    · intro h; subst h; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adjacency in the line graph is decidable: `e ∼ f` iff `e ≠ f` and they share an end. -/
scoped instance lineGraphDecidableAdj (G : SimpleGraph V) : DecidableRel G.lineGraph.Adj :=
  fun _ _ => decidable_of_iff _ lineGraph_adj_iff_exists.symm

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The clique `E_v` of `L(G)`: the edges of `G` incident with `v`. -/
@[expose] def edgesAt (v : V) : Finset G.edgeSet :=
  univ.filter fun e => v ∈ (e : Sym2 V)

/-- The ends of an edge, as a finset. -/
@[expose] def ends (e : G.edgeSet) : Finset V :=
  univ.filter fun x => x ∈ (e : Sym2 V)

theorem mem_edgesAt {v : V} {e : G.edgeSet} : e ∈ edgesAt G v ↔ v ∈ (e : Sym2 V) := by
  simp [edgesAt]

omit [DecidableRel G.Adj] in
theorem mem_ends {v : V} {e : G.edgeSet} : v ∈ ends G e ↔ v ∈ (e : Sym2 V) := by
  simp [ends]

/-- `|E_v| = d(v)`. -/
theorem card_edgesAt (v : V) : (edgesAt G v).card = G.degree v := by
  rw [← card_incidenceFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp only [edgesAt, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
    mem_incidenceFinset, incidenceSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e.prop, he⟩
  · rintro ⟨hx, hv⟩
    exact ⟨⟨x, hx⟩, hv, rfl⟩

omit [DecidableRel G.Adj] in
/-- The ends of the edge `s(u, v)` are `{u, v}`. -/
theorem ends_eq {u v : V} (e : G.edgeSet) (he : (e : Sym2 V) = s(u, v)) :
    ends G e = {u, v} := by
  ext x
  simp [ends, he]

/-- Swapping a sum over incident (vertex, edge) pairs. -/
theorem sum_edges_sum_ends (F : V → G.edgeSet → ℝ) :
    ∑ e : G.edgeSet, ∑ x ∈ ends G e, F x e = ∑ x, ∑ e ∈ edgesAt G x, F x e := by
  refine Finset.sum_comm' fun e x => ?_
  simp [ends, edgesAt]

/-- The neighbourhood of `e` in `L(G)` splits over the ends of `e`. -/
theorem sum_lineGraph_neighborFinset (e : G.edgeSet) (g : G.edgeSet → ℝ) :
    ∑ f ∈ G.lineGraph.neighborFinset e, g f =
      ∑ x ∈ ends G e, ∑ f ∈ (edgesAt G x).erase e, g f := by
  obtain ⟨e', he'⟩ := e
  induction e' using Sym2.ind with
  | h u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he'
    have huv : u ≠ v := G.ne_of_adj hadj
    rw [ends_eq G _ rfl, Finset.sum_pair huv, ← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext f
      simp only [mem_neighborFinset, lineGraph_adj_iff_exists, mem_union, mem_erase,
        mem_edgesAt, Sym2.mem_iff]
      constructor
      · rintro ⟨hne, x, hx, hxf⟩
        rcases hx with rfl | rfl
        · exact Or.inl ⟨Ne.symm hne, hxf⟩
        · exact Or.inr ⟨Ne.symm hne, hxf⟩
      · rintro (⟨hne, hf⟩ | ⟨hne, hf⟩)
        · exact ⟨Ne.symm hne, u, Or.inl rfl, hf⟩
        · exact ⟨Ne.symm hne, v, Or.inr rfl, hf⟩
    · rw [Finset.disjoint_left]
      intro f hfu hfv
      simp only [mem_erase, mem_edgesAt] at hfu hfv
      obtain ⟨hfu₁, hfu₂⟩ := hfu
      obtain ⟨-, hfv₂⟩ := hfv
      exact hfu₁ (Subtype.ext ((Sym2.mem_and_mem_iff huv).mp ⟨hfu₂, hfv₂⟩))

/-- The degree of `e` in `L(G)` is `∑_{x ∈ e} (d(x) - 1)`, i.e. `q(uv) = d(u) + d(v) - 2`. -/
theorem lineGraph_degree_eq_sum (e : G.edgeSet) :
    (G.lineGraph.degree e : ℝ) = ∑ x ∈ ends G e, ((G.degree x : ℝ) - 1) := by
  have h := sum_lineGraph_neighborFinset G e fun _ => (1 : ℝ)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree] at h
  rw [h]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxe : e ∈ edgesAt G x := (mem_edgesAt G).mpr ((mem_ends G).mp hx)
  rw [Finset.card_erase_of_mem hxe, card_edgesAt,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by
      rw [← card_edgesAt]; exact (Finset.card_pos.mpr ⟨e, hxe⟩).ne')), Nat.cast_one]

/-- The degree of `e = uv` in `L(G)` is `q(e) = d(u) + d(v) - 2`. -/
theorem lineGraph_degree_eq {u v : V} (e : G.edgeSet) (he : (e : Sym2 V) = s(u, v)) :
    (G.lineGraph.degree e : ℝ) = G.degree u + G.degree v - 2 := by
  have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp (he ▸ e.prop))
  rw [lineGraph_degree_eq_sum, ends_eq G e he, Finset.sum_pair huv]
  ring

/-- If `x` is an end of `e` and `δ(G) ≥ 2`, then `q(e) ≥ d(x)`. -/
theorem degree_le_lineGraph_degree (hδ : ∀ v, 2 ≤ G.degree v) {x : V} {e : G.edgeSet}
    (hx : x ∈ (e : Sym2 V)) : (G.degree x : ℝ) ≤ G.lineGraph.degree e := by
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
  rw [lineGraph_degree_eq G e hy]
  have : (2 : ℝ) ≤ G.degree y := by exact_mod_cast hδ y
  linarith

/-- The double count (3): for a symmetric weight `w`,
`2 ∑_{ef ∈ E(L(G))} w(q(e), q(f)) = ∑_v ∑_{e ∈ E_v} ∑_{f ∈ E_v ∖ {e}} w(q(e), q(f))`. -/
theorem two_mul_degreeEdgeSum_lineGraph (w : ℕ → ℕ → ℝ) (hw : ∀ a b, w a b = w b a) :
    2 * degreeEdgeSum G.lineGraph w hw =
      ∑ x, ∑ e ∈ edgesAt G x, ∑ f ∈ (edgesAt G x).erase e,
        w (G.lineGraph.degree e) (G.lineGraph.degree f) := by
  rw [two_mul_degreeEdgeSum, ← sum_edges_sum_ends]
  exact Finset.sum_congr rfl fun e _ => sum_lineGraph_neighborFinset G e _

/-- `∑_v (d(v) - 1) ∑_{e ∈ E_v} 1/q(e) = m` (the first double sum in the proof). -/
theorem sum_degree_sub_one_mul_sum_inv (hδ : ∀ v, 2 ≤ G.degree v) :
    ∑ x, ∑ e ∈ edgesAt G x, ((G.degree x : ℝ) - 1) / G.lineGraph.degree e =
      Fintype.card G.edgeSet := by
  rw [← sum_edges_sum_ends]
  have hcard : (Fintype.card G.edgeSet : ℝ) = ∑ _e : G.edgeSet, (1 : ℝ) := by simp
  rw [hcard]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_div, ← lineGraph_degree_eq_sum]
  obtain ⟨x, hx⟩ : ∃ x, x ∈ (e : Sym2 V) := ⟨_, Sym2.out_fst_mem _⟩
  have hpos : (0 : ℝ) < G.lineGraph.degree e := by
    have := degree_le_lineGraph_degree G hδ hx
    have : (2 : ℝ) ≤ G.degree x := by exact_mod_cast hδ x
    linarith
  exact div_self hpos.ne'

omit [DecidableEq V] in
/-- `∑_v (d(v) - 1) = 2m - n`. -/
theorem sum_degree_sub_one :
    ∑ x, ((G.degree x : ℝ) - 1) = 2 * Fintype.card G.edgeSet - Fintype.card V := by
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_degrees_eq_twice_card_edges,
    edgeFinset_card]
  simp

/-- The right-hand side of (3) sums to `n`:
`∑_v ∑_{e ∈ E_v} ∑_{f ∈ E_v ∖ {e}} (1/q(e) + 1/q(f) - 1/d(v)) = n`. -/
theorem sum_count_rhs (hδ : ∀ v, 2 ≤ G.degree v) :
    ∑ x, ∑ e ∈ edgesAt G x, ∑ f ∈ (edgesAt G x).erase e,
        (1 / (G.lineGraph.degree e : ℝ) + 1 / (G.lineGraph.degree f : ℝ) -
          1 / (G.degree x : ℝ)) = Fintype.card V := by
  have hx : ∀ x, ∑ e ∈ edgesAt G x, ∑ f ∈ (edgesAt G x).erase e,
      (1 / (G.lineGraph.degree e : ℝ) + 1 / (G.lineGraph.degree f : ℝ) -
        1 / (G.degree x : ℝ)) =
      2 * ∑ e ∈ edgesAt G x, ((G.degree x : ℝ) - 1) / G.lineGraph.degree e -
        ((G.degree x : ℝ) - 1) := by
    intro x
    have hdx : (G.degree x : ℝ) ≠ 0 := by
      have := hδ x; positivity
    set S := ∑ f ∈ edgesAt G x, 1 / (G.lineGraph.degree f : ℝ) with hS
    have hinner : ∀ e ∈ edgesAt G x, ∑ f ∈ (edgesAt G x).erase e,
        (1 / (G.lineGraph.degree e : ℝ) + 1 / (G.lineGraph.degree f : ℝ) -
          1 / (G.degree x : ℝ)) =
        ((G.degree x : ℝ) - 1) * (1 / (G.lineGraph.degree e : ℝ) - 1 / (G.degree x : ℝ)) +
          (S - 1 / (G.lineGraph.degree e : ℝ)) := by
      intro e he
      have hsum : ∑ f ∈ (edgesAt G x).erase e, 1 / (G.lineGraph.degree f : ℝ) =
          S - 1 / (G.lineGraph.degree e : ℝ) := by
        rw [hS, Finset.sum_erase_eq_sub he]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum,
        Finset.sum_const, Finset.sum_const, Finset.card_erase_of_mem he, card_edgesAt,
        nsmul_eq_mul, nsmul_eq_mul,
        Nat.cast_sub (by have := hδ x; omega), Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      card_edgesAt, nsmul_eq_mul, nsmul_eq_mul, ← hS]
    simp only [div_eq_mul_one_div ((G.degree x : ℝ) - 1)]
    rw [← Finset.mul_sum, ← hS]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_degree_sub_one_mul_sum_inv G hδ, sum_degree_sub_one]
  ring

/-- `2 I(L(G)) - n` as a sum of the slacks of Lemma 2.1. -/
theorem two_mul_degreeEdgeSum_lineGraph_sub (hδ : ∀ v, 2 ≤ G.degree v)
    (w : ℕ → ℕ → ℝ) (hw : ∀ a b, w a b = w b a) :
    2 * degreeEdgeSum G.lineGraph w hw - Fintype.card V =
      ∑ x, ∑ e ∈ edgesAt G x, ∑ f ∈ (edgesAt G x).erase e,
        (w (G.lineGraph.degree e) (G.lineGraph.degree f) -
          (1 / (G.lineGraph.degree e : ℝ) + 1 / (G.lineGraph.degree f : ℝ) -
            1 / (G.degree x : ℝ))) := by
  rw [two_mul_degreeEdgeSum_lineGraph, ← sum_count_rhs G hδ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_sub_distrib]

/-- For `f, e ∈ E_x`, the degrees satisfy the hypotheses of Lemma 2.1 with `μ = d(x)`. -/
theorem scalar_hyps (hδ : ∀ v, 2 ≤ G.degree v) {x : V} {e f : G.edgeSet}
    (he : e ∈ edgesAt G x) (hf : f ∈ edgesAt G x) :
    (0 : ℝ) < G.degree x ∧ (G.degree x : ℝ) ≤ G.lineGraph.degree e ∧
      (G.degree x : ℝ) ≤ G.lineGraph.degree f := by
  refine ⟨?_, degree_le_lineGraph_degree G hδ ((mem_edgesAt G).mp he),
    degree_le_lineGraph_degree G hδ ((mem_edgesAt G).mp hf)⟩
  have := hδ x
  positivity

/-- `n/2 ≤ R'(L(G))` when `δ(G) ≥ 2`. -/
theorem half_card_le_modRandic_lineGraph (hδ : ∀ v, 2 ≤ G.degree v) :
    (Fintype.card V : ℝ) / 2 ≤ modRandic G.lineGraph := by
  have h := two_mul_degreeEdgeSum_lineGraph_sub G hδ (fun a b => 1 / max (a : ℝ) b)
    (fun a b => by rw [max_comm])
  have hnn : 0 ≤ ∑ x, ∑ e ∈ edgesAt G x, ∑ f ∈ (edgesAt G x).erase e,
      (1 / max (G.lineGraph.degree e : ℝ) (G.lineGraph.degree f) -
        (1 / (G.lineGraph.degree e : ℝ) + 1 / (G.lineGraph.degree f : ℝ) -
          1 / (G.degree x : ℝ))) := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun e he =>
      Finset.sum_nonneg fun f hf => ?_
    obtain ⟨h0, h1, h2⟩ := scalar_hyps G hδ he (Finset.mem_of_mem_erase hf)
    obtain ⟨-, hB, -, -⟩ := scalar_inequality h0 h1 h2
    linarith
  rw [modRandic]
  linarith

/-- **Theorem 1.4**, chain (2). For a finite graph `G` of order `n` with `δ(G) ≥ 2`,
`R(L(G)) ≥ H(L(G)) ≥ R'(L(G)) ≥ n/2 ≥ R(G)`. -/
theorem line_graph_chain (hδ : ∀ v, 2 ≤ G.degree v) :
    harmonic G.lineGraph ≤ randic G.lineGraph ∧
      modRandic G.lineGraph ≤ harmonic G.lineGraph ∧
      (Fintype.card V : ℝ) / 2 ≤ modRandic G.lineGraph ∧
      randic G ≤ (Fintype.card V : ℝ) / 2 :=
  ⟨harmonic_le_randic _, modRandic_le_harmonic _, half_card_le_modRandic_lineGraph G hδ,
    randic_le_half_card G fun v => lt_of_lt_of_le two_pos (hδ v)⟩

/-- For a `2`-regular graph every degree-based edge sum equals `n · w(2,2)/2`. -/
theorem two_mul_degreeEdgeSum_of_regular {W : Type*} [Fintype W]
    (X : SimpleGraph W) [DecidableRel X.Adj] (hX : ∀ v, X.degree v = 2)
    (w : ℕ → ℕ → ℝ) (hw : ∀ a b, w a b = w b a) :
    2 * degreeEdgeSum X w hw = Fintype.card W * (2 * w 2 2) := by
  rw [two_mul_degreeEdgeSum]
  simp only [hX, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, Nat.cast_ofNat,
    Finset.card_univ]

/-- If `G` is `2`-regular, so is `L(G)`. -/
theorem lineGraph_degree_of_regular (h2 : ∀ v, G.degree v = 2) (e : G.edgeSet) :
    G.lineGraph.degree e = 2 := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ (e : Sym2 V) := ⟨_, Sym2.out_fst_mem _⟩
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
  have := lineGraph_degree_eq G e hy
  rw [h2, h2] at this
  push_cast at this
  exact_mod_cast (by linarith : (G.lineGraph.degree e : ℝ) = 2)

omit [DecidableEq V] in
/-- For a `2`-regular graph, `|E(G)| = |V(G)|`. -/
theorem card_edgeSet_of_regular (h2 : ∀ v, G.degree v = 2) :
    Fintype.card G.edgeSet = Fintype.card V := by
  have h := sum_degrees_eq_twice_card_edges G
  simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [← edgeFinset_card]
  omega

omit [DecidableEq V] in
/-- Under `δ(G) ≥ 2`, being a disjoint union of cycles (`G.IsCycles`) means `2`-regularity. -/
theorem isCycles_iff_degree_eq_two (hδ : ∀ v, 2 ≤ G.degree v) :
    G.IsCycles ↔ ∀ v, G.degree v = 2 := by
  have hn : ∀ v, (G.neighborSet v).ncard = G.degree v := fun v => by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  have hne : ∀ v, (G.neighborSet v).Nonempty := fun v => by
    rw [← Set.ncard_pos (Set.toFinite _), hn]
    have := hδ v
    omega
  constructor
  · intro h v
    rw [← hn]
    exact h (hne v)
  · intro h v _
    rw [hn, h]

/-- For a `2`-regular graph, all of `R, H, R'` equal `n/2`, both for `G` and for `L(G)`. -/
theorem indices_of_regular (h2 : ∀ v, G.degree v = 2) :
    randic G.lineGraph = Fintype.card V / 2 ∧ harmonic G.lineGraph = Fintype.card V / 2 ∧
      modRandic G.lineGraph = Fintype.card V / 2 ∧ randic G = Fintype.card V / 2 := by
  have hL := lineGraph_degree_of_regular G h2
  have hc := card_edgeSet_of_regular G h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := two_mul_degreeEdgeSum_of_regular G.lineGraph hL
      (fun a b => 1 / Real.sqrt ((a : ℝ) * b)) (fun a b => by rw [mul_comm])
    rw [randic]
    rw [hc] at this
    have h4 : Real.sqrt ((2 : ℕ) * (2 : ℕ) : ℝ) = 2 := by
      rw [show ((2 : ℕ) * (2 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h4] at this
    linarith
  · have := two_mul_degreeEdgeSum_of_regular G.lineGraph hL
      (fun a b => 2 / ((a : ℝ) + b)) (fun a b => by rw [add_comm])
    rw [harmonic]
    rw [hc] at this
    norm_num at this
    linarith
  · have := two_mul_degreeEdgeSum_of_regular G.lineGraph hL
      (fun a b => 1 / max (a : ℝ) b) (fun a b => by rw [max_comm])
    rw [modRandic]
    rw [hc] at this
    simp only [max_self, Nat.cast_ofNat] at this
    linarith
  · have := two_mul_degreeEdgeSum_of_regular G h2
      (fun a b => 1 / Real.sqrt ((a : ℝ) * b)) (fun a b => by rw [mul_comm])
    rw [randic]
    have h4 : Real.sqrt ((2 : ℕ) * (2 : ℕ) : ℝ) = 2 := by
      rw [show ((2 : ℕ) * (2 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h4] at this
    linarith

/-- The slack of the harmonic weight against the right-hand side of (3) at `x ∈ e ∩ f`. -/
@[expose] noncomputable def harmonicSlack (x : V) (e f : G.edgeSet) : ℝ :=
  2 / ((G.lineGraph.degree e : ℝ) + G.lineGraph.degree f) -
    (1 / (G.lineGraph.degree e : ℝ) + 1 / (G.lineGraph.degree f : ℝ) - 1 / (G.degree x : ℝ))

/-- By Lemma 2.1, every slack `harmonicSlack G x e f` with `e, f ∈ E_x` is nonnegative. -/
theorem harmonicSlack_nonneg (hδ : ∀ v, 2 ≤ G.degree v) {x : V} {e f : G.edgeSet}
    (he : e ∈ edgesAt G x) (hf : f ∈ edgesAt G x) : 0 ≤ harmonicSlack G x e f := by
  obtain ⟨h0, h1, h2⟩ := scalar_hyps G hδ he hf
  obtain ⟨hA, hB, -, -⟩ := scalar_inequality h0 h1 h2
  rw [harmonicSlack]
  linarith

/-- If `H(L(G)) = n/2`, then every slack in the double count (3) vanishes. -/
theorem harmonicSlack_eq_zero (hδ : ∀ v, 2 ≤ G.degree v)
    (hH : harmonic G.lineGraph = Fintype.card V / 2) {x : V} {e f : G.edgeSet}
    (he : e ∈ edgesAt G x) (hf : f ∈ (edgesAt G x).erase e) : harmonicSlack G x e f = 0 := by
  have h := two_mul_degreeEdgeSum_lineGraph_sub G hδ (fun a b => 2 / ((a : ℝ) + b))
    (fun a b => by rw [add_comm])
  rw [← harmonic, hH] at h
  have hnn : ∀ x ∈ (univ : Finset V), ∀ e ∈ edgesAt G x, ∀ f ∈ (edgesAt G x).erase e,
      0 ≤ harmonicSlack G x e f := fun x _ e he f hf =>
    harmonicSlack_nonneg G hδ he (Finset.mem_of_mem_erase hf)
  have hsum : ∑ x, ∑ e ∈ edgesAt G x, ∑ f ∈ (edgesAt G x).erase e,
      harmonicSlack G x e f = 0 := by
    simp only [harmonicSlack]
    rw [← h]; ring
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => Finset.sum_nonneg fun e he =>
    Finset.sum_nonneg fun f hf => hnn x hx e he f hf).mp hsum x (mem_univ x)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun e he =>
    Finset.sum_nonneg fun f hf => hnn x (mem_univ x) e he f hf).mp h1 e he
  exact (Finset.sum_eq_zero_iff_of_nonneg fun f hf => hnn x (mem_univ x) e he f hf).mp h2 f hf

/-- If a slack at `x` vanishes for some `f ≠ e` in `E_x`, then `q(e) = d(x)` (both equality cases
of Lemma 2.1). -/
theorem lineGraph_degree_eq_of_harmonicSlack_eq_zero (hδ : ∀ v, 2 ≤ G.degree v) {x : V}
    {e f : G.edgeSet} (he : e ∈ edgesAt G x) (hf : f ∈ (edgesAt G x).erase e)
    (hz : harmonicSlack G x e f = 0) : (G.lineGraph.degree e : ℝ) = G.degree x := by
  obtain ⟨h0, h1, h2⟩ := scalar_hyps G hδ he (Finset.mem_of_mem_erase hf)
  obtain ⟨hA, hB, hAeq, hBeq⟩ := scalar_inequality h0 h1 h2
  rw [harmonicSlack] at hz
  have hxy := hAeq.mp (by linarith)
  have hmin := hBeq.mp (by linarith)
  rwa [← hxy, min_self] at hmin

/-- If `H(L(G)) = n/2` and `δ(G) ≥ 2`, then `q(e) = d(x)` for every `e ∈ E_x`. -/
theorem lineGraph_degree_eq_of_harmonic_eq (hδ : ∀ v, 2 ≤ G.degree v)
    (hH : harmonic G.lineGraph = Fintype.card V / 2) {x : V} {e : G.edgeSet}
    (he : e ∈ edgesAt G x) : (G.lineGraph.degree e : ℝ) = G.degree x := by
  have hcard : 1 < (edgesAt G x).card := by rw [card_edgesAt]; have := hδ x; omega
  obtain ⟨f, hf⟩ : ((edgesAt G x).erase e).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem he]; omega
  exact lineGraph_degree_eq_of_harmonicSlack_eq_zero G hδ he hf
    (harmonicSlack_eq_zero G hδ hH he hf)

/-- **Theorem 1.4**, equality case: if `δ(G) ≥ 2`, then `H(L(G)) = n/2` if and only if every
component of `G` is a cycle. -/
theorem harmonic_lineGraph_eq_half_card_iff (hδ : ∀ v, 2 ≤ G.degree v) :
    harmonic G.lineGraph = Fintype.card V / 2 ↔ G.IsCycles := by
  rw [isCycles_iff_degree_eq_two G hδ]
  refine ⟨fun hH u => ?_, fun h2 => ?_⟩
  · obtain ⟨x, hxu⟩ : ∃ x, G.Adj x u := by
      obtain ⟨x, hx⟩ := (G.degree_pos_iff_exists_adj u).mp (by have := hδ u; omega)
      exact ⟨x, hx.symm⟩
    have he : (⟨s(x, u), hxu⟩ : G.edgeSet) ∈ edgesAt G x := by simp [mem_edgesAt]
    have h1 := lineGraph_degree_eq_of_harmonic_eq G hδ hH he
    rw [lineGraph_degree_eq G _ rfl] at h1
    have : (G.degree u : ℝ) = 2 := by linarith
    exact_mod_cast this
  · obtain ⟨-, hH, -, -⟩ := indices_of_regular G h2
    exact hH

/-- **Theorem 1.4**, consequence: if `δ(G) ≥ 2`, then `R(L(G)) = R(G)` if and only if every
component of `G` is a cycle. -/
theorem randic_lineGraph_eq_randic_iff (hδ : ∀ v, 2 ≤ G.degree v) :
    randic G.lineGraph = randic G ↔ G.IsCycles := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := line_graph_chain G hδ
    exact (harmonic_lineGraph_eq_half_card_iff G hδ).mp (by linarith)
  · have h2 := (isCycles_iff_degree_eq_two G hδ).mp h
    obtain ⟨hR, -, -, hG⟩ := indices_of_regular G h2
    rw [hR, hG]

end Papers.arxiv_2612_04870
