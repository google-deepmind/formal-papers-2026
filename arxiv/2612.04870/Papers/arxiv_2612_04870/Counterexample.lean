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
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The claw-free counterexample (Section 3)

Construction 3.1 builds, for `s, k ≥ 1` and `t = sk`, a clique `C = C_1 ∪ ⋯ ∪ C_s` on `t`
vertices (`|C_i| = k`), cliques `B_i` on `3k` new vertices completely joined to `C_i`, and a
pendant vertex at every vertex of `B_1 ∪ ⋯ ∪ B_s`. We build the graph with cliques `B_i` of an
arbitrary size `m` (`gGraph s k m`), as needed for Remark 3.4(b), and specialise to `m = 3k`
(`counterexampleGraph s k`, the paper's `G_{s,k}`).

## Main declarations

- `IsClawFree`: no induced `K_{1,3}`.
- `counterexampleGraph`: the graph `G_{s,k}` of Construction 3.1.
- `structure_lemma`: Lemma 3.2.
- `randic_div_eq`: Proposition 3.3 (formula (4)).
- `randic_counterexample_lt`: Theorem 1.5.
- `conjecture_quarter_false`, `conjecture_f_false`: Conjectures 1.2 and 1.3 are false.
- `zwf`, `zwf_two`, `zwf_three`: the function `f` of Conjecture 1.3 and two sanity values.
- `f_gt_quarter`, `conjectureF_imp_quarter`: `f(n) > n/4` for `n ≥ 3`, so Conjecture 1.3
  implies Conjecture 1.2 for `n ≥ 3` (Section 1).
- `smallest_counterexample`: the AM–GM remark after Theorem 1.5.

## Source correspondence

`arXiv:2612.04870v1`: Conjectures 1.2 and 1.3, Theorem 1.5, Construction 3.1, Lemma 3.2,
Proposition 3.3 and formula (4).
-/

public section

namespace Papers.arxiv_2612_04870

open Finset SimpleGraph

/-! ### Claw-free graphs -/

/-- A graph is claw-free if it has no induced `K_{1,3}`: no vertex has three distinct pairwise
non-adjacent neighbours. -/
@[expose] def IsClawFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃x a b c : V⦄, G.Adj x a → G.Adj x b → G.Adj x c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- If the neighbourhood of every vertex is covered by two cliques, the graph is claw-free
(the pigeonhole argument in the proof of Lemma 3.2). -/
theorem isClawFree_of_two_cliques {V : Type*} (G : SimpleGraph V)
    (h : ∀ v, ∃ K₁ K₂ : Set V, G.IsClique K₁ ∧ G.IsClique K₂ ∧ G.neighborSet v ⊆ K₁ ∪ K₂) :
    IsClawFree G := by
  intro x a b c ha hb hc hab hac hbc
  obtain ⟨K₁, K₂, h₁, h₂, hN⟩ := h x
  rcases hN ha with ha' | ha' <;> rcases hN hb with hb' | hb' <;> rcases hN hc with hc' | hc'
  all_goals first
    | exact Or.inl (h₁ ha' hb' hab) | exact Or.inl (h₂ ha' hb' hab)
    | exact Or.inr (Or.inl (h₁ ha' hc' hac)) | exact Or.inr (Or.inl (h₂ ha' hc' hac))
    | exact Or.inr (Or.inr (h₁ hb' hc' hbc)) | exact Or.inr (Or.inr (h₂ hb' hc' hbc))

/-! ### The construction -/

/-- Vertices of `G_{s,k}` (with `|B_i| = m`): `C_i ∋ (i, j)`, `B_i ∋ (i, j)`, and the pendant
vertex `(i, j)` attached to the vertex `(i, j)` of `B_i`. -/
abbrev GVert (s k m : ℕ) : Type := (Fin s × Fin k) ⊕ (Fin s × Fin m) ⊕ (Fin s × Fin m)

/-- Adjacency of Construction 3.1 (with `|B_i| = m`). -/
@[expose] def gAdj {s k m : ℕ} : GVert s k m → GVert s k m → Prop
  | .inl x, .inl y => x ≠ y
  | .inl x, .inr (.inl y) => x.fst = y.fst
  | .inr (.inl x), .inl y => x.fst = y.fst
  | .inr (.inl x), .inr (.inl y) => x.fst = y.fst ∧ x.snd ≠ y.snd
  | .inr (.inl x), .inr (.inr y) => x = y
  | .inr (.inr x), .inr (.inl y) => x = y
  | _, _ => False

theorem gAdj_symm {s k m : ℕ} (u v : GVert s k m) (h : gAdj u v) : gAdj v u := by
  rcases u with x | x | x <;> rcases v with y | y | y <;> simp only [gAdj] at h ⊢
  all_goals first
    | exact Ne.symm h
    | exact h.symm
    | obtain ⟨h₁, h₂⟩ := h; exact ⟨h₁.symm, Ne.symm h₂⟩

theorem gAdj_irrefl {s k m : ℕ} (u : GVert s k m) : ¬ gAdj u u := by
  rcases u with x | x | x <;> simp [gAdj]

/-- The graph of Construction 3.1 with cliques `B_i` of size `m`. -/
@[expose] def gGraph (s k m : ℕ) : SimpleGraph (GVert s k m) where
  Adj := gAdj
  symm := ⟨gAdj_symm⟩
  loopless := ⟨gAdj_irrefl⟩

instance (s k m : ℕ) : DecidableRel (gGraph s k m).Adj := fun u v => by
  rcases u with x | x | x <;> rcases v with y | y | y <;>
    · simp only [gGraph, gAdj]; infer_instance

/-- The graph `G_{s,k}` of Construction 3.1. -/
abbrev counterexampleGraph (s k : ℕ) : SimpleGraph (GVert s k (3 * k)) :=
  gGraph s k (3 * k)

section Adj

variable {s k m : ℕ}

@[simp] theorem adj_cc {x y : Fin s × Fin k} :
    (gGraph s k m).Adj (.inl x) (.inl y) ↔ x ≠ y := Iff.rfl
@[simp] theorem adj_cb {x : Fin s × Fin k} {y : Fin s × Fin m} :
    (gGraph s k m).Adj (.inl x) (.inr (.inl y)) ↔ x.fst = y.fst := Iff.rfl
@[simp] theorem adj_cp {x : Fin s × Fin k} {y : Fin s × Fin m} :
    ¬ (gGraph s k m).Adj (.inl x) (.inr (.inr y)) := id
@[simp] theorem adj_bc {x : Fin s × Fin m} {y : Fin s × Fin k} :
    (gGraph s k m).Adj (.inr (.inl x)) (.inl y) ↔ x.fst = y.fst := Iff.rfl
@[simp] theorem adj_bb {x y : Fin s × Fin m} :
    (gGraph s k m).Adj (.inr (.inl x)) (.inr (.inl y)) ↔ x.fst = y.fst ∧ x.snd ≠ y.snd :=
      Iff.rfl
@[simp] theorem adj_bp {x y : Fin s × Fin m} :
    (gGraph s k m).Adj (.inr (.inl x)) (.inr (.inr y)) ↔ x = y := Iff.rfl
@[simp] theorem adj_pc {x : Fin s × Fin m} {y : Fin s × Fin k} :
    ¬ (gGraph s k m).Adj (.inr (.inr x)) (.inl y) := id
@[simp] theorem adj_pb {x y : Fin s × Fin m} :
    (gGraph s k m).Adj (.inr (.inr x)) (.inr (.inl y)) ↔ x = y := Iff.rfl
@[simp] theorem adj_pp {x y : Fin s × Fin m} :
    ¬ (gGraph s k m).Adj (.inr (.inr x)) (.inr (.inr y)) := id

end Adj

/-! ### Counting lemmas -/

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sum_ite_ne (x : α) (c : ℝ) :
    ∑ y, (if x ≠ y then c else 0) = ((Fintype.card α : ℝ) - 1) * c := by
  have h : ∑ y, (if x = y then c else 0) + ∑ y, (if x ≠ y then c else 0) =
      ∑ _y : α, c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y <;> simp [hxy]
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  linarith

theorem sum_ite_fst_eq {s n : ℕ} (i : Fin s) (c : ℝ) :
    ∑ y : Fin s × Fin n, (if i = y.fst then c else 0) = n * c := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero
    fun y _ => ite_eq_right fun h => hb h.symm) (fun h => absurd (mem_univ _) h)]
  simp

theorem sum_ite_fst_eq_snd_ne {s n : ℕ} (x : Fin s × Fin n) (c : ℝ) :
    ∑ y : Fin s × Fin n, (if x.fst = y.fst ∧ x.snd ≠ y.snd then c else 0) =
      ((n : ℝ) - 1) * c := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x.fst (fun b _ hb => Finset.sum_eq_zero
    fun y _ => ite_eq_right fun ⟨h₁, _⟩ => hb h₁.symm) (fun h => absurd (mem_univ _) h)]
  have h := sum_ite_ne x.snd c
  rw [Fintype.card_fin] at h
  rw [← h]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp_all

end Count

section Degrees

variable {s k m : ℕ}

theorem degree_cast_eq (v : GVert s k m) :
    ((gGraph s k m).degree v : ℝ) = ∑ w, if (gGraph s k m).Adj v w then (1 : ℝ) else 0 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    Nat.cast_sum]
  push_cast
  rfl

/-- Degree of a vertex of `C`: `t - 1 + m`. -/
theorem degree_c (x : Fin s × Fin k) :
    ((gGraph s k m).degree (.inl x) : ℝ) = (s * k : ℝ) - 1 + m := by
  rw [degree_cast_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [adj_cc, adj_cb, adj_cp, ite_false, Finset.sum_const_zero, add_zero]
  rw [sum_ite_ne, sum_ite_fst_eq]
  simp [Fintype.card_prod, Fintype.card_fin]

/-- Degree of a vertex of `B_i`: `m + k`. -/
theorem degree_b (x : Fin s × Fin m) :
    ((gGraph s k m).degree (.inr (.inl x)) : ℝ) = (m : ℝ) + k := by
  rw [degree_cast_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [adj_bc, adj_bb, adj_bp]
  rw [sum_ite_fst_eq, sum_ite_fst_eq_snd_ne, Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
  ring

/-- Degree of a pendant vertex: `1`. -/
theorem degree_p (x : Fin s × Fin m) :
    ((gGraph s k m).degree (.inr (.inr x)) : ℝ) = 1 := by
  rw [degree_cast_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [adj_pc, adj_pb, adj_pp, ite_false, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]

theorem card_gVert : Fintype.card (GVert s k m) = s * k + 2 * (s * m) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end Degrees

/-! ### Lemma 3.2 -/

section Structure

variable {s k m : ℕ}

theorem reachable_c (x y : Fin s × Fin k) : (gGraph s k m).Reachable (.inl x) (.inl y) := by
  by_cases h : x = y
  · rw [h]
  · exact (adj_cc.mpr h).reachable

theorem reachable_b (x : Fin s × Fin k) (y : Fin s × Fin m) (hk : 0 < k) :
    (gGraph s k m).Reachable (.inl x) (.inr (.inl y)) :=
  (reachable_c x (y.fst, ⟨0, hk⟩)).trans
    ((adj_cb (x := (y.fst, ⟨0, hk⟩)) (y := y)).mpr rfl).reachable

theorem reachable_p (x : Fin s × Fin k) (y : Fin s × Fin m) (hk : 0 < k) :
    (gGraph s k m).Reachable (.inl x) (.inr (.inr y)) :=
  (reachable_b x y hk).trans (adj_bp.mpr rfl).reachable

theorem gGraph_connected (hs : 0 < s) (hk : 0 < k) : (gGraph s k m).Connected := by
  have x₀ : Fin s × Fin k := (⟨0, hs⟩, ⟨0, hk⟩)
  have hr : ∀ v, (gGraph s k m).Reachable (.inl x₀) v := by
    rintro (y | y | y)
    · exact reachable_c x₀ y
    · exact reachable_b x₀ y hk
    · exact reachable_p x₀ y hk
  have : Nonempty (GVert s k m) := ⟨.inl x₀⟩
  exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

theorem gGraph_two_cliques (v : GVert s k m) :
    ∃ K₁ K₂ : Set (GVert s k m), (gGraph s k m).IsClique K₁ ∧ (gGraph s k m).IsClique K₂ ∧
      (gGraph s k m).neighborSet v ⊆ K₁ ∪ K₂ := by
  rcases v with x | x | x
  · refine ⟨Set.range Sum.inl, {w | ∃ y : Fin s × Fin m, y.fst = x.fst ∧ w = .inr (.inl y)},
      ?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ hyz
      exact adj_cc.mpr fun h => hyz (h ▸ rfl)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hyz
      exact adj_bb.mpr ⟨hy.trans hz.symm,
        fun h2 => hyz (by rw [Prod.ext (hy.trans hz.symm) h2])⟩
    · rintro (y | y | y) h <;> rw [mem_neighborSet] at h
      · exact Or.inl ⟨y, rfl⟩
      · exact Or.inr ⟨y, (adj_cb.mp h).symm, rfl⟩
      · exact absurd h adj_cp
  · refine ⟨{w | ∃ y : Fin s × Fin k, y.fst = x.fst ∧ w = .inl y} ∪
      {w | ∃ y : Fin s × Fin m, y.fst = x.fst ∧ w = .inr (.inl y)}, {.inr (.inr x)}, ?_,
      isClique_singleton _, ?_⟩
    · rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) hyz
      · exact adj_cc.mpr fun h => hyz (h ▸ rfl)
      · exact adj_cb.mpr (hy.trans hz.symm)
      · exact adj_bc.mpr (hy.trans hz.symm)
      · exact adj_bb.mpr ⟨hy.trans hz.symm,
          fun h2 => hyz (by rw [Prod.ext (hy.trans hz.symm) h2])⟩
    · rintro (y | y | y) h <;> rw [mem_neighborSet] at h
      · exact Or.inl (Or.inl ⟨y, (adj_bc.mp h).symm, rfl⟩)
      · obtain ⟨h₁, -⟩ := adj_bb.mp h
        exact Or.inl (Or.inr ⟨y, h₁.symm, rfl⟩)
      · exact Or.inr (by rw [adj_bp.mp h]; rfl)
  · refine ⟨{.inr (.inl x)}, ∅, isClique_singleton _, isClique_empty, ?_⟩
    rintro (y | y | y) h <;> rw [mem_neighborSet] at h
    · exact absurd h adj_pc
    · exact Or.inl (by rw [adj_pb.mp h]; rfl)
    · exact absurd h adj_pp

theorem gGraph_isClawFree : IsClawFree (gGraph s k m) :=
  isClawFree_of_two_cliques _ gGraph_two_cliques

/-- **Lemma 3.2.** `G_{s,k}` is a connected claw-free graph of order `7t`; its vertices in `C`
have degree `a = t - 1 + 3k`, its vertices in `B_1 ∪ ⋯ ∪ B_s` have degree `b = 4k`, the remaining
`3t` (pendant) vertices have degree `1`, and the neighbourhood of every vertex is covered by two
cliques. -/
theorem structure_lemma (hs : 0 < s) (hk : 0 < k) :
    (counterexampleGraph s k).Connected ∧ IsClawFree (counterexampleGraph s k) ∧
      Fintype.card (GVert s k (3 * k)) = 7 * (s * k) ∧
      (∀ x, (counterexampleGraph s k).degree (.inl x) = s * k - 1 + 3 * k) ∧
      (∀ x, (counterexampleGraph s k).degree (.inr (.inl x)) = 4 * k) ∧
      Fintype.card (Fin s × Fin (3 * k)) = 3 * (s * k) ∧
      (∀ x, (counterexampleGraph s k).degree (.inr (.inr x)) = 1) ∧
      ∀ v, ∃ K₁ K₂ : Set (GVert s k (3 * k)), (counterexampleGraph s k).IsClique K₁ ∧
        (counterexampleGraph s k).IsClique K₂ ∧
        (counterexampleGraph s k).neighborSet v ⊆ K₁ ∪ K₂ := by
  have h1 : 1 ≤ s * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hs.ne' hk.ne')
  refine ⟨gGraph_connected hs hk, gGraph_isClawFree, ?_, fun x => ?_, fun x => ?_, ?_,
    fun x => ?_, gGraph_two_cliques⟩
  · rw [card_gVert]; ring
  · rw [← Nat.cast_inj (R := ℝ), degree_c, Nat.cast_add, Nat.cast_sub h1]; push_cast; ring
  · rw [← Nat.cast_inj (R := ℝ), degree_b]; push_cast; ring
  · simp only [Fintype.card_prod, Fintype.card_fin]; ring
  · exact_mod_cast degree_p x

end Structure

/-! ### Proposition 3.3 -/

section Formula

variable {s k m : ℕ}

/-- The Randić index of the graph of Construction 3.1 with cliques `B_i` of size `m`: the edges
inside `C`, inside the `B_i`, between `C_i` and `B_i` and at the pendant vertices number
`t(t-1)/2`, `s m(m-1)/2`, `s k m` and `s m`, with weights `1/a`, `1/b`, `1/√(ab)`, `1/√b`, where
`a = t - 1 + m` and `b = m + k`. The hypothesis `0 < m` keeps every denominator positive
(`a ≥ m ≥ 1`, `b ≥ 2`). -/
theorem randic_gGraph (hs : 0 < s) (hk : 0 < k) (hm : 0 < m) :
    randic (gGraph s k m) =
      (s * k : ℝ) * (s * k - 1) / (2 * (s * k - 1 + m)) +
        (s * k : ℝ) * m / Real.sqrt ((s * k - 1 + m) * (m + k)) +
        (s : ℝ) * m * (m - 1) / (2 * (m + k)) + (s : ℝ) * m / Real.sqrt (m + k) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : (0 : ℝ) ≤ s * k - 1 + m := by nlinarith
  have h2 := two_mul_randic (gGraph s k m)
  simp only [neighborFinset_eq_filter, Finset.sum_filter, Fintype.sum_sum_type, adj_cc, adj_cb,
    adj_cp, adj_bc, adj_bb, adj_bp, adj_pc, adj_pb, adj_pp, ite_false, Finset.sum_const_zero,
    add_zero, zero_add, degree_c, degree_b, degree_p, sum_ite_ne, sum_ite_fst_eq,
    sum_ite_fst_eq_snd_ne, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h2
  have hmk : (0 : ℝ) ≤ m + k := by positivity
  rw [Real.sqrt_mul_self ha, Real.sqrt_mul_self hmk, mul_one, one_mul,
    show ((m : ℝ) + k) * (s * k - 1 + m) = (s * k - 1 + m) * (m + k) by ring] at h2
  simp only [div_mul_eq_div_div_swap]
  rw [show randic (gGraph s k m) = 2 * randic (gGraph s k m) / 2 by ring, h2]
  push_cast
  ring

/-- **Proposition 3.3**, formula (4). With `t = sk`, `a = t - 1 + 3k`, `b = 4k`,
`R(G_{s,k})/t = (t-1)/(2a) + 3(3k-1)/(8k) + 3k/√(ab) + 3/√b`. -/
theorem randic_div_eq (hs : 0 < s) (hk : 0 < k) :
    randic (counterexampleGraph s k) / (s * k : ℝ) =
      ((s * k : ℝ) - 1) / (2 * ((s * k : ℝ) - 1 + 3 * k)) + 3 * (3 * k - 1) / (8 * k) +
        3 * k / Real.sqrt (((s * k : ℝ) - 1 + 3 * k) * (4 * k)) +
        3 / Real.sqrt (4 * k) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [randic_gGraph hs hk (by omega)]
  push_cast
  rw [show (3 * k + k : ℝ) = 4 * k by ring]
  field_simp
  ring

end Formula

/-! ### Theorem 1.5 -/

/-- `√(4x) = 2√x`. -/
theorem sqrt_four_mul (x : ℝ) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- **Theorem 1.5.** For all positive integers `s, k` with `1/√s + 1/√k ≤ 1/12`, the connected
claw-free graph `G_{s,k}` of order `7sk` satisfies `R(G_{s,k}) < 7sk/4`. -/
theorem randic_counterexample_lt {s k : ℕ} (hs : 0 < s) (hk : 0 < k)
    (h : 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12) :
    randic (counterexampleGraph s k) < 7 * (s * k : ℝ) / 4 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : (0 : ℝ) < s * k := by positivity
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have hf := randic_div_eq hs hk
  set a : ℝ := (s * k : ℝ) - 1 + 3 * k with ha_def
  have ha : (s * k : ℝ) < a := by rw [ha_def]; linarith
  have h1 : ((s * k : ℝ) - 1) / (2 * a) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2 : 3 * (3 * (k : ℝ) - 1) / (8 * k) < 9 / 8 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h3 : 3 * (k : ℝ) / Real.sqrt (a * (4 * k)) < 3 / (2 * Real.sqrt s) := by
    have hlt : 2 * k * Real.sqrt s < Real.sqrt (a * (4 * k)) := by
      rw [Real.lt_sqrt (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    calc 3 * (k : ℝ) / Real.sqrt (a * (4 * k)) < 3 * k / (2 * k * Real.sqrt s) :=
          div_lt_div_of_pos_left (by linarith) (by positivity) hlt
      _ = 3 / (2 * Real.sqrt s) := by field_simp
  have h4 : 3 / Real.sqrt (4 * (k : ℝ)) = 3 / (2 * Real.sqrt k) := by rw [sqrt_four_mul]
  have hsum : randic (counterexampleGraph s k) / (s * k : ℝ) < 7 / 4 := by
    rw [hf, h4]
    have : 3 / (2 * Real.sqrt s) + 3 / (2 * Real.sqrt k) ≤ 1 / 8 := by
      have e : 3 / (2 * Real.sqrt s) + 3 / (2 * Real.sqrt k) =
          3 / 2 * (1 / Real.sqrt s + 1 / Real.sqrt k) := by field_simp
      rw [e]; linarith
    linarith
  rw [div_lt_iff₀ ht] at hsum
  linarith

/-- The order of `G_{s,k}` is `7sk`. -/
theorem card_counterexample (s k : ℕ) : Fintype.card (GVert s k (3 * k)) = 7 * (s * k) := by
  rw [card_gVert]; ring

/-- Remark 3.4(b), last sentence: since `R' ≤ H ≤ R`, the graphs of Theorem 1.5 also satisfy
`H(G) < |V(G)|/4` and `R'(G) < |V(G)|/4`. -/
theorem harmonic_modRandic_counterexample_lt {s k : ℕ} (hs : 0 < s) (hk : 0 < k)
    (h : 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12) :
    harmonic (counterexampleGraph s k) < Fintype.card (GVert s k (3 * k)) / 4 ∧
      modRandic (counterexampleGraph s k) < Fintype.card (GVert s k (3 * k)) / 4 := by
  have hR := randic_counterexample_lt hs hk h
  have h1 := harmonic_le_randic (counterexampleGraph s k)
  have h2 := modRandic_le_harmonic (counterexampleGraph s k)
  rw [card_counterexample]
  push_cast
  constructor <;> linarith

/-! ### The AM–GM remark after Theorem 1.5 -/

/-- `√576 = 24`. -/
theorem sqrt_576 : Real.sqrt (576 : ℝ) = 24 := by
  rw [show (576 : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The pair `s = k = 576` satisfies the hypothesis of Theorem 1.5 (non-vacuity). -/
theorem hyp_576 : 1 / Real.sqrt ((576 : ℕ) : ℝ) + 1 / Real.sqrt ((576 : ℕ) : ℝ) ≤ 1 / 12 := by
  rw [Nat.cast_ofNat, sqrt_576]; norm_num

/-- The remark after Theorem 1.5: by AM–GM, `1/12 ≥ 1/√s + 1/√k ≥ 2(sk)^{-1/4}`, so
`sk ≥ 24^4 = 576^2`, with equality only for `s = k = 576`; the smallest graph allowed by the
hypothesis is `G_{576,576}`, of order `2,322,432`. -/
theorem smallest_counterexample {s k : ℕ} (hs : 0 < s) (hk : 0 < k)
    (h : 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12) :
    576 ^ 2 ≤ s * k ∧ (s * k = 576 ^ 2 → s = 576 ∧ k = 576) ∧
      Fintype.card (GVert 576 576 (3 * 576)) = 2322432 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set a := Real.sqrt s with ha_def
  set b := Real.sqrt k with hb_def
  have ha : 0 < a := Real.sqrt_pos.mpr hs'
  have hb : 0 < b := Real.sqrt_pos.mpr hk'
  have ha2 : a ^ 2 = s := Real.sq_sqrt hs'.le
  have hb2 : b ^ 2 = k := Real.sq_sqrt hk'.le
  have hab : 12 * (a + b) ≤ a * b := by
    have e : 1 / a + 1 / b = (a + b) / (a * b) := by field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)] at h
    linarith
  have hab2 : 576 ≤ a * b := by nlinarith [sq_nonneg (a - b)]
  have hsk : (s * k : ℝ) = (a * b) ^ 2 := by rw [mul_pow, ha2, hb2]
  refine ⟨?_, fun heq => ?_, by rw [card_counterexample]⟩
  · have : ((576 ^ 2 : ℕ) : ℝ) ≤ (s * k : ℕ) := by
      push_cast; rw [hsk]; nlinarith
    exact_mod_cast this
  · have heq' : (a * b) ^ 2 = 576 ^ 2 := by rw [← hsk]; exact_mod_cast heq
    have hab3 : a * b = 576 := by nlinarith
    obtain ⟨ha24, hb24⟩ : a = 24 ∧ b = 24 := by
      have : (a - b) ^ 2 = 0 := by nlinarith [sq_nonneg (a + b - 48)]
      have hab5 : a = b := by nlinarith [sq_nonneg (a - b)]
      rw [← hab5] at hab3
      have h24 : a = 24 := by nlinarith
      exact ⟨h24, by rw [← hab5]; exact h24⟩
    constructor
    · have : (s : ℝ) = 576 := by rw [← ha2, ha24]; norm_num
      exact_mod_cast this
    · have : (k : ℝ) = 576 := by rw [← hb2, hb24]; norm_num
      exact_mod_cast this

/-! ### Conjectures 1.2 and 1.3 -/

/-- **Conjecture 1.2** (Zhang–Wu): every connected claw-free graph `G` of order `n ≥ 2`
satisfies `R(G) > n/4`. -/
@[expose] def ConjectureQuarter : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → IsClawFree G → 2 ≤ Fintype.card V → (Fintype.card V : ℝ) / 4 < randic G

/-- The function `f` of Conjecture 1.3, verbatim from the source (`arXiv:2612.04870v1`,
Section 1), whose TeX is `f(2r+1)=\frac{r-1}{2}+\sqrt r,\qquad`
`f(2r)=\frac{(r-1)(r-2)}{2r}+\frac{r-1}{\sqrt r}+\sqrt{\frac{r-1}{r}}`,
i.e. `f(2r+1) = (r-1)/2 + √r` and `f(2r) = (r-1)(r-2)/(2r) + (r-1)/√r + √((r-1)/r)`.
The source continues: "Here `f(n)=R(L(T_n))`, where `T_{2r+1}` is the star `K_{1,r}` with every
edge subdivided once and `T_{2r}` is obtained from `T_{2r+1}` by deleting one leaf; thus the
order of the tree `T_n`, not of its line graph, is the argument of `f`." Hence odd `n = 2r+1`
takes the two-term formula, even `n = 2r` the three-term formula, and for both parities
`r = ⌊n/2⌋` (so `f(2) = 0` and `f(3) = 1`, see `zwf_two`, `zwf_three`). -/
@[expose] noncomputable def zwf (n : ℕ) : ℝ :=
  if n % 2 = 1 then (((n / 2 : ℕ) : ℝ) - 1) / 2 + Real.sqrt (n / 2 : ℕ)
  else (((n / 2 : ℕ) : ℝ) - 1) * ((n / 2 : ℕ) - 2) / (2 * (n / 2 : ℕ)) +
    (((n / 2 : ℕ) : ℝ) - 1) / Real.sqrt (n / 2 : ℕ) +
    Real.sqrt ((((n / 2 : ℕ) : ℝ) - 1) / (n / 2 : ℕ))

/-- **Conjecture 1.3** (Zhang–Wu): every connected claw-free graph `G` of order `n ≥ 2`
satisfies `R(G) ≥ f(n)`. -/
@[expose] def ConjectureF : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → IsClawFree G → 2 ≤ Fintype.card V → zwf (Fintype.card V) ≤ randic G

/-- Section 1: `f(n) > n/4` for all `n ≥ 3`. -/
theorem f_gt_quarter {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) / 4 < zwf n := by
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · have h0 : (2 * r) % 2 = 0 := by omega
    have h1 : 2 * r / 2 = r := by omega
    have hr : 2 ≤ r := by omega
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    rw [zwf, ite_eq_right (by omega), h1]
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ r by linarith)
    have key : 0 < ((r : ℝ) - 1) / Real.sqrt r + Real.sqrt (((r : ℝ) - 1) / r) + 1 / r - 3 / 2 := by
      rcases (show r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with rfl | rfl | h4
      · have e1 : 1 / 2 < 1 / Real.sqrt 2 := by
          rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
          nlinarith [Real.sqrt_lt' (x := 2) (y := 2) (by norm_num) |>.mpr (by norm_num)]
        have e2 : 1 / 2 < Real.sqrt ((2 - 1) / 2) := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast
        norm_num at e1 e2 ⊢
        linarith
      · have e1 : 1 < 2 / Real.sqrt 3 := by
          rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          nlinarith [Real.sqrt_lt' (x := 3) (y := 2) (by norm_num) |>.mpr (by norm_num)]
        have e2 : 1 / 2 < Real.sqrt ((3 - 1) / 3) := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast
        norm_num at e1 e2 ⊢
        linarith
      · have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast h4
        have hs2 : 2 ≤ Real.sqrt r := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        have e1 : 3 / 2 ≤ ((r : ℝ) - 1) / Real.sqrt r := by
          rw [le_div_iff₀ hsr]; nlinarith
        have e2 : 0 ≤ Real.sqrt (((r : ℝ) - 1) / r) := Real.sqrt_nonneg _
        have e3 : 0 < 1 / (r : ℝ) := by positivity
        linarith
    have e : ((r : ℝ) - 1) * ((r : ℝ) - 2) / (2 * r) - ((2 * r : ℕ) : ℝ) / 4 = 1 / r - 3 / 2 := by
      push_cast; field_simp; ring
    linarith
  · have h0 : (2 * r + 1) % 2 = 1 := by omega
    have h1 : (2 * r + 1) / 2 = r := by omega
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    rw [zwf, ite_eq_left h0, h1]
    have : 1 ≤ Real.sqrt r := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    push_cast
    linarith

/-- Sanity check: `f(2) = 0 = R(L(T_2))`, since `L(K_2) = K_1`. -/
theorem zwf_two : zwf 2 = 0 := by
  norm_num [zwf]

/-- Sanity check: `f(3) = 1 = R(L(T_3))`, since `L(P_3) = K_2`. -/
theorem zwf_three : zwf 3 = 1 := by
  norm_num [zwf]

/-- Section 1: Conjecture 1.3 implies Conjecture 1.2 for graphs of order `n ≥ 3`. -/
theorem conjectureF_imp_quarter (hF : ConjectureF) (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hcf : IsClawFree G)
    (hn : 3 ≤ Fintype.card V) : (Fintype.card V : ℝ) / 4 < randic G := by
  classical
  exact (f_gt_quarter hn).trans_le (hF V G hc hcf (by omega))

theorem counterexample_576 :
    (counterexampleGraph 576 576).Connected ∧ IsClawFree (counterexampleGraph 576 576) ∧
      2 ≤ Fintype.card (GVert 576 576 (3 * 576)) ∧
      randic (counterexampleGraph 576 576) < Fintype.card (GVert 576 576 (3 * 576)) / 4 := by
  obtain ⟨hc, hcf, -⟩ := structure_lemma (s := 576) (k := 576) (by norm_num) (by norm_num)
  have hR := randic_counterexample_lt (s := 576) (k := 576) (by norm_num) (by norm_num) hyp_576
  refine ⟨hc, hcf, by rw [card_counterexample]; norm_num, ?_⟩
  rw [card_counterexample]
  push_cast at hR ⊢
  linarith

/-- **Theorem 1.5, consequence:** Conjecture 1.2 is false. -/
theorem conjecture_quarter_false : ¬ ConjectureQuarter := by
  intro hC
  obtain ⟨hc, hcf, h2, hR⟩ := counterexample_576
  have := hC _ (counterexampleGraph 576 576) hc hcf h2
  linarith

/-- **Theorem 1.5, consequence:** Conjecture 1.3 is false. -/
theorem conjecture_f_false : ¬ ConjectureF := by
  intro hC
  obtain ⟨hc, hcf, h2, hR⟩ := counterexample_576
  have h1 := hC _ (counterexampleGraph 576 576) hc hcf h2
  have h3 := f_gt_quarter (n := Fintype.card (GVert 576 576 (3 * 576)))
    (by rw [card_counterexample]; norm_num)
  linarith

end Papers.arxiv_2612_04870
