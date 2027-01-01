/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2608_08616.BasicCore

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.LabeledTree.Cayley

/-!
# Preliminaries: CSPs, Dependency Graphs, 2-Trees, LLL, and Tree Enumeration

This module re-exports `Papers.arxiv_2608_08616.BasicCore` (Sections 1–2 CSPs,
**Condition 1.1** `cond:sym-counting-LLL`, **Definitions 2.3–2.4**, and
**Theorems 2.1–2.2**) and formalizes rooted connected-subset and $2$-tree enumeration
for Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

- Rooted tree coefficients `upsilon` ($\upsilon_t = t^{t - 1} / t!$) and the ratio bound
  `upsilon_le_exp_pow` ($\upsilon_t \le e^{t - 1}$).
- Square-graph degree bound `sqGraph_degree_le` and **Lemma 5.5**
  (`lem:rooted-tree-coefficients`, `card_connected_subsets_le_upsilon`), proved via
  `PaperLib.Combinatorics.LabeledTree.Cayley.fintypeCard_isTree`.
- **Lemma 2.5** (`lemma:number-of-component`, `card_connected_subsets_le_exp_mul_pow`)
  and **Corollary 2.6** (`cor:num-2-tree`, `card_twoTrees_size_le_upsilon`,
  `card_twoTrees_size_le_exp`).
-/

public section

open Finset
open scoped BigOperators Nat

namespace Papers.arxiv_2608_08616

/-! ### 5. Rooted Connected Subsets and 2-Tree Enumeration (Lemma 5.5, Lemma 2.5, Corollary 2.6) -/

section TreeCounting

/-- Rooted tree coefficient `υ_t = t^{t - 1} / t!` from **Lemma 5.5**
(`lem:rooted-tree-coefficients`). -/
@[expose] noncomputable def upsilon (t : ℕ) : ℝ :=
  (t : ℝ) ^ (t - 1) / (t.factorial : ℝ)

lemma upsilon_one : upsilon 1 = 1 := by
  simp [upsilon]

lemma upsilon_pos {t : ℕ} (ht : 1 ≤ t) : 0 < upsilon t := by
  unfold upsilon
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  positivity

/-- Elementary ratio bound `υ_t ≤ e^{t - 1}` for all `t ≥ 1`. -/
theorem upsilon_le_exp_pow {t : ℕ} (ht : 1 ≤ t) : upsilon t ≤ Real.exp 1 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => simp [upsilon]
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hstep : upsilon (m + 1) = upsilon m * (1 + 1 / (m : ℝ)) ^ (m - 1) := by
      unfold upsilon
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      have h1 : (1 + 1 / (m : ℝ)) = ((m : ℝ) + 1) / (m : ℝ) := by field_simp
      rw [h1, div_pow]
      have hpow : ((m : ℝ) + 1) ^ m = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ k => simp [pow_succ']
      rw [hpow]
      have hfact : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hmpow : (m : ℝ) ^ (m - 1) ≠ 0 := by positivity
      field_simp [hfact, hm1, hmpow]
    have hratio : (1 + 1 / (m : ℝ)) ^ (m - 1) ≤ Real.exp 1 := by
      have hle : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (m : ℝ))]
      have hpow1 : (1 + 1 / (m : ℝ)) ^ (m - 1) ≤ Real.exp (1 / (m : ℝ)) ^ (m - 1) :=
        pow_le_pow_left₀ (by positivity) hle (m - 1)
      rw [← Real.exp_nat_mul] at hpow1
      have hmul : ((m - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) ≤ 1 := by
        have hsub : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        rw [mul_one_div, div_le_one hm_pos]
        exact hsub
      exact hpow1.trans (Real.exp_le_exp.mpr hmul)
    calc upsilon (m + 1)
        = upsilon m * (1 + 1 / (m : ℝ)) ^ (m - 1) := hstep
      _ ≤ Real.exp 1 ^ (m - 1) * Real.exp 1 := by
          exact mul_le_mul ih hratio (by positivity) (by positivity)
      _ = Real.exp 1 ^ m := by
          cases m with
          | zero => omega
          | succ k => simp [pow_succ]

/-- Degree bound for the square graph: if every vertex of `G` has degree `≤ Δ`, then every
vertex of `sqGraph G` has degree `≤ Δ^2`. -/
theorem sqGraph_degree_le {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] [DecidableRel (sqGraph G).Adj]
    {Δ : ℕ} (hΔ : ∀ v : α, G.degree v ≤ Δ) (u : α) :
    (sqGraph G).degree u ≤ Δ ^ 2 := by
  classical
  have hsub : (sqGraph G).neighborFinset u ⊆
      G.neighborFinset u ∪
        (G.neighborFinset u).biUnion (fun w => (G.neighborFinset w).erase u) := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    rcases hv.2 with hadj | ⟨w, hw1, hw2⟩
    · exact Finset.mem_union_left _ ((G.mem_neighborFinset _ _).mpr hadj)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
      · exact (G.mem_neighborFinset _ _).mpr hw1
      · exact Finset.mem_erase.mpr ⟨hv.1.symm, (G.mem_neighborFinset _ _).mpr hw2⟩
  have hcard_le : (sqGraph G).degree u ≤
      (G.neighborFinset u).card +
        ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card := by
    calc (sqGraph G).degree u
        = ((sqGraph G).neighborFinset u).card := rfl
      _ ≤ (G.neighborFinset u ∪
            (G.neighborFinset u).biUnion (fun w => (G.neighborFinset w).erase u)).card :=
          Finset.card_le_card hsub
      _ ≤ (G.neighborFinset u).card +
            ((G.neighborFinset u).biUnion (fun w => (G.neighborFinset w).erase u)).card :=
          Finset.card_union_le _ _
      _ ≤ (G.neighborFinset u).card +
            ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hterm : ∀ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card ≤ Δ - 1 := by
    intro w hw
    have huw : u ∈ G.neighborFinset w :=
      (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hw).symm
    rw [Finset.card_erase_of_mem huw]
    exact Nat.sub_le_sub_right (hΔ w) 1
  have hsum : ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card ≤
      (G.neighborFinset u).card * (Δ - 1) := by
    calc ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card
        ≤ ∑ _w ∈ G.neighborFinset u, (Δ - 1) := Finset.sum_le_sum hterm
      _ = (G.neighborFinset u).card * (Δ - 1) := by simp
  have hdu : (G.neighborFinset u).card ≤ Δ := hΔ u
  cases Δ with
  | zero =>
    have h0 : (G.neighborFinset u).card = 0 := Nat.le_zero.mp hdu
    omega
  | succ d =>
    have : (G.neighborFinset u).card + (G.neighborFinset u).card * d =
        (G.neighborFinset u).card * (d + 1) := by ring
    calc (sqGraph G).degree u
        ≤ (G.neighborFinset u).card + (G.neighborFinset u).card * d := by
          simpa using hcard_le.trans (Nat.add_le_add_left hsum _)
      _ = (G.neighborFinset u).card * (d + 1) := this
      _ ≤ (d + 1) * (d + 1) := Nat.mul_le_mul_right (d + 1) hdu
      _ = (d + 1) ^ 2 := by ring

/-- Every finite tree on at least two vertices has a leaf distinct from a prescribed root `r`. -/
private lemma exists_leaf_ne_root {U : Type*} [Fintype U]
    {T : SimpleGraph U} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card U) (r : U) :
    ∃ u₀ : U, u₀ ≠ r ∧ (T.neighborSet u₀).ncard = 1 := by
  classical
  have _ : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra hno
  push Not at hno
  have hpos : ∀ x : U, 1 ≤ (T.neighborSet x).ncard := fun x =>
    Nat.succ_le_of_lt (SimpleGraph.IsTree.pos_ncard_neighborSet hT x)
  have hsum_eq := SimpleGraph.IsTree.sum_ncard_neighborSet_sub_one hT
  have hsum_ge : Fintype.card U - 1 ≤ ∑ x : U, ((T.neighborSet x).ncard - 1) := by
    calc Fintype.card U - 1
        = (Finset.univ.erase r).card := by simp [Finset.card_erase_of_mem]
      _ = ∑ _x ∈ Finset.univ.erase r, 1 := by simp
      _ ≤ ∑ x ∈ Finset.univ.erase r, ((T.neighborSet x).ncard - 1) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hne : x ≠ r := (Finset.mem_erase.mp hx).1
          have h1 := hpos x
          have h2 := hno x hne
          omega
      _ ≤ ∑ x : U, ((T.neighborSet x).ncard - 1) :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  omega

/-- Peeling a leaf `u₀ ≠ r` adjacent to `w` reduces the rooted tree-homomorphism count by at most
a factor `Δ`. -/
private lemma card_tree_hom_peel_leaf {U α : Type*} [Fintype U] [DecidableEq U]
    [Fintype α] [DecidableEq α] {T : SimpleGraph U} [DecidableRel T.Adj]
    {G : SimpleGraph α} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ x : α, G.degree x ≤ Δ)
    {r u₀ w : U} (hu₀_ne : u₀ ≠ r) (hw_adj : T.Adj u₀ w)
    (T' : SimpleGraph {x : U // x ≠ u₀}) [DecidableRel T'.Adj]
    (hT'_le : ∀ x y, T'.Adj x y → T.Adj x.1 y.1) (v : α) :
    (Finset.univ.filter (fun f : U → α =>
      f r = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))).card ≤
    (Finset.univ.filter (fun g : {x : U // x ≠ u₀} → α =>
      g ⟨r, hu₀_ne.symm⟩ = v ∧ ∀ x y, T'.Adj x y → G.Adj (g x) (g y))).card * Δ := by
  let U' := {x : U // x ≠ u₀}
  have hw_ne : w ≠ u₀ := hw_adj.ne.symm
  let S := Finset.univ.filter (fun f : U → α =>
    f r = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))
  let S' := Finset.univ.filter (fun g : U' → α =>
    g ⟨r, hu₀_ne.symm⟩ = v ∧ ∀ x y, T'.Adj x y → G.Adj (g x) (g y))
  let B := S'.sigma (fun g => G.neighborFinset (g ⟨w, hw_ne⟩))
  have hle_B : S.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun f => ⟨fun x : U' => f x.1, f u₀⟩) ?_ ?_
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_filter] at hf
      rcases hf with ⟨_, hfr, hhom⟩
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hfr, fun x y hxy => hhom x.1 y.1 (hT'_le x y hxy)⟩, ?_⟩
      exact (G.mem_neighborFinset _ _).mpr (hhom w u₀ hw_adj.symm)
    · intro f₁ _ f₂ _ heq
      have h1 : (fun x : U' => f₁ x.1) = (fun x : U' => f₂ x.1) := by
        simpa using congrArg Sigma.fst heq
      have h2 : f₁ u₀ = f₂ u₀ := by simpa using congrArg Sigma.snd heq
      funext x
      by_cases hx : x = u₀
      · subst hx; exact h2
      · exact congrFun h1 ⟨x, hx⟩
  have hB_le : B.card ≤ S'.card * Δ := by
    rw [Finset.card_sigma]
    calc ∑ g ∈ S', (G.neighborFinset (g ⟨w, hw_ne⟩)).card
        ≤ ∑ _g ∈ S', Δ := Finset.sum_le_sum fun g _ => hΔ (g ⟨w, hw_ne⟩)
      _ = S'.card * Δ := by simp
  exact hle_B.trans hB_le

/-- Counting graph homomorphisms from a finite tree rooted at `r` into a graph of maximum degree
`≤ Δ` with prescribed root image `v`: at most `Δ^(|V(T)| - 1)` homomorphisms. -/
private lemma card_tree_hom_fixed_root.{u, w} {U : Type u} {α : Type w} [Fintype U] [DecidableEq U]
    [Fintype α] [DecidableEq α] (T : SimpleGraph U) [DecidableRel T.Adj] (hT : T.IsTree) (r : U)
    (G : SimpleGraph α) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ x : α, G.degree x ≤ Δ) (v : α) :
    (Finset.univ.filter (fun f : U → α =>
      f r = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))).card ≤ Δ ^ (Fintype.card U - 1) := by
  classical
  suffices ∀ (n : ℕ) (U : Type u) [Fintype U] [DecidableEq U] (_ : Fintype.card U = n)
      (T : SimpleGraph U) [DecidableRel T.Adj] (_ : T.IsTree) (r : U),
      (Finset.univ.filter (fun f : U → α =>
        f r = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))).card ≤ Δ ^ (n - 1) by
    exact this (Fintype.card U) U rfl T hT r
  intro n
  induction n with
  | zero =>
    intro U _ _ hn _ _ _ r
    exact absurd (Fintype.card_pos_iff.mpr ⟨r⟩) (by omega)
  | succ m ih =>
    intro U _ _ hn T _ hT r
    cases m with
    | zero =>
      have hsub : (Finset.univ.filter (fun f : U → α =>
          f r = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => ?_
        rw [Finset.mem_filter] at hf₁ hf₂
        funext x
        have hxr : x = r := Fintype.card_le_one_iff.mp (by omega) x r
        rw [hxr, hf₁.2.1, hf₂.2.1]
      simpa using hsub
    | succ k =>
      obtain ⟨u₀, hu₀_ne, hu₀_deg⟩ := exists_leaf_ne_root hT (by omega) r
      obtain ⟨w, hw_set⟩ := Set.ncard_eq_one.mp hu₀_deg
      have hw_adj : T.Adj u₀ w := by
        have : w ∈ T.neighborSet u₀ := by rw [hw_set]; exact Set.mem_singleton w
        exact this
      let U' := {x : U // x ≠ u₀}
      let T' : SimpleGraph U' := T.induce {u₀}ᶜ
      have hT' : T'.IsTree := hT.induce_compl_singleton_of_neighborSet_eq_singleton hw_set
      have hcard' : Fintype.card U' = k + 1 := by
        have h1 := Fintype.card_subtype_compl (fun x : U => x = u₀)
        rw [Fintype.card_subtype_eq] at h1
        have h2 : Fintype.card U' = Fintype.card {x : U // ¬x = u₀} :=
          Fintype.card_congr (Equiv.refl _)
        omega
      have hih := ih U' hcard' T' hT' ⟨r, hu₀_ne.symm⟩
      calc _ ≤ _ * Δ := card_tree_hom_peel_leaf hΔ hu₀_ne hw_adj T' (fun _ _ h => h) v
        _ ≤ Δ ^ ((k + 1) - 1) * Δ := Nat.mul_le_mul_right Δ hih
        _ = Δ ^ ((k + 1 + 1) - 1) := by simp [pow_succ]

/-- Extend a bijection `{i ≠ r0} ≃ {x ∈ S | x ≠ v}` to a root-preserving bijection `Fin t ≃ S`. -/
private def extendRootLabeling {α : Type*} [DecidableEq α] {t : ℕ} {S : Finset α} {v : α}
    (hv : v ∈ S) (r0 : Fin t)
    (e : {i : Fin t // i ≠ r0} ≃ {x : {x : α // x ∈ S} // x ≠ ⟨v, hv⟩}) :
    Fin t ≃ {x : α // x ∈ S} where
  toFun i := if hi : i = r0 then ⟨v, hv⟩ else (e ⟨i, hi⟩).1
  invFun y := if hy : y = ⟨v, hv⟩ then r0 else (e.symm ⟨y, hy⟩).1
  left_inv i := by
    by_cases hi : i = r0
    · subst hi; simp
    · have hne : (e ⟨i, hi⟩).1 ≠ ⟨v, hv⟩ := (e ⟨i, hi⟩).2
      simp [hi, hne]
  right_inv y := by
    by_cases hy : y = ⟨v, hv⟩
    · subst hy; simp
    · have hne : (e.symm ⟨y, hy⟩).1 ≠ r0 := (e.symm ⟨y, hy⟩).2
      simp [hy, hne]

/-- For a `t`-element set `S` containing `v`, there are `(t - 1)!` bijections `Fin t ≃ S`
mapping `r0` to `v`. -/
private lemma card_rootLabelings {α : Type*} [DecidableEq α] {t : ℕ}
    {S : Finset α} {v : α} (hv : v ∈ S) (hcard : S.card = t) (r0 : Fin t) :
    (Finset.univ.filter (fun (ψ : Fin t ≃ {x : α // x ∈ S}) => (ψ r0).1 = v)).card =
      (t - 1).factorial := by
  classical
  have hcardS : Fintype.card {x : α // x ∈ S} = t := by simp [hcard]
  let A := {i : Fin t // i ≠ r0}
  let B := {x : {x : α // x ∈ S} // x ≠ ⟨v, hv⟩}
  have hcardA : Fintype.card A = t - 1 := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin t => i = r0)
    rw [Fintype.card_subtype_eq, Fintype.card_fin] at h1
    exact (Fintype.card_congr (Equiv.refl _)).trans h1
  have hcardB : Fintype.card B = t - 1 := by
    have h1 := Fintype.card_subtype_compl (fun x : {x : α // x ∈ S} => x = ⟨v, hv⟩)
    rw [Fintype.card_subtype_eq, hcardS] at h1
    exact (Fintype.card_congr (Equiv.refl _)).trans h1
  have hbij :
      (Finset.univ.filter (fun (ψ : Fin t ≃ {x : α // x ∈ S}) => (ψ r0).1 = v)).card =
        Fintype.card (A ≃ B) := by
    refine Finset.card_bij
      (fun ψ hψ =>
        { toFun := fun i => ⟨ψ i.1, fun h => i.2 (ψ.injective (by
            have h0 : ψ r0 = ⟨v, hv⟩ := Subtype.ext (Finset.mem_filter.mp hψ).2
            exact h.trans h0.symm))⟩
          invFun := fun y => ⟨ψ.symm y.1, fun h => y.2 (by
            have h0 : ψ r0 = ⟨v, hv⟩ := Subtype.ext (Finset.mem_filter.mp hψ).2
            calc y.1 = ψ (ψ.symm y.1) := (ψ.apply_symm_apply y.1).symm
              _ = ψ r0 := by rw [h]
              _ = ⟨v, hv⟩ := h0)⟩
          left_inv := fun i => by ext; simp
          right_inv := fun y => by ext; simp })
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ψ₁ hψ₁ ψ₂ hψ₂ heq
      ext i
      by_cases hi : i = r0
      · subst hi
        rw [(Finset.mem_filter.mp hψ₁).2, (Finset.mem_filter.mp hψ₂).2]
      · exact congrArg (fun e : A ≃ B => (e ⟨i, hi⟩).1.1) heq
    · intro e _
      refine ⟨extendRootLabeling hv r0 e,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [extendRootLabeling]⟩, ?_⟩
      ext ⟨i, hi⟩
      simp [extendRootLabeling, hi]
  rw [hbij]
  have eAB : A ≃ B := Fintype.equivOfCardEq (hcardA.trans hcardB.symm)
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl A) eAB.symm), Fintype.card_perm, hcardA]

/-- Injective encoding of connected `t`-sets containing `v` (paired with root-preserving labelings)
into pairs of labeled trees on `Fin t` and rooted graph homomorphisms into `G`. -/
private lemma card_connected_sigma_labelings_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) {t : ℕ} (r0 : Fin t) :
    ((@Finset.filter (Finset α)
        (fun S => v ∈ S ∧ S.card = t ∧ (G.induce (S : Set α)).Connected)
        (Classical.decPred _) Finset.univ).sigma
      (fun S => Finset.univ.filter (fun (ψ : Fin t ≃ {x : α // x ∈ S}) => (ψ r0).1 = v))).card ≤
    ((@Finset.filter (SimpleGraph (Fin t)) (fun T => T.IsTree)
        (Classical.decPred _) Finset.univ).sigma
      (fun T => @Finset.filter (Fin t → α)
        (fun f => f r0 = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))
        (Classical.decPred _) Finset.univ)).card := by
  classical
  let Conn := @Finset.filter (Finset α)
    (fun S => v ∈ S ∧ S.card = t ∧ (G.induce (S : Set α)).Connected)
    (Classical.decPred _) Finset.univ
  have hspan : ∀ S : Finset α, S ∈ Conn →
      ∃ T : SimpleGraph {x : α // x ∈ S}, T ≤ G.induce (S : Set α) ∧ T.IsTree := by
    intro S hS
    simp only [Conn, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact SimpleGraph.Connected.exists_isTree_le hS.2.2
  refine Finset.card_le_card_of_injOn
    (fun p =>
      let T_S := if hp : p.1 ∈ Conn then Classical.choose (hspan p.1 hp) else ⊥
      ⟨T_S.comap p.2, fun i => (p.2 i).1⟩) ?_ ?_
  · intro ⟨S, ψ⟩ hp
    rw [Finset.mem_coe, Finset.mem_sigma] at hp
    rcases hp with ⟨hS, hψ⟩
    let T_S := Classical.choose (hspan S hS)
    have hTS := Classical.choose_spec (hspan S hS)
    have hT_S : (if hp : S ∈ Conn then Classical.choose (hspan S hp) else ⊥) = T_S :=
      dite_eq_left hS
    have htree_fin : (T_S.comap ψ).IsTree := by
      have hiso : T_S.comap ψ ≃g T_S := { toEquiv := ψ, map_rel_iff' := Iff.rfl }
      exact SimpleGraph.Iso.isTree_iff hiso |>.mpr hTS.2
    rw [Finset.mem_coe, Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT_S]
      exact htree_fin
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT_S]
      exact ⟨(Finset.mem_filter.mp hψ).2, fun x y hxy => hTS.1 hxy⟩
  · intro ⟨S₁, ψ₁⟩ _ ⟨S₂, ψ₂⟩ _ heq
    have hf : (fun i : Fin t => (ψ₁ i).1) = (fun i : Fin t => (ψ₂ i).1) := by
      simpa using congrArg Sigma.snd heq
    have hS_eq : S₁ = S₂ := by
      ext x
      constructor
      · intro hx
        have hx' : x = (ψ₂ (ψ₁.symm ⟨x, hx⟩)).1 := by simpa using congrFun hf (ψ₁.symm ⟨x, hx⟩)
        rw [hx']; exact (ψ₂ _).2
      · intro hx
        have hx' : (ψ₁ (ψ₂.symm ⟨x, hx⟩)).1 = x := by simpa using congrFun hf (ψ₂.symm ⟨x, hx⟩)
        rw [← hx']; exact (ψ₁ _).2
    subst hS_eq
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext i
    exact congrFun hf i

private lemma upsilon_eq_div_pred_factorial {t : ℕ} (ht : 2 ≤ t) :
    (t : ℝ) ^ (t - 2) / ((t - 1).factorial : ℝ) = upsilon t := by
  unfold upsilon
  have hfact_pos : (0 : ℝ) < ((t - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have htfact : (t.factorial : ℝ) = (t : ℝ) * ((t - 1).factorial : ℝ) := by
    cases t with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  have htpow : (t : ℝ) ^ (t - 1) = (t : ℝ) * (t : ℝ) ^ (t - 2) := by
    cases t with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ m => simp [pow_succ']
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [htfact, htpow]
  field_simp [ht_ne, ne_of_gt hfact_pos]

private lemma card_connected_subsets_one_le {α : Type*} [Fintype α]
    (G : SimpleGraph α) (v : α) :
    (@Finset.filter (Finset α)
      (fun S => v ∈ S ∧ S.card = 1 ∧ (G.induce (S : Set α)).Connected)
      (Classical.decPred _) Finset.univ).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
  have h1 : S₁ = {v} := Finset.card_eq_one.mp hS₁.2.1 |>.elim fun x hx => by
    have hv : v ∈ ({x} : Finset α) := hx ▸ hS₁.1
    rw [← Finset.mem_singleton.mp hv] at hx; exact hx
  have h2 : S₂ = {v} := Finset.card_eq_one.mp hS₂.2.1 |>.elim fun x hx => by
    have hv : v ∈ ({x} : Finset α) := hx ▸ hS₂.1
    rw [← Finset.mem_singleton.mp hv] at hx; exact hx
  rw [h1, h2]

/-- **Lemma 5.5 (`lem:rooted-tree-coefficients`, Borgs–Chayes–Kahn–Lovász Lemma 2.1(c))**:
In a graph of maximum degree `≤ Δ`, the number of connected vertex sets of size `t ≥ 1`
containing a fixed vertex `v` is at most `υ_t * Δ^(t - 1)`. -/
theorem card_connected_subsets_le_upsilon {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ u : α, G.degree u ≤ Δ)
    (v : α) {t : ℕ} (ht : 1 ≤ t) :
    ((@Finset.filter (Finset α)
      (fun S => v ∈ S ∧ S.card = t ∧ (G.induce (S : Set α)).Connected)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤ upsilon t * (Δ : ℝ) ^ (t - 1) := by
  classical
  by_cases ht1 : t = 1
  · subst ht1
    simpa [upsilon_one] using (Nat.cast_le (α := ℝ)).mpr (card_connected_subsets_one_le G v)
  have ht2 : 2 ≤ t := by omega
  let r0 : Fin t := ⟨0, by omega⟩
  let Conn := @Finset.filter (Finset α)
    (fun S => v ∈ S ∧ S.card = t ∧ (G.induce (S : Set α)).Connected)
    (Classical.decPred _) Finset.univ
  let rootLabelings (S : Finset α) :=
    Finset.univ.filter (fun (ψ : Fin t ≃ {x : α // x ∈ S}) => (ψ r0).1 = v)
  let Trees := @Finset.filter (SimpleGraph (Fin t)) (fun T => T.IsTree)
    (Classical.decPred _) Finset.univ
  let Homs (T : SimpleGraph (Fin t)) := @Finset.filter (Fin t → α)
    (fun f => f r0 = v ∧ ∀ x y, T.Adj x y → G.Adj (f x) (f y))
    (Classical.decPred _) Finset.univ
  have hinj : (Conn.sigma rootLabelings).card ≤ (Trees.sigma Homs).card :=
    card_connected_sigma_labelings_le G v r0
  have hLHS : (Conn.sigma rootLabelings).card = Conn.card * (t - 1).factorial := by
    rw [Finset.card_sigma]
    calc ∑ S ∈ Conn, (rootLabelings S).card
        = ∑ _S ∈ Conn, (t - 1).factorial := Finset.sum_congr rfl fun S hS => by
            simp only [Conn, Finset.mem_filter, Finset.mem_univ, true_and] at hS
            exact card_rootLabelings hS.1 hS.2.1 r0
      _ = Conn.card * (t - 1).factorial := by simp
  have hTrees : Trees.card = t ^ (t - 2) := by
    have _ : Nonempty (Fin t) := ⟨r0⟩
    simpa [Trees, Fintype.card_subtype] using SimpleGraph.fintypeCard_isTree (Fin t)
  have hRHS : (Trees.sigma Homs).card ≤ t ^ (t - 2) * Δ ^ (t - 1) := by
    rw [Finset.card_sigma]
    calc ∑ T ∈ Trees, (Homs T).card
        ≤ ∑ _T ∈ Trees, Δ ^ (t - 1) := Finset.sum_le_sum fun T hT => by
          have hcard := card_tree_hom_fixed_root T (Finset.mem_filter.mp hT).2 r0 G hΔ v
          rw [Fintype.card_fin] at hcard
          refine le_trans (le_of_eq ?_) hcard
          congr 1; ext f; simp [Homs]
      _ = Trees.card * Δ ^ (t - 1) := by simp
      _ = t ^ (t - 2) * Δ ^ (t - 1) := by rw [hTrees]
  have hreal : (Conn.card : ℝ) * ((t - 1).factorial : ℝ) ≤
      (t : ℝ) ^ (t - 2) * (Δ : ℝ) ^ (t - 1) := by
    exact_mod_cast (show Conn.card * (t - 1).factorial ≤ t ^ (t - 2) * Δ ^ (t - 1) by omega)
  have hfact_pos : (0 : ℝ) < ((t - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [← le_div_iff₀ hfact_pos] at hreal
  calc (Conn.card : ℝ)
      ≤ (t : ℝ) ^ (t - 2) * (Δ : ℝ) ^ (t - 1) / ((t - 1).factorial : ℝ) := hreal
    _ = ((t : ℝ) ^ (t - 2) / ((t - 1).factorial : ℝ)) * (Δ : ℝ) ^ (t - 1) := by ring
    _ = upsilon t * (Δ : ℝ) ^ (t - 1) := by rw [upsilon_eq_div_pred_factorial ht2]

/-- **Lemma 2.5 (`lemma:number-of-component`)**: at most `(e Δ)^{t - 1}` connected vertex sets
of size `t ≥ 1` containing `v`. -/
theorem card_connected_subsets_le_exp_mul_pow {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ u : α, G.degree u ≤ Δ)
    (v : α) {t : ℕ} (ht : 1 ≤ t) :
    ((@Finset.filter (Finset α)
      (fun S => v ∈ S ∧ S.card = t ∧ (G.induce (S : Set α)).Connected)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤ (Real.exp 1 * (Δ : ℝ)) ^ (t - 1) := by
  calc _ ≤ upsilon t * (Δ : ℝ) ^ (t - 1) := card_connected_subsets_le_upsilon G hΔ v ht
    _ ≤ Real.exp 1 ^ (t - 1) * (Δ : ℝ) ^ (t - 1) := by
        gcongr; exact upsilon_le_exp_pow ht
    _ = (Real.exp 1 * (Δ : ℝ)) ^ (t - 1) := (mul_pow _ _ _).symm

private lemma depGraph_degree_le_of_depDeg {V : Type*} {Q : V → Type*} {C : Type*}
    [Fintype C] [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (u : C) :
    (Φ.depGraph 𝒞).degree u ≤ D := by
  by_cases hu : u ∈ 𝒞
  · have hsub : (Φ.depGraph 𝒞).neighborFinset u ⊆
        𝒞.filter (fun c' => (Φ.depGraph 𝒞).Adj u c') := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_filter.mpr ⟨hw.2.1, hw⟩
    exact (Finset.card_le_card hsub).trans (hD u hu)
  · have hemp : (Φ.depGraph 𝒞).neighborFinset u = ∅ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp [CSPFormula.depGraph, hu]
    simp [SimpleGraph.degree, hemp]

/-- Sharp `υ_t`-bound for rooted $2$-trees of size `t ≥ 1` (**Corollary 2.6** + **Lemma 5.5**). -/
theorem card_twoTrees_size_le_upsilon {V : Type*} {Q : V → Type*} {C : Type*}
    [Finite C] [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (c₀ : C) {t : ℕ} (ht : 1 ≤ t) :
    (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) ≤
      upsilon t * ((D : ℝ) ^ 2) ^ (t - 1) := by
  let _ : Fintype C := Fintype.ofFinite C
  have hdegSq : ∀ u : C, (sqGraph (Φ.depGraph 𝒞)).degree u ≤ D ^ 2 :=
    fun u => sqGraph_degree_le (Φ.depGraph 𝒞) (depGraph_degree_le_of_depDeg Φ hD) u
  let Conn := @Finset.filter (Finset C)
    (fun S => c₀ ∈ S ∧ S.card = t ∧ ((sqGraph (Φ.depGraph 𝒞)).induce (S : Set C)).Connected)
    (Classical.decPred _) Finset.univ
  have hsub : (Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t) ⊆ Conn := by
    intro T hT
    rw [Finset.mem_filter, Φ.mem_twoTrees_iff] at hT
    rcases hT with ⟨⟨_, hc₀T, htwo⟩, hcard⟩
    simp only [Conn, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hc₀T, hcard, htwo.connected⟩
  have hle : (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) ≤ (Conn.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  calc _ ≤ upsilon t * ((D ^ 2 : ℕ) : ℝ) ^ (t - 1) :=
        hle.trans (card_connected_subsets_le_upsilon (sqGraph (Φ.depGraph 𝒞)) hdegSq c₀ ht)
    _ = upsilon t * ((D : ℝ) ^ 2) ^ (t - 1) := by push_cast; rfl

/-- **Corollary 2.6 (`cor:num-2-tree`)**: at most `(e D^2)^{t - 1}` $2$-trees of size `t ≥ 1`
containing `c₀`. -/
theorem card_twoTrees_size_le_exp {V : Type*} {Q : V → Type*} {C : Type*}
    [Finite C] [DecidableEq V] [DecidableEq C]
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {D : ℕ}
    (hD : ∀ c ∈ 𝒞, Φ.depDeg 𝒞 c ≤ D) (c₀ : C) {t : ℕ} (ht : 1 ≤ t) :
    (((Φ.twoTrees 𝒞 c₀).filter (fun T => T.card = t)).card : ℝ) ≤
      (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) := by
  calc _ ≤ upsilon t * ((D : ℝ) ^ 2) ^ (t - 1) := card_twoTrees_size_le_upsilon Φ hD c₀ ht
    _ ≤ Real.exp 1 ^ (t - 1) * ((D : ℝ) ^ 2) ^ (t - 1) := by
        gcongr; exact upsilon_le_exp_pow ht
    _ = (Real.exp 1 * (D : ℝ) ^ 2) ^ (t - 1) := (mul_pow _ _ _).symm

end TreeCounting

end Papers.arxiv_2608_08616
