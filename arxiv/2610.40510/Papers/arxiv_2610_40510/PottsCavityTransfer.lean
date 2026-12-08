module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PottsCavityCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potts Bethe-State Cavity Transfer (Step 2 of Lemma 4.12)

Formalization of **Step 2** of the proof of **Lemma 4.12** (`lem:potts-pointwise-rs-free-energy`)
in **Appendix A.3** (`subsec:app-potts-rs`) of Chen–Wang–Zhang, *Zero-freeness for Random Regular
Graphs up to the Replica Symmetry Breaking Threshold* (arXiv:2610.40510v2), building on
`PottsCavityCore.lean`:

1. **Distance-2 overlap bound (`overlap_fraction_le`)**: bounds the probability over uniform
   `(u, e) ∈ V^x × (DirEdge G)^y` that two distinct deleted objects lie within graph distance `2`
   by `4 (d² + d + 1) K₀² / n`.
2. **Cavity-boundary structure (`cavitySet_structure_of_not_overlap`)**: outside the overlap event,
   every cavity vertex has a unique missing neighbor, `|𝒞(G)| = d x + 2 y`, and summing any edge
   function over `(c, c')` for `c ∈ 𝒞(G)` decomposes cleanly over deleted vertices and edges.
3. **Cavity-boundary deletion transfer (`step2_potts_cavity_boundary_message_avg`)**: transfers the
   state-weighted directed-edge cavity message average (Step 1) to the cavity-boundary message
   average outside the overlap event (Eq. 30 / Appendix A.3).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### Step 2: Distance-2 Overlap Bound and Cavity-Boundary Deletion Transfer -/

section Step2CavityTransfer

private lemma graphDistLe2_symm {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (h : GraphDistLe2 G a b) : GraphDistLe2 G b a := by
  rcases h with rfl | hab | ⟨z, haz, hzb⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ((G.adj_comm a b).mp hab))
  · exact Or.inr (Or.inr ⟨z, (G.adj_comm z b).mp hzb, (G.adj_comm a z).mp haz⟩)

private lemma sum_graphDistLe2_le {d n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d)) (a : Fin n) :
    open scoped Classical in
    ∑ b : Fin n, (if GraphDistLe2 G a b then (1 : ℝ) else 0) ≤
      (d : ℝ) ^ 2 + (d : ℝ) + 1 := by
  classical
  let B : Finset (Fin n) :=
    insert a (adjFinset G a ∪ (adjFinset G a).biUnion fun z => adjFinset G z)
  have hsub : Finset.univ.filter (fun b : Fin n => GraphDistLe2 G a b) ⊆ B := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp only [B, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, adjFinset,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hb with rfl | hab | ⟨z, haz, hzb⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hab)
    · exact Or.inr (Or.inr ⟨z, haz, hzb⟩)
  have hcardB : #B ≤ d ^ 2 + d + 1 := by
    have hbi : #((adjFinset G a).biUnion fun z => adjFinset G z) ≤ d * d := by
      calc #((adjFinset G a).biUnion fun z => adjFinset G z)
          ≤ ∑ z ∈ adjFinset G a, #(adjFinset G z) := Finset.card_biUnion_le
        _ = d * d := by
            simp [card_adjFinset_of_mem_prescribedDegreeSet hG]
    calc #B ≤ #(adjFinset G a ∪ (adjFinset G a).biUnion fun z => adjFinset G z) + 1 :=
            Finset.card_insert_le a _
      _ ≤ (#(adjFinset G a) + #((adjFinset G a).biUnion fun z => adjFinset G z)) + 1 :=
            Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (d + d * d) + 1 := by
            rw [card_adjFinset_of_mem_prescribedDegreeSet hG]; omega
      _ = d ^ 2 + d + 1 := by ring
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_card hsub).trans hcardB

private def piSplitEquiv {α : Type*} {m : ℕ} (i : Fin (m + 1)) :
    (Fin (m + 1) → α) ≃ α × (Fin m → α) where
  toFun f := (f i, fun j => f (i.succAbove j))
  invFun p := i.insertNth p.1 p.2
  left_inv f := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simp
  right_inv p := by
    rcases p with ⟨a, g⟩
    refine Prod.ext (by simp) ?_
    funext j; simp

/-- Summing a single-coordinate function over the finite product finset `S^k`. -/
theorem sum_piFinset_coord {α : Type*} (S : Finset α) {k : ℕ}
    (i : Fin k) (g : α → ℝ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), g (f i) =
      (#S : ℝ) ^ (k - 1) * ∑ a ∈ S, g a := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := piSplitEquiv (α := α) i
    have hbij : ∑ f ∈ Fintype.piFinset (fun _ : Fin (m + 1) => S), g (f i) =
        ∑ p ∈ S ×ˢ Fintype.piFinset (fun _ : Fin m => S), g p.1 := by
      refine Finset.sum_nbij e ?_ ?_ ?_ ?_
      · intro f hf
        simp only [Fintype.mem_piFinset, Finset.mem_product] at hf ⊢
        exact ⟨hf i, fun j => hf (i.succAbove j)⟩
      · intro f₁ _ f₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_product] at hp ⊢
        intro r
        by_cases hr : r = i
        · subst hr; simpa [e, piSplitEquiv] using hp.1
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
          simpa [e, piSplitEquiv] using hp.2 j
      · intro f _; rfl
    rw [hbij, Finset.sum_product]
    simp only [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.add_sub_cancel, ← Finset.mul_sum]

private lemma sum_piFinset_pair_coord {α : Type*} (S : Finset α) {k : ℕ}
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) (g : α → α → ℝ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), g (f i₁) (f i₂) =
      (#S : ℝ) ^ (k - 2) * ∑ a ∈ S, ∑ b ∈ S, g a b := by
  cases k with
  | zero => exact Fin.elim0 i₁
  | succ m =>
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
    let e := piSplitEquiv (α := α) i₁
    have hbij : ∑ f ∈ Fintype.piFinset (fun _ : Fin (m + 1) => S), g (f i₁) (f i₂) =
        ∑ p ∈ S ×ˢ Fintype.piFinset (fun _ : Fin m => S), g p.1 (p.2 j) := by
      refine Finset.sum_nbij e ?_ ?_ ?_ ?_
      · intro f hf
        simp only [Fintype.mem_piFinset, Finset.mem_product] at hf ⊢
        exact ⟨hf i₁, fun r => hf (i₁.succAbove r)⟩
      · intro f₁ _ f₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_product] at hp ⊢
        intro r
        by_cases hr : r = i₁
        · subst hr; simpa [e, piSplitEquiv] using hp.1
        · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hr
          simpa [e, piSplitEquiv] using hp.2 t
      · intro f _
        change g (f i₁) (f i₂) = g (f i₁) (f (i₁.succAbove j))
        rw [hj]
    rw [hbij, Finset.sum_product]
    simp_rw [sum_piFinset_coord S j, ← Finset.mul_sum]
    rfl

/-- **Distance-2 overlap probability bound (Appendix A.3, Step 2)**: on any `d`-regular graph `G`
on `Fin n` (`d ≥ 1`, `n ≥ 1`), when `x + y ≤ K₀`, the probability over uniform
`(u, e) ∈ V^x × (DirEdge G)^y` that two distinct deleted objects lie within graph distance `2` is
at most `4 (d² + d + 1) K₀² / n`. -/
theorem overlap_fraction_le {d n x y K₀ : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))
    (hxy : x + y ≤ K₀) :
    open scoped Classical in
    (1 / (((n : ℝ) ^ x) * ((#(dirEdgeFinset G) : ℝ) ^ y))) *
      ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => dirEdgeFinset G),
        (if HasOverlap G u e then (1 : ℝ) else 0) ≤
      4 * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (K₀ : ℝ) ^ 2 / (n : ℝ) := by
  classical
  set E := dirEdgeFinset G
  set B : ℝ := (d : ℝ) ^ 2 + (d : ℝ) + 1
  let d2 : Fin n → Fin n → ℝ := fun a b => if GraphDistLe2 G a b then 1 else 0
  let eDist : Fin n × Fin n → Fin n × Fin n → ℝ := fun p₁ p₂ =>
    d2 p₁.1 p₂.1 + d2 p₁.1 p₂.2 + d2 p₁.2 p₂.1 + d2 p₁.2 p₂.2
  have hd2_nn : ∀ a b, 0 ≤ d2 a b := fun a b => by dsimp only [d2]; split_ifs <;> norm_num
  have hd2_symm : ∀ a b, d2 a b = d2 b a := fun a b => by
    dsimp only [d2]; by_cases h : GraphDistLe2 G a b
    · simp [h, graphDistLe2_symm h]
    · have h' : ¬ GraphDistLe2 G b a := fun h' => h (graphDistLe2_symm h')
      simp [h, h']
  have hd2_sum : ∀ a, ∑ b : Fin n, d2 a b ≤ B := fun a => sum_graphDistLe2_le hG a
  have heDist_nn : ∀ p₁ p₂, 0 ≤ eDist p₁ p₂ := fun p₁ p₂ => by
    dsimp only [eDist]
    linarith [hd2_nn p₁.1 p₂.1, hd2_nn p₁.1 p₂.2, hd2_nn p₁.2 p₂.1, hd2_nn p₁.2 p₂.2]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEcard : (#E : ℝ) = (d : ℝ) * (n : ℝ) := by
    exact_mod_cast card_dirEdgeFinset_of_mem_prescribedDegreeSet hG
  have hEpos : (0 : ℝ) < (#E : ℝ) := by rw [hEcard]; positivity
  have hden_pos : 0 < ((n : ℝ) ^ x) * ((#E : ℝ) ^ y) := by positivity
  let T1 : (Fin x → Fin n) → ℝ := fun u =>
    ∑ i₁ : Fin x, ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin x => i₁ ≠ i₂), d2 (u i₁) (u i₂)
  let T2 : (Fin x → Fin n) → (Fin y → Fin n × Fin n) → ℝ := fun u e =>
    ∑ i : Fin x, ∑ j : Fin y, (d2 (u i) (e j).1 + d2 (u i) (e j).2)
  let T3 : (Fin y → Fin n × Fin n) → ℝ := fun e =>
    ∑ j₁ : Fin y, ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin y => j₁ ≠ j₂), eDist (e j₁) (e j₂)
  have hpt : ∀ (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n),
      (if HasOverlap G u e then (1 : ℝ) else 0) ≤ T1 u + T2 u e + T3 e := by
    intro u e
    have hnn1 : 0 ≤ T1 u := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hd2_nn _ _
    have hnn2 : 0 ≤ T2 u e :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hd2_nn _ _) (hd2_nn _ _)
    have hnn3 : 0 ≤ T3 e := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => heDist_nn _ _
    by_cases hov : HasOverlap G u e
    · simp only [hov, ↓reduceIte]
      rcases hov with ⟨i₁, i₂, hne, hdist⟩ | ⟨i, j, hdist⟩ | ⟨j₁, j₂, hne, hdist⟩
      · have hle : (1 : ℝ) ≤ T1 u :=
          ((by simp [d2, hdist] : (1 : ℝ) ≤ d2 (u i₁) (u i₂)).trans
            (Finset.single_le_sum (f := fun i₂' => d2 (u i₁) (u i₂')) (fun _ _ => hd2_nn _ _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))).trans
            (Finset.single_le_sum
              (f := fun i₁' => ∑ i₂' ∈ Finset.univ.filter (fun i₂' : Fin x => i₁' ≠ i₂'),
                d2 (u i₁') (u i₂'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => hd2_nn _ _) (Finset.mem_univ i₁))
        linarith
      · have hterm : (1 : ℝ) ≤ d2 (u i) (e j).1 + d2 (u i) (e j).2 := by
          rcases hdist with h | h <;> [linarith [hd2_nn (u i) (e j).2,
            show d2 (u i) (e j).1 = 1 by simp [d2, h]];
            linarith [hd2_nn (u i) (e j).1, show d2 (u i) (e j).2 = 1 by simp [d2, h]]]
        have hle : (1 : ℝ) ≤ T2 u e :=
          (hterm.trans (Finset.single_le_sum (f := fun j' => d2 (u i) (e j').1 + d2 (u i) (e j').2)
            (fun _ _ => add_nonneg (hd2_nn _ _) (hd2_nn _ _)) (Finset.mem_univ j))).trans
            (Finset.single_le_sum
              (f := fun i' => ∑ j' : Fin y, (d2 (u i') (e j').1 + d2 (u i') (e j').2))
              (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hd2_nn _ _) (hd2_nn _ _))
              (Finset.mem_univ i))
        linarith
      · have hterm : (1 : ℝ) ≤ eDist (e j₁) (e j₂) := by
          dsimp only [eDist]
          rcases hdist with h | h | h | h
          · linarith [show d2 (e j₁).1 (e j₂).1 = 1 by simp [d2, h],
              hd2_nn (e j₁).1 (e j₂).2, hd2_nn (e j₁).2 (e j₂).1, hd2_nn (e j₁).2 (e j₂).2]
          · linarith [show d2 (e j₁).1 (e j₂).2 = 1 by simp [d2, h],
              hd2_nn (e j₁).1 (e j₂).1, hd2_nn (e j₁).2 (e j₂).1, hd2_nn (e j₁).2 (e j₂).2]
          · linarith [show d2 (e j₁).2 (e j₂).1 = 1 by simp [d2, h],
              hd2_nn (e j₁).1 (e j₂).1, hd2_nn (e j₁).1 (e j₂).2, hd2_nn (e j₁).2 (e j₂).2]
          · linarith [show d2 (e j₁).2 (e j₂).2 = 1 by simp [d2, h],
              hd2_nn (e j₁).1 (e j₂).1, hd2_nn (e j₁).1 (e j₂).2, hd2_nn (e j₁).2 (e j₂).1]
        have hle : (1 : ℝ) ≤ T3 e :=
          (hterm.trans (Finset.single_le_sum (f := fun j₂' => eDist (e j₁) (e j₂'))
            (fun _ _ => heDist_nn _ _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))).trans
            (Finset.single_le_sum
              (f := fun j₁' => ∑ j₂' ∈ Finset.univ.filter (fun j₂' : Fin y => j₁' ≠ j₂'),
                eDist (e j₁') (e j₂'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => heDist_nn _ _) (Finset.mem_univ j₁))
        linarith
    · simp only [hov, ↓reduceIte]; linarith
  have hU_univ : (Finset.univ : Finset (Fin x → Fin n)) =
      Fintype.piFinset (fun _ : Fin x => (Finset.univ : Finset (Fin n))) := by ext u; simp
  have hS1 : ∑ u : Fin x → Fin n, ∑ _e ∈ Fintype.piFinset (fun _ : Fin y => E), T1 u ≤
      ((n : ℝ) ^ x * (#E : ℝ) ^ y) * ((x : ℝ) ^ 2 * B / (n : ℝ)) := by
    simp only [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
    have hsum1 : ∑ u : Fin x → Fin n, T1 u ≤ (n : ℝ) ^ x * ((x : ℝ) ^ 2 * B / (n : ℝ)) := by
      dsimp only [T1]; rw [Finset.sum_comm]
      have hforI1 : ∀ i₁ : Fin x, ∑ u : Fin x → Fin n,
            ∑ i₂ ∈ Finset.univ.filter (fun i₂ : Fin x => i₁ ≠ i₂), d2 (u i₁) (u i₂) ≤
          (x : ℝ) * ((n : ℝ) ^ x * (B / (n : ℝ))) := fun i₁ => by
        rw [Finset.sum_comm]
        have hforI2 : ∀ i₂ ∈ Finset.univ.filter (fun i₂ : Fin x => i₁ ≠ i₂),
            ∑ u : Fin x → Fin n, d2 (u i₁) (u i₂) ≤ (n : ℝ) ^ x * (B / (n : ℝ)) := fun i₂ hi₂ => by
          have hne : i₁ ≠ i₂ := (Finset.mem_filter.mp hi₂).2
          have hx2 : 2 ≤ x := by by_contra hlt; push Not at hlt; exact hne (Fin.ext (by omega))
          rw [hU_univ, sum_piFinset_pair_coord Finset.univ hne d2]
          simp only [Finset.card_univ, Fintype.card_fin]
          have hinner : ∑ a : Fin n, ∑ b : Fin n, d2 a b ≤ (n : ℝ) * B :=
            (Finset.sum_le_sum fun a _ => hd2_sum a).trans_eq (by simp)
          calc (n : ℝ) ^ (x - 2) * ∑ a : Fin n, ∑ b : Fin n, d2 a b
              ≤ (n : ℝ) ^ (x - 2) * ((n : ℝ) * B) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = (n : ℝ) ^ x * (B / (n : ℝ)) := by
                have hpow : (n : ℝ) ^ x = (n : ℝ) ^ (x - 2) * (n : ℝ) ^ 2 := by
                  rw [← pow_add, Nat.sub_add_cancel hx2]
                rw [hpow]; field_simp [hn_pos.ne']
        exact (Finset.sum_le_sum hforI2).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp))
      exact (Finset.sum_le_sum fun i₁ _ => hforI1 i₁).trans_eq (by simp; ring)
    exact (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (by ring)
  have hS2 : ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), T2 u e ≤
      ((n : ℝ) ^ x * (#E : ℝ) ^ y) * (2 * (x : ℝ) * (y : ℝ) * B / (n : ℝ)) := by
    rw [Finset.sum_comm]
    have hforE : ∀ e ∈ Fintype.piFinset (fun _ : Fin y => E),
        ∑ u : Fin x → Fin n, T2 u e ≤ (n : ℝ) ^ x * (2 * (x : ℝ) * (y : ℝ) * B / (n : ℝ)) :=
      fun e _ => by
        dsimp only [T2]; rw [Finset.sum_comm]
        have hforI : ∀ i : Fin x, ∑ u : Fin x → Fin n, ∑ j : Fin y,
              (d2 (u i) (e j).1 + d2 (u i) (e j).2) ≤
            (y : ℝ) * ((n : ℝ) ^ x * (2 * B / (n : ℝ))) := fun i => by
          have hx1 : 1 ≤ x := Nat.pos_of_lt_add_left (lt_of_lt_of_le i.isLt (by omega))
          rw [Finset.sum_comm]
          have hforJ : ∀ j : Fin y, ∑ u : Fin x → Fin n, (d2 (u i) (e j).1 + d2 (u i) (e j).2) ≤
              (n : ℝ) ^ x * (2 * B / (n : ℝ)) := fun j => by
            rw [hU_univ, sum_piFinset_coord Finset.univ i (fun a => d2 a (e j).1 + d2 a (e j).2)]
            simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib]
            have h1 : ∑ a : Fin n, d2 a (e j).1 ≤ B := by
              simp_rw [hd2_symm _ (e j).1]; exact hd2_sum (e j).1
            have h2 : ∑ a : Fin n, d2 a (e j).2 ≤ B := by
              simp_rw [hd2_symm _ (e j).2]; exact hd2_sum (e j).2
            calc (n : ℝ) ^ (x - 1) * ((∑ a : Fin n, d2 a (e j).1) + ∑ a : Fin n, d2 a (e j).2)
                ≤ (n : ℝ) ^ (x - 1) * (2 * B) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = (n : ℝ) ^ x * (2 * B / (n : ℝ)) := by
                  have hpow : (n : ℝ) ^ x = (n : ℝ) ^ (x - 1) * (n : ℝ) := by
                    rw [← pow_succ, Nat.sub_add_cancel hx1]
                  rw [hpow]; field_simp [hn_pos.ne']
          exact (Finset.sum_le_sum fun j _ => hforJ j).trans_eq (by simp)
        exact (Finset.sum_le_sum fun i _ => hforI i).trans_eq (by simp; ring)
    exact (Finset.sum_le_sum hforE).trans_eq (by
      simp [Finset.sum_const, Fintype.card_piFinset]; ring)
  have hS3 : ∑ _u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), T3 e ≤
      ((n : ℝ) ^ x * (#E : ℝ) ^ y) * (4 * (y : ℝ) ^ 2 * B / (n : ℝ)) := by
    have hEonly : ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), T3 e ≤
        (#E : ℝ) ^ y * (4 * (y : ℝ) ^ 2 * B / (n : ℝ)) := by
      dsimp only [T3]; rw [Finset.sum_comm]
      have hpairE : ∀ j₁ : Fin y, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
            ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin y => j₁ ≠ j₂), eDist (e j₁) (e j₂) ≤
          (y : ℝ) * ((#E : ℝ) ^ y * (4 * B / (n : ℝ))) := fun j₁ => by
        rw [Finset.sum_comm]
        have hforJ2 : ∀ j₂ ∈ Finset.univ.filter (fun j₂ : Fin y => j₁ ≠ j₂),
            ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), eDist (e j₁) (e j₂) ≤
              (#E : ℝ) ^ y * (4 * B / (n : ℝ)) := fun j₂ hj₂ => by
          have hne : j₁ ≠ j₂ := (Finset.mem_filter.mp hj₂).2
          have hy2 : 2 ≤ y := by by_contra hlt; push Not at hlt; exact hne (Fin.ext (by omega))
          rw [sum_piFinset_pair_coord E hne eDist]
          have hinnerE : ∀ p₁ ∈ E, ∑ p₂ ∈ E, eDist p₁ p₂ ≤ 4 * (d : ℝ) * B := fun p₁ _ => by
            simp only [eDist, Finset.sum_add_distrib]
            have ha1 := sum_dirEdgeFinset_fst hG (d2 p₁.1)
            have ha2 := sum_dirEdgeFinset_snd hG (d2 p₁.1)
            have ha3 := sum_dirEdgeFinset_fst hG (d2 p₁.2)
            have ha4 := sum_dirEdgeFinset_snd hG (d2 p₁.2)
            change (∑ p₂ ∈ dirEdgeFinset G, _) + (∑ p₂ ∈ dirEdgeFinset G, _) +
                (∑ p₂ ∈ dirEdgeFinset G, _) + (∑ p₂ ∈ dirEdgeFinset G, _) ≤ _
            rw [ha1, ha2, ha3, ha4]
            linarith [mul_le_mul_of_nonneg_left (hd2_sum p₁.1) hd_pos.le,
              mul_le_mul_of_nonneg_left (hd2_sum p₁.2) hd_pos.le]
          have hsumE : ∑ p₁ ∈ E, ∑ p₂ ∈ E, eDist p₁ p₂ ≤ (#E : ℝ) * (4 * (d : ℝ) * B) :=
            (Finset.sum_le_sum hinnerE).trans_eq (by simp)
          calc (#E : ℝ) ^ (y - 2) * ∑ p₁ ∈ E, ∑ p₂ ∈ E, eDist p₁ p₂
              ≤ (#E : ℝ) ^ (y - 2) * ((#E : ℝ) * (4 * (d : ℝ) * B)) :=
                mul_le_mul_of_nonneg_left hsumE (by positivity)
            _ = (#E : ℝ) ^ y * (4 * B / (n : ℝ)) := by
                have hpow : (#E : ℝ) ^ y = (#E : ℝ) ^ (y - 2) * (#E : ℝ) ^ 2 := by
                  rw [← pow_add, Nat.sub_add_cancel hy2]
                rw [hpow, sq, hEcard]; field_simp [hd_pos.ne', hn_pos.ne']
        exact (Finset.sum_le_sum hforJ2).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp))
      exact (Finset.sum_le_sum fun j₁ _ => hpairE j₁).trans_eq (by simp; ring)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Fintype.card_fun]
    exact (mul_le_mul_of_nonneg_left hEonly (by positivity)).trans_eq (by ring)
  have h1 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
    Finset.sum_le_sum fun e (_ : e ∈ Fintype.piFinset (fun _ : Fin y => E)) => hpt u e
  have hsplit : ∀ (A B C : (Fin x → Fin n) → (Fin y → Fin n × Fin n) → ℝ),
      (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), (A u e + B u e + C u e)) =
      (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), A u e) +
      (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), B u e) +
      (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), C u e) :=
    fun _ _ _ => by simp only [Finset.sum_add_distrib]
  rw [hsplit] at h1
  have hxyR : (x : ℝ) + (y : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hxy
  have hquad : (x : ℝ) ^ 2 + 2 * (x : ℝ) * (y : ℝ) + 4 * (y : ℝ) ^ 2 ≤ 4 * (K₀ : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((x : ℝ)), sq_nonneg ((y : ℝ)), sq_nonneg ((K₀ : ℝ) - (x : ℝ) - (y : ℝ))]
  rw [one_div, inv_mul_le_iff₀ hden_pos]
  calc ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
        (if HasOverlap G u e then (1 : ℝ) else 0)
      ≤ ((n : ℝ) ^ x * (#E : ℝ) ^ y) * ((x : ℝ) ^ 2 * B / (n : ℝ)) +
          ((n : ℝ) ^ x * (#E : ℝ) ^ y) * (2 * (x : ℝ) * (y : ℝ) * B / (n : ℝ)) +
          ((n : ℝ) ^ x * (#E : ℝ) ^ y) * (4 * (y : ℝ) ^ 2 * B / (n : ℝ)) := by linarith
    _ = ((n : ℝ) ^ x * (#E : ℝ) ^ y) * (B / (n : ℝ)) *
          ((x : ℝ) ^ 2 + 2 * (x : ℝ) * (y : ℝ) + 4 * (y : ℝ) ^ 2) := by ring
    _ ≤ ((n : ℝ) ^ x * (#E : ℝ) ^ y) * (B / (n : ℝ)) * (4 * (K₀ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hquad (by positivity)
    _ = ((n : ℝ) ^ x * (#E : ℝ) ^ y) * (4 * B * (K₀ : ℝ) ^ 2 / (n : ℝ)) := by ring

private lemma missingNeighbor_eq_of_singleton {x y n : ℕ} {G : SimpleGraph (Fin n)}
    {u : Fin x → Fin n} {e : Fin y → Fin n × Fin n} {v w : Fin n}
    (hs : missingNeighbors G u e v = {w}) :
    missingNeighbor G u e v = w := by
  classical
  have hne : (missingNeighbors G u e v).Nonempty := by rw [hs]; exact Finset.singleton_nonempty w
  simp only [missingNeighbor, hne, ↓reduceDIte]
  exact Finset.mem_singleton.mp (hs ▸ hne.choose_spec)

/-- **Structural characterization of the cavity set outside `𝒪_{x,y}` (Appendix A.3, Step 2)**:
on a `d`-regular graph `G`, when `e` consists of directed edges of `G` and `¬ HasOverlap G u e`:
1. every cavity vertex `c ∈ 𝒞(G)` has a unique missing `G`-neighbor `c'`;
2. `|𝒞(G)| = d x + 2 y`;
3. if `1 ≤ x + y` and `1 ≤ d`, then `𝒞(G)` is nonempty;
4. for every `f : Fin n → Fin n → ℝ`, the sum of `f c c'` over `c ∈ 𝒞(G)` equals the sum over
   incoming edges `v → u_i` of deleted vertices plus both orientations of deleted edges `e_j`. -/
theorem cavitySet_structure_of_not_overlap {d n x y : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))
    {u : Fin x → Fin n} {e : Fin y → Fin n × Fin n}
    (he : e ∈ Fintype.piFinset (fun _ : Fin y => dirEdgeFinset G))
    (hno : ¬ HasOverlap G u e) :
    (∀ c ∈ cavitySet G u e, #(missingNeighbors G u e c) = 1) ∧
    #(cavitySet G u e) = d * x + 2 * y ∧
    (1 ≤ d → 1 ≤ x + y → (cavitySet G u e).Nonempty) ∧
    (∀ f : Fin n → Fin n → ℝ,
      ∑ c ∈ cavitySet G u e, f c (missingNeighbor G u e c) =
        (∑ i : Fin x, ∑ v ∈ adjFinset G (u i), f v (u i)) +
          ∑ j : Fin y, (f (e j).1 (e j).2 + f (e j).2 (e j).1)) := by
  classical
  have hno_uu : ∀ i₁ i₂ : Fin x, i₁ ≠ i₂ → ¬ GraphDistLe2 G (u i₁) (u i₂) := fun i₁ i₂ hne hd =>
    hno (Or.inl ⟨i₁, i₂, hne, hd⟩)
  have hno_ue1 : ∀ (i : Fin x) (j : Fin y), ¬ GraphDistLe2 G (u i) (e j).1 := fun i j hd =>
    hno (Or.inr (Or.inl ⟨i, j, Or.inl hd⟩))
  have hno_ue2 : ∀ (i : Fin x) (j : Fin y), ¬ GraphDistLe2 G (u i) (e j).2 := fun i j hd =>
    hno (Or.inr (Or.inl ⟨i, j, Or.inr hd⟩))
  have hno_ee : ∀ j₁ j₂ : Fin y, j₁ ≠ j₂ →
      ¬ GraphDistLe2 G (e j₁).1 (e j₂).1 ∧ ¬ GraphDistLe2 G (e j₁).1 (e j₂).2 ∧
      ¬ GraphDistLe2 G (e j₁).2 (e j₂).1 ∧ ¬ GraphDistLe2 G (e j₁).2 (e j₂).2 := fun j₁ j₂ hne =>
    ⟨fun h => hno (Or.inr (Or.inr ⟨j₁, j₂, hne, Or.inl h⟩)),
     fun h => hno (Or.inr (Or.inr ⟨j₁, j₂, hne, Or.inr (Or.inl h)⟩)),
     fun h => hno (Or.inr (Or.inr ⟨j₁, j₂, hne, Or.inr (Or.inr (Or.inl h))⟩)),
     fun h => hno (Or.inr (Or.inr ⟨j₁, j₂, hne, Or.inr (Or.inr (Or.inr h))⟩))⟩
  have hadj_e : ∀ j : Fin y, G.Adj (e j).1 (e j).2 := fun j => by
    have hj := (Fintype.mem_piFinset.mp he) j
    exact (Finset.mem_filter.mp hj).2
  have hne_e : ∀ j : Fin y, (e j).1 ≠ (e j).2 := fun j => G.ne_of_adj (hadj_e j)
  -- Missing neighbors for each v ∈ N_G(u i)
  have hmiss_u : ∀ (i : Fin x) (v : Fin n), v ∈ adjFinset G (u i) →
      v ∉ delVerts u ∧ missingNeighbors G u e v = {u i} := by
    intro i v hv
    have huv : G.Adj (u i) v := (Finset.mem_filter.mp hv).2
    have hvu : G.Adj v (u i) := (G.adj_comm _ _).mp huv
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i', _, hi'⟩
      by_cases heq : i = i'
      · exact G.ne_of_adj huv (by rw [heq, hi'])
      · exact hno_uu i i' heq (Or.inr (Or.inl (hi'.symm ▸ huv)))
    · ext w
      simp only [missingNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hvw, hw | hsw⟩
        · rcases Finset.mem_image.mp hw with ⟨i', _, rfl⟩
          by_contra hne
          have hii' : i ≠ i' := fun h => hne (by rw [h])
          exact hno_uu i i' hii' (Or.inr (Or.inr ⟨v, huv, hvw⟩))
        · rcases Finset.mem_image.mp hsw with ⟨j, _, hj⟩
          rcases Sym2.eq_iff.mp hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact False.elim (hno_ue1 i j (Or.inr (Or.inl huv)))
          · exact False.elim (hno_ue2 i j (Or.inr (Or.inl huv)))
      · rintro rfl
        exact ⟨hvu, Or.inl (Finset.mem_image_of_mem u (Finset.mem_univ i))⟩
  -- Missing neighbors for (e j).1 and (e j).2
  have hmiss_e1 : ∀ j : Fin y,
      (e j).1 ∉ delVerts u ∧ missingNeighbors G u e (e j).1 = {(e j).2} := by
    intro j
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hno_ue1 i j (Or.inl hi)
    · ext w
      simp only [missingNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hvw, hw | hsw⟩
        · rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
          exact False.elim (hno_ue1 i j (Or.inr (Or.inl ((G.adj_comm _ _).mp hvw))))
        · rcases Finset.mem_image.mp hsw with ⟨j', _, hj'⟩
          rcases Sym2.eq_iff.mp hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hjj' : j = j'
            · subst hjj'; exact h2.symm
            · exact False.elim ((hno_ee j j' hjj').1 (Or.inl h1.symm))
          · by_cases hjj' : j = j'
            · subst hjj'; exact False.elim (hne_e j h2.symm)
            · exact False.elim ((hno_ee j j' hjj').2.1 (Or.inl h2.symm))
      · rintro rfl
        exact ⟨hadj_e j, Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  have hmiss_e2 : ∀ j : Fin y,
      (e j).2 ∉ delVerts u ∧ missingNeighbors G u e (e j).2 = {(e j).1} := by
    intro j
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hno_ue2 i j (Or.inl hi)
    · ext w
      simp only [missingNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hvw, hw | hsw⟩
        · rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
          exact False.elim (hno_ue2 i j (Or.inr (Or.inl ((G.adj_comm _ _).mp hvw))))
        · rcases Finset.mem_image.mp hsw with ⟨j', _, hj'⟩
          rcases Sym2.eq_iff.mp hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hjj' : j = j'
            · subst hjj'; exact False.elim (hne_e j h1)
            · exact False.elim ((hno_ee j j' hjj').2.2.1 (Or.inl h1.symm))
          · by_cases hjj' : j = j'
            · subst hjj'; exact h1.symm
            · exact False.elim ((hno_ee j j' hjj').2.2.2 (Or.inl h2.symm))
      · rintro rfl
        exact ⟨(G.adj_comm _ _).mp (hadj_e j),
          Or.inr (by rw [Sym2.eq_swap]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  -- Decompose cavitySet as disjoint union of U-neighbors and E-endpoints
  let SU : Finset (Fin n) := Finset.univ.biUnion fun i : Fin x => adjFinset G (u i)
  let SE : Finset (Fin n) := Finset.univ.biUnion fun j : Fin y => {(e j).1, (e j).2}
  have hdisj_SU : ((Finset.univ : Finset (Fin x)) : Set (Fin x)).PairwiseDisjoint
      (fun i => adjFinset G (u i)) :=
    fun i₁ _ i₂ _ hne => Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
      hno_uu i₁ i₂ hne (Or.inr (Or.inr ⟨v, (Finset.mem_filter.mp hv₁).2,
        (G.adj_comm _ _).mp (Finset.mem_filter.mp hv₂).2⟩))
  have hdisj_SE : ((Finset.univ : Finset (Fin y)) : Set (Fin y)).PairwiseDisjoint
      (fun j => ({(e j).1, (e j).2} : Finset (Fin n))) :=
    fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
      · exact (hno_ee j₁ j₂ hne).1 (Or.inl h)
      · exact (hno_ee j₁ j₂ hne).2.1 (Or.inl h)
      · exact (hno_ee j₁ j₂ hne).2.2.1 (Or.inl h)
      · exact (hno_ee j₁ j₂ hne).2.2.2 (Or.inl h)
  have hdisj_UE : Disjoint SU SE := Finset.disjoint_left.mpr fun v hvU hvE => by
    rcases Finset.mem_biUnion.mp hvU with ⟨i, _, hvi⟩
    rcases Finset.mem_biUnion.mp hvE with ⟨j, _, hvj⟩
    have huv : G.Adj (u i) v := (Finset.mem_filter.mp hvi).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvj
    rcases hvj with rfl | rfl
    · exact hno_ue1 i j (Or.inr (Or.inl huv))
    · exact hno_ue2 i j (Or.inr (Or.inl huv))
  have hC_eq : cavitySet G u e = SU ∪ SE := by
    ext v
    simp only [cavitySet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      SU, SE, Finset.mem_biUnion, adjFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨w, hw⟩⟩
      rcases Finset.mem_filter.mp hw with ⟨_, hvw, hwu | hswe⟩
      · rcases Finset.mem_image.mp hwu with ⟨i, _, rfl⟩
        exact Or.inl ⟨i, (G.adj_comm _ _).mp hvw⟩
      · rcases Finset.mem_image.mp hswe with ⟨j, _, hj⟩
        rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inr ⟨j, Or.inl h1.symm⟩
        · exact Or.inr ⟨j, Or.inr h2.symm⟩
    · rintro (⟨i, hvi⟩ | ⟨j, rfl | rfl⟩)
      · obtain ⟨hnot, hs⟩ := hmiss_u i v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
        exact ⟨hnot, by rw [hs]; exact Finset.singleton_nonempty _⟩
      · obtain ⟨hnot, hs⟩ := hmiss_e1 j
        exact ⟨hnot, by rw [hs]; exact Finset.singleton_nonempty _⟩
      · obtain ⟨hnot, hs⟩ := hmiss_e2 j
        exact ⟨hnot, by rw [hs]; exact Finset.singleton_nonempty _⟩
  have hcardC : #(cavitySet G u e) = d * x + 2 * y := by
    rw [hC_eq, Finset.card_union_of_disjoint hdisj_UE,
      Finset.card_biUnion hdisj_SU, Finset.card_biUnion hdisj_SE]
    simp only [card_adjFinset_of_mem_prescribedDegreeSet hG, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have hcardE : ∑ j : Fin y, #({(e j).1, (e j).2} : Finset (Fin n)) = 2 * y := by
      simp [Finset.card_pair (hne_e _), mul_comm]
    rw [hcardE, mul_comm x d]
  refine ⟨?_, hcardC, fun hd1 hxy1 => Finset.card_pos.mp (by rw [hcardC]; nlinarith), fun f => ?_⟩
  · intro c hc
    rw [hC_eq] at hc
    rcases Finset.mem_union.mp hc with hcU | hcE
    · rcases Finset.mem_biUnion.mp hcU with ⟨i, _, hci⟩
      rw [(hmiss_u i c hci).2, Finset.card_singleton]
    · rcases Finset.mem_biUnion.mp hcE with ⟨j, _, hcj⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcj
      rcases hcj with rfl | rfl
      · rw [(hmiss_e1 j).2, Finset.card_singleton]
      · rw [(hmiss_e2 j).2, Finset.card_singleton]
  · rw [hC_eq, Finset.sum_union hdisj_UE, Finset.sum_biUnion hdisj_SU,
      Finset.sum_biUnion hdisj_SE]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v hv => by
        rw [missingNeighbor_eq_of_singleton (hmiss_u i v hv).2]
    · exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_pair (hne_e j), missingNeighbor_eq_of_singleton (hmiss_e1 j).2,
          missingNeighbor_eq_of_singleton (hmiss_e2 j).2]

/-- **Step 2 of Lemma 4.12 (Eq. 30 / Appendix A.3, pointwise graph transfer)**: on any `d`-regular
graph `G` on `Fin n` (`d ≥ 2`, `n ≥ 1`), for fixed `x + y ≤ K₀`, the state-weighted cavity-boundary
message average outside `𝒪_{x,y}` is bounded by `d K₀` times `pottsCPDirEdgeMsgAvg`. -/
theorem step2_potts_cavity_boundary_message_avg {d q n L x y K₀ : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d))
    (D : PottsBetheStateDecomp q n L) {β : ℝ} (hβ0 : 0 ≤ β) (hxy : x + y ≤ K₀) :
    open scoped Classical in
    (1 / (((n : ℝ) ^ x) * ((#(dirEdgeFinset G) : ℝ) ^ y))) *
      ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => dirEdgeFinset G),
        (if ¬ HasOverlap G u e then
          ∑ h : Fin D.numStates, D.stateMass (gibbsProb (pottsKernel d q) G β) h.succ *
            ∑ c ∈ cavitySet G u e,
              ∑ s : Fin q, |(D.cavityMsg h c (missingNeighbor G u e c)).1 s - 1 / (q : ℝ)|
        else 0) ≤
      ((d : ℝ) * (K₀ : ℝ)) * pottsCPDirEdgeMsgAvg d G D β := by
  classical
  set E := dirEdgeFinset G
  set μ := gibbsProb (pottsKernel d q) G β
  have hμ0 := gibbsProb_nonneg (pottsKernel d q) G β
    (normConfigWeight_potts_re_nonneg d hq G hβ0)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEcard : (#E : ℝ) = (d : ℝ) * (n : ℝ) := by
    exact_mod_cast card_dirEdgeFinset_of_mem_prescribedDegreeSet hG
  have hEpos : (0 : ℝ) < (#E : ℝ) := by rw [hEcard]; positivity
  have hden_pos : 0 < ((n : ℝ) ^ x) * ((#E : ℝ) ^ y) := by positivity
  -- Directed-edge averaging identity for any nonnegative f : Fin n → Fin n → ℝ
  have havg_f : ∀ f : Fin n → Fin n → ℝ, (∀ a b, 0 ≤ f a b) →
      (1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) *
        ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
          (if ¬ HasOverlap G u e then ∑ c ∈ cavitySet G u e, f c (missingNeighbor G u e c)
            else 0) ≤
      ((d : ℝ) * (K₀ : ℝ)) * ((1 / (#E : ℝ)) * ∑ p ∈ E, f p.1 p.2) := by
    intro f hf0
    have hpt : ∀ (u : Fin x → Fin n), ∀ e ∈ Fintype.piFinset (fun _ : Fin y => E),
        (if ¬ HasOverlap G u e then ∑ c ∈ cavitySet G u e, f c (missingNeighbor G u e c) else 0) ≤
        (∑ i : Fin x, ∑ v ∈ adjFinset G (u i), f v (u i)) +
          ∑ j : Fin y, (f (e j).1 (e j).2 + f (e j).2 (e j).1) := by
      intro u e he
      by_cases hov : HasOverlap G u e
      · simp only [hov, not_true_eq_false, ↓reduceIte]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf0 _ _)
          (Finset.sum_nonneg fun _ _ => add_nonneg (hf0 _ _) (hf0 _ _))
      · simp only [hov, not_false_eq_true, ↓reduceIte]
        exact (cavitySet_structure_of_not_overlap hG he hov).2.2.2 f |>.le
    have hU_univ : (Finset.univ : Finset (Fin x → Fin n)) =
        Fintype.piFinset (fun _ : Fin x => (Finset.univ : Finset (Fin n))) := by ext u; simp
    have hsumU : ∑ u : Fin x → Fin n, ∑ _e ∈ Fintype.piFinset (fun _ : Fin y => E),
        (∑ i : Fin x, ∑ v ∈ adjFinset G (u i), f v (u i)) =
        ((n : ℝ) ^ x * (#E : ℝ) ^ y) * ((d : ℝ) * (x : ℝ)) *
          ((1 / (#E : ℝ)) * ∑ p ∈ E, f p.1 p.2) := by
      simp only [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoord : ∀ i : Fin x, ∑ u : Fin x → Fin n, ∑ v ∈ adjFinset G (u i), f v (u i) =
          (n : ℝ) ^ (x - 1) * ∑ p ∈ E, f p.1 p.2 := fun i => by
        rw [hU_univ, sum_piFinset_coord Finset.univ i (fun w => ∑ v ∈ adjFinset G w, f v w)]
        simp only [Finset.card_univ, Fintype.card_fin]
        congr 1; rw [← sum_dirEdgeFinset_swap G f, sum_dirEdgeFinset_eq G (fun a b => f b a)]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      cases x with
      | zero => simp
      | succ m =>
          simp only [Nat.add_sub_cancel, pow_succ, hEcard]
          field_simp [hd_pos.ne', hn_pos.ne']
    have hsumE : ∑ _u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
        (∑ j : Fin y, (f (e j).1 (e j).2 + f (e j).2 (e j).1)) =
        ((n : ℝ) ^ x * (#E : ℝ) ^ y) * (2 * (y : ℝ)) *
          ((1 / (#E : ℝ)) * ∑ p ∈ E, f p.1 p.2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Fintype.card_fun]
      rw [Finset.sum_comm]
      have hcoord : ∀ j : Fin y, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
            (f (e j).1 (e j).2 + f (e j).2 (e j).1) =
          (#E : ℝ) ^ (y - 1) * (2 * ∑ p ∈ E, f p.1 p.2) := fun j => by
        rw [sum_piFinset_coord E j (fun p => f p.1 p.2 + f p.2 p.1)]
        congr 1; rw [Finset.sum_add_distrib, sum_dirEdgeFinset_swap G f, two_mul]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      cases y with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hEpos.ne']
    have h1 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_le_sum fun e he => hpt u e he
    have hsplit2 : ∀ (A B : (Fin x → Fin n) → (Fin y → Fin n × Fin n) → ℝ),
        (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), (A u e + B u e)) =
        (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), A u e) +
        (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), B u e) :=
      fun _ _ => by simp only [Finset.sum_add_distrib]
    rw [hsplit2, hsumU, hsumE] at h1
    have hcoeff : (d : ℝ) * (x : ℝ) + 2 * (y : ℝ) ≤ (d : ℝ) * (K₀ : ℝ) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hxyR : (x : ℝ) + (y : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hxy
      nlinarith
    have havg_nn : 0 ≤ (1 / (#E : ℝ)) * ∑ p ∈ E, f p.1 p.2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => hf0 p.1 p.2)
    rw [one_div, inv_mul_le_iff₀ hden_pos]
    calc ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E), _
        ≤ ((n : ℝ) ^ x * (#E : ℝ) ^ y) * ((d : ℝ) * (x : ℝ) + 2 * (y : ℝ)) *
            ((1 / (#E : ℝ)) * ∑ p ∈ E, f p.1 p.2) := by linarith
      _ ≤ ((n : ℝ) ^ x * (#E : ℝ) ^ y) * ((d : ℝ) * (K₀ : ℝ)) *
            ((1 / (#E : ℝ)) * ∑ p ∈ E, f p.1 p.2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hden_pos.le) havg_nn
      _ = _ := by ring
  let msgErr : Fin D.numStates → Fin n → Fin n → ℝ := fun h a b =>
    ∑ s : Fin q, |(D.cavityMsg h a b).1 s - 1 / (q : ℝ)|
  have hswap : ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
        (if ¬ HasOverlap G u e then ∑ h : Fin D.numStates, D.stateMass μ h.succ *
            ∑ c ∈ cavitySet G u e, msgErr h c (missingNeighbor G u e c) else 0) =
      ∑ h : Fin D.numStates, D.stateMass μ h.succ *
        (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
          if ¬ HasOverlap G u e then ∑ c ∈ cavitySet G u e, msgErr h c (missingNeighbor G u e c)
          else 0) := by
    have hite : ∀ (u : Fin x → Fin n) (e : Fin y → Fin n × Fin n),
        (if ¬ HasOverlap G u e then ∑ h : Fin D.numStates, D.stateMass μ h.succ *
            ∑ c ∈ cavitySet G u e, msgErr h c (missingNeighbor G u e c) else 0) =
        ∑ h : Fin D.numStates, D.stateMass μ h.succ *
          (if ¬ HasOverlap G u e then ∑ c ∈ cavitySet G u e, msgErr h c (missingNeighbor G u e c)
          else 0) := fun u e => by by_cases h : HasOverlap G u e <;> simp [h]
    simp_rw [hite]
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => by simp_rw [← Finset.mul_sum]
  change (1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) *
    (∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
      if ¬ HasOverlap G u e then ∑ h : Fin D.numStates, D.stateMass μ h.succ *
        ∑ c ∈ cavitySet G u e, msgErr h c (missingNeighbor G u e c) else 0) ≤ _
  rw [hswap, Finset.mul_sum]
  calc ∑ h : Fin D.numStates, (1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) *
        (D.stateMass μ h.succ * ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
          if ¬ HasOverlap G u e then ∑ c ∈ cavitySet G u e, msgErr h c (missingNeighbor G u e c)
          else 0)
      = ∑ h : Fin D.numStates, D.stateMass μ h.succ * ((1 / (((n : ℝ) ^ x) * ((#E : ℝ) ^ y))) *
          ∑ u : Fin x → Fin n, ∑ e ∈ Fintype.piFinset (fun _ : Fin y => E),
            if ¬ HasOverlap G u e then ∑ c ∈ cavitySet G u e, msgErr h c (missingNeighbor G u e c)
            else 0) := Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ h : Fin D.numStates, D.stateMass μ h.succ *
          (((d : ℝ) * (K₀ : ℝ)) * ((1 / (#E : ℝ)) * ∑ p ∈ E, msgErr h p.1 p.2)) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
          (havg_f (msgErr h) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
          (stateMass_nonneg D hμ0 h.succ)
    _ = ((d : ℝ) * (K₀ : ℝ)) * pottsCPDirEdgeMsgAvg d G D β := by
        dsimp only [pottsCPDirEdgeMsgAvg, msgErr, μ, E]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

end Step2CavityTransfer

end Papers.arxiv_2610_40510
