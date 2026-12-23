module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.AuxiliaryCore
import Mathlib.Data.Finset.Max

/-!
# DAG trimming

Lemma 8.7 is proved for an arbitrary directed relation on a finite vertex set.
Acyclicity is expressed by the existence of a source in every nonempty induced subgraph.
The final specialization uses the forcing graph of Definition 8.3.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

namespace DAG

variable {α : Type*} {R : α → α → Prop}
  {V A B K : Finset α} {u v : α} {t d M : ℕ}

open scoped Classical in
/-- The sources of an induced subgraph. -/
noncomputable def src (R : α → α → Prop) (V : Finset α) : Finset α :=
  V.filter fun v => ∀ u ∈ V, ¬ R u v

open scoped Classical in
theorem mem_src : v ∈ src R V ↔ v ∈ V ∧ ∀ u ∈ V, ¬ R u v := mem_filter

open scoped Classical in
/-- Outgoing neighbors within the induced graph. -/
noncomputable def out (R : α → α → Prop) (V : Finset α) (v : α) : Finset α :=
  V.filter (R v)

open scoped Classical in
theorem mem_out : u ∈ out R V v ↔ u ∈ V ∧ R v u := mem_filter

/-- A finite directed graph is acyclic if every nonempty induced subgraph has a source. -/
def Acyclic (R : α → α → Prop) (V : Finset α) : Prop :=
  ∀ A ⊆ V, A.Nonempty → (src R A).Nonempty

/-- Outgoing-closed subsets of an induced graph. -/
def Closed (R : α → α → Prop) (V A : Finset α) : Prop :=
  A ⊆ V ∧ ∀ u ∈ A, ∀ v ∈ V, R u v → v ∈ A

open scoped Classical in
/-- Union of the descendant sets of a family of vertices within `V`. -/
noncomputable def descendants (R : α → α → Prop) (V K : Finset α) : Finset α :=
  V.filter fun v => ∀ A, Closed R V A → K ⊆ A → v ∈ A

open scoped Classical in
theorem mem_desc : v ∈ descendants R V K ↔
    v ∈ V ∧ ∀ A, Closed R V A → K ⊆ A → v ∈ A := mem_filter

private theorem desc_closed : Closed R V (descendants R V K) := by
  refine ⟨fun _ hv => (mem_desc.mp hv).1, fun u hu v hv h => ?_⟩
  exact mem_desc.mpr ⟨hv, fun A hA hK => hA.2 _ ((mem_desc.mp hu).2 A hA hK) _ hv h⟩

private theorem subset_desc (h : K ⊆ V) : K ⊆ descendants R V K :=
  fun _ hv => mem_desc.mpr ⟨h hv, fun _ _ hK => hK hv⟩

private theorem desc_le (h : Closed R V A) (hs : K ⊆ A) : descendants R V K ⊆ A :=
  fun _ hv => (mem_desc.mp hv).2 _ h hs

private theorem Closed.erase_source [DecidableEq α] (h : Closed R V A) (hv : v ∈ src R A) :
    Closed R V (A.erase v) := by
  refine ⟨(erase_subset _ _).trans h.1, ?_⟩
  intro a ha b hb hr
  have ha' := (mem_erase.mp ha).2
  exact mem_erase.mpr ⟨fun he => (mem_src.mp hv).2 a ha' (he ▸ hr), h.2 a ha' b hb hr⟩

private theorem src_desc (hk : K ⊆ V) : src R (descendants R V K) ⊆ K := by
  classical
  intro v hv
  by_contra hvK
  apply notMem_erase v (descendants R V K)
  refine (mem_desc.mp (mem_src.mp hv).1).2 _ (desc_closed.erase_source hv) ?_
  intro u hu
  exact mem_erase.mpr ⟨fun he => hvK (he ▸ hu), subset_desc hk hu⟩

private theorem Closed.residual [DecidableEq α] (h : Closed R V A) : src R (V \ A) ⊆ src R V := by
  intro v hv
  obtain ⟨hm, hs⟩ := mem_src.mp hv
  obtain ⟨hvV, hvA⟩ := mem_sdiff.mp hm
  refine mem_src.mpr ⟨hvV, fun u hu hr => ?_⟩
  by_cases ha : u ∈ A
  · exact hvA (h.2 _ ha _ hvV hr)
  exact hs u (mem_sdiff.mpr ⟨hu, ha⟩) hr

/-- Every vertex of a finite DAG is reachable from a source. -/
private theorem desc_src (hdag : Acyclic R V) : descendants R V (src R V) = V := by
  classical
  refine Subset.antisymm desc_closed.1 ?_
  intro v hv
  by_contra hn
  have hne : (V \ descendants R V (src R V)).Nonempty := ⟨v, mem_sdiff.mpr ⟨hv, hn⟩⟩
  obtain ⟨w, hw⟩ := hdag _ sdiff_subset hne
  exact (mem_sdiff.mp (mem_src.mp hw).1).2
    (subset_desc (fun _ hu => (mem_src.mp hu).1) (desc_closed.residual hw))

private theorem Closed.union [DecidableEq α] (ha : Closed R V A) (hb : Closed R V B) :
    Closed R V (A ∪ B) := by
  refine ⟨union_subset ha.1 hb.1, fun u hu v hv hr => ?_⟩
  rcases mem_union.mp hu with h | h
  · exact mem_union_left _ (ha.2 u h v hv hr)
  · exact mem_union_right _ (hb.2 u h v hv hr)

/-- Add one small descendant set at a time and stop once the union first reaches `t`. -/
private theorem small_union (ht : 0 < t) (hk : K ⊆ V)
    (hsmall : ∀ v ∈ K, (descendants R V {v}).card < t)
    (hlarge : t ≤ (descendants R V K).card) :
    ∃ A, Closed R V A ∧ t ≤ A.card ∧ A.card < 2 * t ∧ (src R A).card ≤ K.card := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    have hempty : Closed R V ∅ := ⟨empty_subset _, by simp⟩
    have hle := hlarge.trans (card_le_card (desc_le hempty (empty_subset _)))
    simp at hle
    omega
  | @insert v K hv ih =>
    have hk' : K ⊆ V := (insert_subset_iff.mp hk).2
    by_cases h : t ≤ (descendants R V K).card
    · obtain ⟨A, ha, hlo, hhi, hs⟩ :=
        ih hk' (fun w hw => hsmall w (mem_insert_of_mem hw)) h
      exact ⟨A, ha, hlo, hhi, hs.trans (card_le_card (subset_insert _ _))⟩
    · refine ⟨_, desc_closed, hlarge, ?_, card_le_card (src_desc hk)⟩
      have hm : insert v K ⊆ descendants R V {v} ∪ descendants R V K := by
        refine insert_subset ?_ ((subset_desc hk').trans subset_union_right)
        exact mem_union_left _ (subset_desc (singleton_subset_iff.mpr (insert_subset_iff.mp hk).1)
          (mem_singleton_self _))
      have hle := (card_le_card (desc_le (desc_closed.union desc_closed) hm)).trans
        (card_union_le _ _)
      have ht' := hsmall v (mem_insert_self _ _)
      omega

private theorem desc_source (hdag : Acyclic R V) (hv : v ∈ V) :
    v ∈ src R (descendants R V {v}) := by
  have h := singleton_subset_iff.mpr hv
  obtain ⟨w, hw⟩ := hdag _ desc_closed.1
    (show (descendants R V {v}).Nonempty from ⟨v, subset_desc h (mem_singleton_self v)⟩)
  exact mem_singleton.mp (src_desc h hw) ▸ hw

/-- A child has strictly fewer descendants. The parent is a source among its own
descendants, so deletion of the parent leaves a closed set containing the child. -/
private theorem desc_card_lt (hdag : Acyclic R V) (hu : u ∈ V) (hv : v ∈ out R V u) :
    (descendants R V {v}).card < (descendants R V {u}).card := by
  classical
  have hs := desc_source hdag hu
  obtain ⟨hu', hsrc⟩ := mem_src.mp hs
  obtain ⟨hv', hr⟩ := mem_out.mp hv
  have hne : v ≠ u := fun he => hsrc u hu' (he ▸ hr)
  have hmem : v ∈ (descendants R V {u}).erase u :=
    mem_erase.mpr ⟨hne, desc_closed.2 u hu' v hv' hr⟩
  exact lt_of_le_of_lt (card_le_card
    (desc_le (desc_closed.erase_source hs) (singleton_subset_iff.mpr hmem)))
    (card_erase_lt_of_mem hu')

/-- Descendants other than the root belong to a child subtree. -/
private theorem desc_card_le (hu : u ∈ V) :
    (descendants R V {u}).card ≤ (descendants R V (out R V u)).card + 1 := by
  classical
  have hc : Closed R V (insert u (descendants R V (out R V u))) := by
    refine ⟨insert_subset hu desc_closed.1, fun a ha b hb hr => mem_insert_of_mem ?_⟩
    rcases mem_insert.mp ha with h | h
    · subst a
      exact subset_desc (fun _ hw => (mem_out.mp hw).1) (mem_out.mpr ⟨hb, hr⟩)
    · exact desc_closed.2 a h b hb hr
  exact (card_le_card (desc_le hc (singleton_subset_iff.mpr (mem_insert_self _ _)))).trans
    (card_insert_le _ _)

/-- A single trimming step from the proof of Lemma 8.7. If no vertex has `t`
descendants, accumulate contributions from the sources. Otherwise minimize the
number of descendants over vertices with at least `t` and use its children. -/
theorem single_step (hdag : Acyclic R V) (hd : ∀ v ∈ V, (out R V v).card ≤ d)
    (ht : 0 < t) (htV : t ≤ V.card) :
    ∃ A, Closed R V A ∧ t ≤ A.card ∧ A.card < 2 * t ∧
      (src R A).card ≤ max (src R V).card d := by
  classical
  let D := fun v => (descendants R V {v}).card
  let large := V.filter fun v => t ≤ D v
  by_cases hlarge : large.Nonempty
  · obtain ⟨u, hu, hmin⟩ := large.exists_min_image D hlarge
    obtain ⟨huV, hut⟩ := mem_filter.mp hu
    by_cases he : D u = t
    · refine ⟨descendants R V {u}, desc_closed, hut, ?_, ?_⟩
      · change D u < 2 * t
        omega
      · have hpos := card_pos.mpr (hdag V (Subset.refl _) (card_pos.mp (ht.trans_le htV)))
        have hs := card_le_card (src_desc (R := R) (singleton_subset_iff.mpr huV))
        rw [card_singleton] at hs
        exact hs.trans (le_trans hpos (le_max_left _ _))
    · have hsmall (v : α) (hv : v ∈ out R V u) : D v < t := by
        by_contra! hn
        exact (desc_card_lt hdag huV hv).not_ge
          (hmin v (mem_filter.mpr ⟨(mem_out.mp hv).1, hn⟩))
      have hle : D u ≤ (descendants R V (out R V u)).card + 1 := desc_card_le huV
      obtain ⟨A, ha, hlo, hhi, hs⟩ := small_union ht
        (fun _ hw => (mem_out.mp hw).1) hsmall (by omega)
      exact ⟨A, ha, hlo, hhi, hs.trans ((hd u huV).trans (le_max_right _ _))⟩
  · have hsmall (v : α) (hv : v ∈ src R V) : D v < t := by
      by_contra! hn
      exact hlarge ⟨v, mem_filter.mpr ⟨(mem_src.mp hv).1, hn⟩⟩
    obtain ⟨A, ha, hlo, hhi, hs⟩ := small_union ht
      (fun _ hw => (mem_src.mp hw).1) hsmall (by rw [desc_src hdag]; exact htV)
    exact ⟨A, ha, hlo, hhi, hs.trans (le_max_left _ _)⟩

private theorem Closed.extend [DecidableEq α] (ha : Closed R V A) (hb : Closed R (V \ A) B) :
    Closed R V (A ∪ B) := by
  refine ⟨union_subset ha.1 (hb.1.trans sdiff_subset), fun u hu v hv h => ?_⟩
  rcases mem_union.mp hu with hu' | hu'
  · exact mem_union_left _ (ha.2 _ hu' _ hv h)
  by_cases hm : v ∈ A
  · exact mem_union_left _ hm
  exact mem_union_right _ (hb.2 _ hu' _ (mem_sdiff.mpr ⟨hv, hm⟩) h)

private theorem src_union_le [DecidableEq α] :
    (src R (A ∪ B)).card ≤ (src R A).card + (src R B).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro v hv
  obtain ⟨hm, hs⟩ := mem_src.mp hv
  rcases mem_union.mp hm with ha | hb
  · exact mem_union_left _ (mem_src.mpr ⟨ha, fun u hu => hs u (mem_union_left _ hu)⟩)
  · exact mem_union_right _ (mem_src.mpr ⟨hb, fun u hu => hs u (mem_union_right _ hu)⟩)

/-- Lemma 8.7 for any number of rounds. At each round the unfilled part at least
halves. The additive lower bound is equivalent to the floored bound in the paper. -/
theorem trimming (hdag : Acyclic R V) (hd : ∀ v ∈ V, (out R V v).card ≤ d)
    (hM : M ≤ V.card) (L : ℕ) :
    ∃ A, Closed R V A ∧ A.card ≤ M ∧ M ≤ A.card + M / 2 ^ L ∧
      (src R A).card ≤ L * max (src R V).card d := by
  classical
  induction L with
  | zero =>
    have hs : src R ∅ = ∅ := eq_empty_of_forall_notMem fun _ hv =>
      notMem_empty _ (mem_src.mp hv).1
    exact ⟨∅, ⟨empty_subset _, by simp⟩, by simp [hs]⟩
  | succ L ih =>
    obtain ⟨A, ha, hhi, hlo, hs⟩ := ih
    rw [Nat.succ_mul, pow_succ, ← Nat.div_div_eq_div_mul]
    by_cases he : A.card = M
    · exact ⟨A, ha, hhi, by omega, hs.trans (Nat.le_add_right _ _)⟩
    let t := (M - A.card + 1) / 2
    have ht : 0 < t := by unfold t; omega
    have htv : t ≤ (V \ A).card := by
      rw [card_sdiff_of_subset ha.1]
      unfold t
      omega
    have hd' (u : α) (hu : u ∈ V \ A) : (out R (V \ A) u).card ≤ d := by
      refine (card_le_card ?_).trans (hd u (sdiff_subset hu))
      intro v hv
      obtain ⟨hm, hr⟩ := mem_out.mp hv
      exact mem_out.mpr ⟨sdiff_subset hm, hr⟩
    obtain ⟨B, hb, hbl, hbu, hbs⟩ :=
      single_step (fun _ hw => hdag _ (hw.trans sdiff_subset)) hd' ht htv
    have hdis : Disjoint A B := disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp (hb.1 hw)).2 hv
    refine ⟨A ∪ B, ha.extend hb, ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint hdis]
      unfold t at hbu
      omega
    · rw [card_union_of_disjoint hdis]
      unfold t at hbl
      omega
    · exact src_union_le.trans (Nat.add_le_add hs
        (hbs.trans (max_le_max (card_le_card ha.residual) le_rfl)))

end DAG

namespace AuxiliaryCore

variable {n m : ℕ} {F : Formula n m} {x : Assignment n}
  {V : Finset (Fin n)} {u v : Fin n} {d M : ℕ}

/-- The out-neighborhood of a variable within the selected forcing subgraph. -/
noncomputable def outNeighbors (F : Formula n m) (x : Assignment n) (V : Finset (Fin n))
    (v : Fin n) : Finset (Fin n) :=
  DAG.out (Arc F x) V v

theorem mem_outNeighbors : u ∈ outNeighbors F x V v ↔ u ∈ V ∧ Arc F x v u := DAG.mem_out

private theorem src_eq (F : Formula n m) (x : Assignment n) (V : Finset (Fin n)) :
    DAG.src (Arc F x) V = sources F x V := by
  ext v
  rw [DAG.mem_src, mem_sources]

/-- Applying Lemma 8.7 to a subgraph of the forcing graph. -/
theorem dag_trimming (hdag : ∀ A ⊆ V, A.Nonempty → (sources F x A).Nonempty)
    (hd : ∀ v ∈ V, (outNeighbors F x V v).card ≤ d) (hM : M ≤ V.card) (L : ℕ) :
    ∃ A, Closed F x V A ∧ A.card ≤ M ∧ M ≤ A.card + M / 2 ^ L ∧
      (sources F x A).card ≤ L * max (sources F x V).card d := by
  have h : DAG.Acyclic (Arc F x) V := by
    intro B hb hne
    rw [src_eq]
    exact hdag B hb hne
  obtain ⟨A, ha, hhi, hlo, hs⟩ := DAG.trimming h hd hM L
  rw [src_eq, src_eq] at hs
  exact ⟨A, ha, hhi, hlo, hs⟩

end AuxiliaryCore

end

end Papers.arxiv_2611_05981
