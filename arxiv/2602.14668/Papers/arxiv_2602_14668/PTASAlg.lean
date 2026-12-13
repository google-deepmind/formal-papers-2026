/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import Papers.arxiv_2602_14668.Realloc
public import PaperLib.Optimization.GameTheory.FairDivision

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Explicit 2-Agent PTAS_ALG and Theorem C.2 (lem:min-ptas)

Formalizes the suffix-of-tail search family ptasFamily / ptasFamilyList (size
≤ 2^k * (|M| + 1)), explicit search algorithm ptasBestPartition, share value ptasVal,
and Theorem C.2 (	heorem_min_ptas).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

/-! ### Theorem C.2 (`lem:min-ptas`): Explicit 2-Agent `PTAS_ALG` and Refined Guarantee -/

section PTASAlgRefined

variable {α : Type*}

/-- Suffix-of-tail family `F_{m, 2}` for a non-increasing sorted list `w` of `M` and top-`k`
cutoff: a 2-partition `(B₁, B₂)` of `M` belongs to `ptasFamily w k` if `B₁ ∩ tail` is a suffix
of `w.drop k`. -/
def ptasFamily (w : List α) (k : ℕ) : Set (Fin 2 → Set α) :=
  {A | GameTheory.IsAllocationOn {x | x ∈ w} A ∧
    ∃ (U : Set α) (r : ℕ), U ⊆ {x | x ∈ w.take k} ∧
      A 0 = U ∪ {x | x ∈ (w.drop k).drop r}}

lemma mem_ptasFamily_isAllocationOn {w : List α} {k : ℕ} {A : Fin 2 → Set α}
    (hA : A ∈ ptasFamily w k) : GameTheory.IsAllocationOn {x | x ∈ w} A := hA.1

/-- Explicit enumeration of all candidate 2-partitions in `F_{m, 2}`: every subset `U` of
`w.take k` paired with every suffix `(w.drop k).drop r` for `0 ≤ r ≤ (w.drop k).length`. -/
def ptasFamilyList (M : Set α) (w : List α) (k : ℕ) : List (Fin 2 → Set α) :=
  (w.take k).sublists.flatMap fun u ↦
    (List.range ((w.drop k).length + 1)).map fun r ↦
      let B0 : Set α := {x | x ∈ u} ∪ {x | x ∈ (w.drop k).drop r}
      pairAlloc B0 (M \ B0)

/-- Size bound on the explicit `PTAS_ALG` search family: `≤ 2^k * (|M| + 1)`. -/
theorem ptasFamilyList_length_le {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (k : ℕ) :
    (ptasFamilyList M (sortedItems hM v) k).length ≤ 2 ^ k * (hM.toFinset.card + 1) := by
  classical
  let w := sortedItems hM v
  have hlen_w : w.length = hM.toFinset.card := by
    have hset : w.toFinset = hM.toFinset := by
      ext x; simp only [List.mem_toFinset, Set.Finite.mem_toFinset, w, mem_sortedItems_iff]
    rw [← hset, List.toFinset_card_of_nodup (sortedItems_nodup hM v)]
  dsimp only [ptasFamilyList]
  rw [List.length_flatMap]
  have hinner : ∀ u ∈ (w.take k).sublists,
      ((List.range ((w.drop k).length + 1)).map fun r ↦
        let B0 : Set α := {x | x ∈ u} ∪ {x | x ∈ (w.drop k).drop r}
        pairAlloc B0 (M \ B0)).length = (w.drop k).length + 1 := fun u _ ↦ by
    rw [List.length_map, List.length_range]
  have hsum : ((w.take k).sublists.map fun u ↦
      ((List.range ((w.drop k).length + 1)).map fun r ↦
        let B0 : Set α := {x | x ∈ u} ∪ {x | x ∈ (w.drop k).drop r}
        pairAlloc B0 (M \ B0)).length).sum =
      (w.take k).sublists.length * ((w.drop k).length + 1) := by
    rw [List.map_congr_left hinner, List.map_const', List.sum_replicate, smul_eq_mul]
  rw [hsum, List.length_sublists, List.length_take, List.length_drop, hlen_w]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
    (Nat.succ_le_succ (Nat.sub_le _ _))

/-- Deterministic argmax over a list by a real-valued score. -/
noncomputable def listArgMaxReal {E : Type*} (score : E → ℝ) : List E → Option E
  | [] => none
  | hd :: tl => by
      classical
      exact some (tl.foldl (fun best cur ↦ if score best < score cur then cur else best) hd)

private lemma listArgMaxReal_spec {E : Type*} (score : E → ℝ) {l : List E} (hne : l ≠ []) :
    ∃ e ∈ l, listArgMaxReal score l = some e ∧ ∀ x ∈ l, score x ≤ score e := by
  classical
  have hfold : ∀ (tl : List E) (acc : E),
      let best := tl.foldl (fun b c ↦ if score b < score c then c else b) acc
      (best = acc ∨ best ∈ tl) ∧ score acc ≤ score best ∧ ∀ x ∈ tl, score x ≤ score best := by
    intro tl; induction tl with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc; simp only [List.foldl_cons]
      let acc' := if score acc < score hd then hd else acc
      obtain ⟨hmem, hge, hall⟩ := ih acc'
      have hacc_le : score acc ≤ score acc' := by
        dsimp only [acc']; split_ifs with h; exacts [le_of_lt h, le_rfl]
      have hhd_le : score hd ≤ score acc' := by
        dsimp only [acc']; split_ifs with h; exacts [le_rfl, le_of_not_gt h]
      refine ⟨?_, hacc_le.trans hge, fun x hx ↦ ?_⟩
      · rcases hmem with h | htl
        · rw [h]; dsimp only [acc']
          split_ifs; exacts [Or.inr List.mem_cons_self, Or.inl rfl]
        · exact Or.inr (List.mem_cons_of_mem _ htl)
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact hhd_le.trans hge
        · exact hall x htl
  cases l with
  | nil => exact (hne rfl).elim
  | cons hd tl =>
    obtain ⟨hmem, hge, hall⟩ := hfold tl hd
    refine ⟨_, hmem.elim (fun h ↦ by rw [h]; exact List.mem_cons_self) (List.mem_cons_of_mem _),
      rfl, fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ by rw [h]; exact hge) (hall x)⟩

/-- Explicit `PTAS_ALG` algorithm: scans `ptasFamilyList M (sortedItems hM v) k` and returns the
2-partition maximizing `bundleMin · v`. -/
noncomputable def ptasBestPartition {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (k : ℕ) :
    Fin 2 → Set α :=
  match listArgMaxReal (fun A ↦ GameTheory.bundleMin A v)
      (ptasFamilyList M (sortedItems hM v) k) with
  | some A => A
  | none => pairAlloc M ∅

/-- The share value `PTAS(ε)_i = max_{(B₁, B₂) ∈ F_{m, 2}} min(v(B₁), v(B₂))`. -/
noncomputable def ptasVal {M : Set α} (hM : M.Finite) (v : Set α → ℝ) (k : ℕ) : ℝ :=
  GameTheory.maximinShare (ptasFamily (sortedItems hM v) k) v

private lemma mem_ptasFamilyList_mem_ptasFamily {M : Set α} (hM : M.Finite) (v : Set α → ℝ)
    (k : ℕ) {A : Fin 2 → Set α} (hA : A ∈ ptasFamilyList M (sortedItems hM v) k) :
    A ∈ ptasFamily (sortedItems hM v) k := by
  let w := sortedItems hM v
  have hwM : {x | x ∈ w} = M := Set.ext (mem_sortedItems_iff hM v)
  rcases List.mem_flatMap.mp hA with ⟨u, hu, hmap⟩
  rcases List.mem_map.mp hmap with ⟨r, _, rfl⟩
  have hu_sub : {x | x ∈ u} ⊆ {x | x ∈ w.take k} :=
    fun x hx ↦ (List.mem_sublists.mp hu).subset hx
  have hB0_sub : {x | x ∈ u} ∪ {x | x ∈ (w.drop k).drop r} ⊆ M :=
    Set.union_subset (fun x hx ↦ (mem_sortedItems_iff hM v x).mp (List.mem_of_mem_take (hu_sub hx)))
      (fun x hx ↦ (mem_sortedItems_iff hM v x).mp (List.mem_of_mem_drop (List.mem_of_mem_drop hx)))
  refine ⟨?_, {x | x ∈ u}, r, hu_sub, by simp⟩
  rw [hwM, isAllocationOn_pairAlloc_iff]
  exact ⟨Set.union_sdiff_cancel hB0_sub, disjoint_sdiff_self_right⟩

private lemma ptas_tail_item_le {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (k : ℕ) (hk_le : k ≤ (sortedItems hM v).length)
    {e : α} (heS : e ∈ (sortedItems hM v).drop k) :
    v {e} ≤ v M / ((k : ℝ) + 1) := by
  classical
  let w := sortedItems hM v
  let Z : Set α := {x | x ∈ w.take k}
  have hZ_sub : Z ⊆ M := fun x hx ↦ (mem_sortedItems_iff hM v x).mp (List.mem_of_mem_take hx)
  have heM : e ∈ M := (mem_sortedItems_iff hM v e).mp (List.mem_of_mem_drop heS)
  have hZ_ge : ∀ x ∈ Z, v {e} ≤ v {x} := fun x hxZ ↦ by
    rcases List.getElem_of_mem hxZ with ⟨ix, hix, hgetx⟩
    rcases List.getElem_of_mem heS with ⟨ie, hie, hgete⟩
    have hix_w : ix < w.length := lt_of_lt_of_le hix (by simp [List.length_take])
    have hie_w : k + ie < w.length := by
      have : ie < w.length - k := by simpa [w, List.length_drop] using hie
      omega
    have hpw := List.pairwise_iff_getElem.mp (sortedItems_pairwise hM v) ix (k + ie) hix_w hie_w
      (by have : ix < k := lt_of_lt_of_le hix (List.length_take_le k w); omega)
    rw [List.getElem_take] at hgetx; rw [List.getElem_drop] at hgete
    rwa [hgetx, hgete] at hpw
  have hZfin := hM.subset hZ_sub
  have hcardZ : hZfin.toFinset.card = k := by
    have hset : hZfin.toFinset = (w.take k).toFinset := by
      ext x; simp only [Set.Finite.mem_toFinset, List.mem_toFinset, Z, Set.mem_ofPred_eq]
    rw [hset, List.toFinset_card_of_nodup (sortedItems_nodup hM v).take,
      List.length_take_of_le hk_le]
  have hZ_sum : (k : ℝ) * v {e} ≤ v Z := by
    rw [(GameTheory.isAdditiveOn_iff.mp hv) hZ_sub hZfin]
    have hle := Finset.sum_le_sum fun x (hx : x ∈ hZfin.toFinset) ↦
      hZ_ge x ((Set.Finite.mem_toFinset _).mp hx)
    simpa [Finset.sum_const, nsmul_eq_mul, hcardZ] using hle
  have he_notZ : e ∉ Z := fun heZ ↦ by
    have hnd : (w.take k ++ w.drop k).Nodup := by
      rw [List.take_append_drop]; exact sortedItems_nodup hM v
    exact (List.nodup_append.mp hnd).2.2 e heZ e heS rfl
  have hZe_val : v (insert e Z) = v {e} + v Z :=
    hv.insert_of_notMem hZ_sub hZfin heM he_notZ
  have hZe_le : v (insert e Z) ≤ v M :=
    hv.mono_of_isNonnegOn hnn (Set.insert_subset heM hZ_sub) Set.Subset.rfl hM
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  linarith

private lemma ptas_case1_mms_bound {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {Z S U : Set α} (hZ_sub : Z ⊆ M) (hS_sub : S ⊆ M) (hZS_union : Z ∪ S = M)
    (hZS_disj : Disjoint Z S) (hUZ : U ⊆ Z)
    (hU_max : ∀ T : Set α, T ⊆ Z → v T ≤ v M / 2 → v T ≤ v U) :
    mmsVal M 2 v ≤ v (U ∪ S) := by
  obtain ⟨Q, hQ, hQeq⟩ := exists_mms_partition hM 2 v
  rw [hQeq]
  have hQsum : v M = v (Q 0) + v (Q 1) := by
    simpa [Fin.sum_univ_two] using hv.sum_of_isAllocationOn hQ hM
  obtain ⟨j, hj_le⟩ : ∃ j : Fin 2, v (Q j) ≤ v M / 2 := by
    rcases le_total (v (Q 0)) (v (Q 1)) with h01 | h10
    · exact ⟨0, by linarith⟩
    · exact ⟨1, by linarith⟩
  have hleU : v (Q j ∩ Z) ≤ v U := hU_max (Q j ∩ Z) Set.inter_subset_right
    ((hv.mono_of_isNonnegOn hnn Set.inter_subset_left (hQ.subset j) (hQ.finite hM j)).trans hj_le)
  have hQj_decomp : Q j = (Q j ∩ Z) ∪ (Q j ∩ S) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff]
    refine ⟨fun hx ↦ (hZS_union.symm ▸ hQ.subset j hx).elim
      (fun hz ↦ Or.inl ⟨hx, hz⟩) (fun hs ↦ Or.inr ⟨hx, hs⟩),
      fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
  have hQj_val : v (Q j) = v (Q j ∩ Z) + v (Q j ∩ S) := by
    conv_lhs => rw [hQj_decomp]
    exact hv.union (Set.inter_subset_right.trans hZ_sub) (Set.inter_subset_right.trans hS_sub)
      (hM.subset (Set.inter_subset_right.trans hZ_sub))
      (hM.subset (Set.inter_subset_right.trans hS_sub))
      (hZS_disj.mono Set.inter_subset_right Set.inter_subset_right)
  have hUS_val : v (U ∪ S) = v U + v S :=
    hv.union (hUZ.trans hZ_sub) hS_sub (hM.subset (hUZ.trans hZ_sub)) (hM.subset hS_sub)
      (hZS_disj.mono_left hUZ)
  have hS_ge : v (Q j ∩ S) ≤ v S :=
    hv.mono_of_isNonnegOn hnn Set.inter_subset_right hS_sub (hM.subset hS_sub)
  exact (GameTheory.bundleMin_le Q v j).trans (by linarith)

private lemma ptas_case2_suffix_bound {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    (k : ℕ) {u : List α} (hu : u ∈ ((sortedItems hM v).take k).sublists)
    (hU_le : v {x | x ∈ u} ≤ v M / 2)
    (hfull : v M / 2 < v ({x | x ∈ u} ∪ {x | x ∈ (sortedItems hM v).drop k})) :
    ∃ r ≤ ((sortedItems hM v).drop k).length,
      let B0 := {x | x ∈ u} ∪ {x | x ∈ ((sortedItems hM v).drop k).drop r}
      propShare M 2 v * (1 - 1 / ((k : ℝ) + 1)) ≤
        GameTheory.bundleMin (pairAlloc B0 (M \ B0)) v := by
  classical
  let w := sortedItems hM v; let tail := w.drop k
  let U : Set α := {x | x ∈ u}; let Z : Set α := {x | x ∈ w.take k}
  have hUZ : U ⊆ Z := fun x hx ↦ (List.mem_sublists.mp hu).subset hx
  have hZ_sub : Z ⊆ M := fun x hx ↦ (mem_sortedItems_iff hM v x).mp (List.mem_of_mem_take hx)
  have hZS_disj : Disjoint Z {x | x ∈ tail} := Set.disjoint_left.mpr fun x hZ hS ↦ by
    have hnd : (w.take k ++ w.drop k).Nodup := by
      rw [List.take_append_drop]; exact sortedItems_nodup hM v
    exact (List.nodup_append.mp hnd).2.2 x hZ x hS rfl
  have htail_pos : 0 < tail.length := by
    by_contra h0
    have hnil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hemp : ({x | x ∈ tail} : Set α) = ∅ := by simp [hnil]
    rw [hemp, Set.union_empty] at hfull; linarith
  have hk_le : k ≤ w.length := by have : tail.length = w.length - k := List.length_drop; omega
  let f : ℕ → ℝ := fun r ↦ v (U ∪ {x | x ∈ tail.drop r})
  have hfn : f tail.length ≤ v M / 2 := by
    have : tail.drop tail.length = [] := List.drop_eq_nil_of_le le_rfl
    simpa [f, this] using hU_le
  let idx := (Finset.range tail.length).filter (fun r ↦ v M / 2 < f r)
  have hne : idx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htail_pos, hfull⟩⟩
  obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image idx id hne
  have hr_lt : r < tail.length := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  have hfr_gt : v M / 2 < f r := (Finset.mem_filter.mp hr_mem).2
  have hfr1_le : f (r + 1) ≤ v M / 2 := by
    by_cases hlast : r + 1 = tail.length
    · rw [hlast]; exact hfn
    · by_contra hgt; push Not at hgt
      have hle := hr_max (r + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩)
      dsimp only [id] at hle; omega
  set e := tail[r]
  have heS : e ∈ tail := List.getElem_mem hr_lt
  have hdrop_eq : tail.drop r = e :: tail.drop (r + 1) := List.drop_eq_getElem_cons hr_lt
  have he_not : e ∉ U ∪ {x | x ∈ tail.drop (r + 1)} := by
    rintro (heU | hed)
    · exact Set.disjoint_left.mp hZS_disj (hUZ heU) heS
    · have hnd : (tail.drop r).Nodup := (sortedItems_nodup hM v).drop.drop
      rw [hdrop_eq, List.nodup_cons] at hnd; exact hnd.1 hed
  have hsub_t : ∀ t, U ∪ {x | x ∈ tail.drop t} ⊆ M := fun t ↦ Set.union_subset (hUZ.trans hZ_sub)
    (fun x hx ↦ (mem_sortedItems_iff hM v x).mp (List.mem_of_mem_drop (List.mem_of_mem_drop hx)))
  have hfr_eq : f r = v {e} + f (r + 1) := by
    have hset : U ∪ {x | x ∈ tail.drop r} = insert e (U ∪ {x | x ∈ tail.drop (r + 1)}) := by
      ext x; simp only [hdrop_eq, List.mem_cons, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_insert_iff]; tauto
    dsimp only [f]; rw [hset]
    exact hv.insert_of_notMem (hsub_t (r + 1)) (hM.subset (hsub_t (r + 1)))
      ((mem_sortedItems_iff hM v e).mp (List.mem_of_mem_drop heS)) he_not
  have hmin_mk : ∀ t, GameTheory.bundleMin
      (pairAlloc (U ∪ {x | x ∈ tail.drop t}) (M \ (U ∪ {x | x ∈ tail.drop t}))) v =
      min (f t) (v M - f t) := fun t ↦ by
    have hsum : f t + v (M \ (U ∪ {x | x ∈ tail.drop t})) = v M := by
      dsimp only [f]
      rw [← hv.union (hsub_t t) Set.sdiff_subset (hM.subset (hsub_t t))
        (hM.subset Set.sdiff_subset) disjoint_sdiff_self_right, Set.union_sdiff_cancel (hsub_t t)]
    rw [bundleMin_pairAlloc]; exact congrArg (min (f t)) (by linarith)
  have he_le := ptas_tail_item_le hM hv hnn k hk_le heS
  have hmul : propShare M 2 v * (1 - 1 / ((k : ℝ) + 1)) = (v M - v M / ((k : ℝ) + 1)) / 2 := by
    simp only [propShare_def]; ring
  rcases le_total (v M - f r) (f (r + 1)) with hle | hle
  · refine ⟨r + 1, by dsimp only [tail, w] at hr_lt; omega, ?_⟩
    dsimp only []
    have hmk := hmin_mk (r + 1)
    dsimp only [U, tail, w] at hmk
    rw [hmk, min_eq_left (by linarith), hmul]; linarith
  · refine ⟨r, by dsimp only [tail, w] at hr_lt; omega, ?_⟩
    dsimp only []
    have hmk := hmin_mk r
    dsimp only [U, tail, w] at hmk
    rw [hmk, min_eq_right (by linarith), hmul]; linarith

/-- Theorem C.2 (`lem:min-ptas`, Appendix C.4): For `ε > 0` and `k = ⌈3 / (2ε)⌉`, the explicit
partition `ptasBestPartition hM v k` (selected from `ptasFamilyList` of size `≤ 2^k * (|M| + 1)`)
belongs to `ptasFamily (sortedItems hM v) k`, attains `ptasVal hM v k`, and satisfies
`bundleMin (ptasBestPartition hM v k) v ≥ min(MMS_i, PROP_i * (1 - 1/(k+1)))
  ≥ min(MMS_i, PROP_i * (1 - ε))`. -/
theorem theorem_min_ptas {M : Set α} (hM : M.Finite) {v : Set α → ℝ}
    (hv : GameTheory.IsAdditiveOn M v) (hnn : GameTheory.IsNonnegOn M v)
    {ε : ℝ} (hε : 0 < ε) :
    let k : ℕ := Nat.ceil (3 / (2 * ε))
    let A := ptasBestPartition hM v k
    A ∈ ptasFamily (sortedItems hM v) k ∧
      min (mmsVal M 2 v) (propShare M 2 v * (1 - 1 / ((k : ℝ) + 1))) ≤
        GameTheory.bundleMin A v ∧
      min (mmsVal M 2 v) (propShare M 2 v * (1 - ε)) ≤
        min (mmsVal M 2 v) (propShare M 2 v * (1 - 1 / ((k : ℝ) + 1))) ∧
      GameTheory.bundleMin A v ≤ ptasVal hM v k ∧
      (ptasFamilyList M (sortedItems hM v) k).length ≤ 2 ^ k * (hM.toFinset.card + 1) := by
  classical
  intro k A
  let w := sortedItems hM v
  have hwM : {x | x ∈ w} = M := Set.ext (mem_sortedItems_iff hM v)
  have hfam_fin : (ptasFamily w k).Finite :=
    (allocs_finite hM).subset fun B hB ↦ mem_allocs_iff.mpr (by simpa [hwM] using hB.1)
  have hlist_ne : ptasFamilyList M w k ≠ [] := fun h ↦ by
    have hmem : pairAlloc ({x | x ∈ ([] : List α)} ∪ {x | x ∈ (w.drop k).drop 0})
        (M \ ({x | x ∈ ([] : List α)} ∪ {x | x ∈ (w.drop k).drop 0})) ∈ ptasFamilyList M w k :=
      List.mem_flatMap.mpr ⟨[], List.mem_sublists.mpr (List.nil_sublist _),
        List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩
    rw [h] at hmem; exact List.not_mem_nil hmem
  obtain ⟨Abest, hAbest_mem, hAbest_eq, hAbest_max⟩ :=
    listArgMaxReal_spec (fun B ↦ GameTheory.bundleMin B v) hlist_ne
  have hA_eq : A = Abest := by dsimp only [A, ptasBestPartition]; rw [hAbest_eq]
  have hA_fam : A ∈ ptasFamily w k := hA_eq ▸ mem_ptasFamilyList_mem_ptasFamily hM v k hAbest_mem
  have hsec_ineq : min (mmsVal M 2 v) (propShare M 2 v * (1 - ε)) ≤
      min (mmsVal M 2 v) (propShare M 2 v * (1 - 1 / ((k : ℝ) + 1))) := by
    have hinv : 1 / ((k : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp (Nat.le_ceil (3 / (2 * ε)))
      nlinarith
    have hprop_nn : 0 ≤ propShare M 2 v := by
      rw [propShare_def]
      exact div_nonneg (hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM) (by norm_num)
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (by linarith) hprop_nn)
  -- Pick `u* ∈ (w.take k).sublists` maximizing `v {x | x ∈ u}` subject to `≤ v M / 2`.
  let cands := ((w.take k).sublists.filter fun u ↦ decide (v {x | x ∈ u} ≤ v M / 2))
  have hcands_ne : cands ≠ [] := fun h ↦ by
    have hnil_le : v {x | x ∈ ([] : List α)} ≤ v M / 2 := by
      simp only [List.not_mem_nil, Set.ofPred_false, hv.empty]
      linarith [hv.nonneg_of_isNonnegOn hnn Set.Subset.rfl hM]
    have hnil : ([] : List α) ∈ cands :=
      List.mem_filter.mpr ⟨List.mem_sublists.mpr (List.nil_sublist _), decide_eq_true hnil_le⟩
    rw [h] at hnil; exact List.not_mem_nil hnil
  obtain ⟨u, hu_cands, _, hu_max⟩ := listArgMaxReal_spec (fun u : List α ↦ v {x | x ∈ u}) hcands_ne
  obtain ⟨hu_sub, hu_le_dec⟩ := List.mem_filter.mp hu_cands
  have hu_le : v {x | x ∈ u} ≤ v M / 2 := of_decide_eq_true hu_le_dec
  have hcand_bound : ∃ B ∈ ptasFamilyList M w k,
      min (mmsVal M 2 v) (propShare M 2 v * (1 - 1 / ((k : ℝ) + 1))) ≤
        GameTheory.bundleMin B v := by
    by_cases hfull : v ({x | x ∈ u} ∪ {x | x ∈ w.drop k}) ≤ v M / 2
    · let B0 := {x | x ∈ u} ∪ {x | x ∈ (w.drop k).drop 0}
      have hB_mem : pairAlloc B0 (M \ B0) ∈ ptasFamilyList M w k :=
        List.mem_flatMap.mpr
          ⟨u, hu_sub, List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩
      have hZ_sub : {x | x ∈ w.take k} ⊆ M :=
        fun x hx ↦ (mem_sortedItems_iff hM v x).mp (List.mem_of_mem_take hx)
      have hS_sub : {x | x ∈ w.drop k} ⊆ M :=
        fun x hx ↦ (mem_sortedItems_iff hM v x).mp (List.mem_of_mem_drop hx)
      have hZS_u : {x | x ∈ w.take k} ∪ {x | x ∈ w.drop k} = M := by
        rw [← hwM]; ext x
        simp only [Set.mem_union, Set.mem_ofPred_eq, ← List.mem_append, List.take_append_drop]
      have hZS_d : Disjoint {x | x ∈ w.take k} {x | x ∈ w.drop k} :=
        Set.disjoint_left.mpr fun x h1 h2 ↦
          (List.nodup_append.mp
            (by rw [List.take_append_drop]; exact sortedItems_nodup hM v)).2.2 x h1 x h2 rfl
      have hmms := ptas_case1_mms_bound hM hv hnn hZ_sub hS_sub hZS_u hZS_d
        (fun x hx ↦ (List.mem_sublists.mp hu_sub).subset hx) fun T hTZ hTle ↦ by
          let t := (w.take k).filter (fun x ↦ decide (x ∈ T))
          have ht_eq : {x | x ∈ t} = T := by
            ext x; simp only [t, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]
            exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hTZ hx, hx⟩⟩
          have ht_mem : t ∈ cands := List.mem_filter.mpr
            ⟨List.mem_sublists.mpr (List.filter_sublist), decide_eq_true (ht_eq.symm ▸ hTle)⟩
          simpa [ht_eq] using hu_max t ht_mem
      have hB0_sub : B0 ⊆ M :=
        Set.union_subset
          (Set.Subset.trans (fun x hx ↦ (List.mem_sublists.mp hu_sub).subset hx) hZ_sub)
          (by simpa using hS_sub)
      have hsum : v B0 + v (M \ B0) = v M := by
        rw [← hv.union hB0_sub Set.sdiff_subset (hM.subset hB0_sub) (hM.subset Set.sdiff_subset)
          disjoint_sdiff_self_right, Set.union_sdiff_cancel hB0_sub]
      refine ⟨pairAlloc B0 (M \ B0), hB_mem, (min_le_left _ _).trans ?_⟩
      rw [bundleMin_pairAlloc]; simp only [B0, List.drop_zero] at hsum ⊢
      exact le_min hmms (by linarith)
    · push Not at hfull
      obtain ⟨r, hr_le, hbound⟩ := ptas_case2_suffix_bound hM hv hnn k hu_sub hu_le hfull
      let B0 := {x | x ∈ u} ∪ {x | x ∈ (w.drop k).drop r}
      have hB_mem : pairAlloc B0 (M \ B0) ∈ ptasFamilyList M w k :=
        List.mem_flatMap.mpr
          ⟨u, hu_sub, List.mem_map.mpr ⟨r, List.mem_range.mpr (by dsimp only [w]; omega), rfl⟩⟩
      exact ⟨pairAlloc B0 (M \ B0), hB_mem, (min_le_right _ _).trans hbound⟩
  obtain ⟨B, hB_mem, hB_lb⟩ := hcand_bound
  exact ⟨hA_fam, hB_lb.trans (hA_eq ▸ hAbest_max B hB_mem), hsec_ineq,
    GameTheory.bundleMin_le_maximinShare hfam_fin hA_fam, ptasFamilyList_length_le hM v k⟩

end PTASAlgRefined

end Papers.arxiv_2602_14668
