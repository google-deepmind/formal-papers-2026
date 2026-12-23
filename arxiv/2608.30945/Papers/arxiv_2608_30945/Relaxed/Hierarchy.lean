/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Relaxed
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Sigma
import Papers.arxiv_2608_30945.LocalConnectivity.Partition
import Papers.arxiv_2608_30945.Cuts.Basic
import Papers.arxiv_2608_30945.Cuts.Essential
import Papers.arxiv_2608_30945.Unweighted.PathFamily

/-!
# Relaxed connectivity conditions (Appendix A)

Formalizes the structural results of Appendix A ("Relaxed Conditions for the Győri–Lovász Theorem")
of arXiv:2608.30945v1:

* `lemma_A_4`: `k`-`T`-connectivity implies the local connectivity condition.
* `IsCompactWitness` and `lemma_A_8`: the compact connectivity condition holds if and only if
  there exists a capacity-respecting witness assignment `σ : V \ T → T` assigning every
  non-terminal to a terminal to which it is compact-connected.
* `lemma_A_9`: if `v ∉ T` is compact-connected to `t ∈ T' ⊆ T`, then `v` is locally connected to
  `T'`.
* `lemma_A_10`: `k`-`T`-connectivity implies the compact connectivity condition, which in turn
  implies the local connectivity condition.
* `corollary_A_11`: the Győri–Lovász partition exists under the compact connectivity condition
  (from `LocalConnectivity.theorem_7` and `lemma_A_10`).
* `lemma_A_13`: if `v ∉ T` is compact-connected to `t ∈ T`, then `t` is essential for `v`.
* `lemma_A_14`: the compact connectivity condition implies the Flow-Essential Assignment Condition.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

universe u

variable {V : Type*}

/-! ### Helper lemmas on `localSet`, `compactSet`, and `univ \ T` -/

/-- Cardinality of `univ \ T` in terms of `Fintype.card V` and `T.card`. -/
private theorem card_univ_sdiff_eq [Fintype V] [DecidableEq V] (T : Finset V) :
    (univ \ T).card = Fintype.card V - T.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]

/-- Membership characterization for `localSet`. -/
private theorem mem_localSet_iff [Fintype V] {G : Digraph V} {T T' : Finset V}
    {v : V} : v ∈ localSet G T T' ↔ IsLocallyConnected G T T' v := by
  simp only [localSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `compactSet`. -/
private theorem mem_compactSet_iff [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {t v : V} : v ∈ compactSet G T t ↔ IsCompactConnected G T t v := by
  simp only [compactSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- In a `k`-`T`-connected graph, every non-terminal `v ∉ T` is locally connected to every subset
`T' ⊆ T` by restricting a maximum disjoint family of `|T|` terminal paths. -/
private theorem isLocallyConnected_of_isKTConnected {G : Digraph V} {T T' : Finset V} {k : ℕ}
    (hkT : IsKTConnected G T k) (hT' : T' ⊆ T) {v : V} (hv : v ∉ T) :
    IsLocallyConnected G T T' v := by
  classical
  obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity G T v
  have hlen : terminalConnectivity G T v = T.card := by
    rw [hkT.right v hv, hkT.left]
  choose endpt hendpt using hP.isTerminalPath
  let φ : Fin (terminalConnectivity G T v) → {t // t ∈ T} :=
    fun i => ⟨endpt i, (hendpt i).mem_terminals⟩
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have heq : endpt i = endpt j := congrArg Subtype.val hij
    exact hP.ends_ne hne ((hendpt i).getLast?_eq.trans (heq ▸ (hendpt j).getLast?_eq.symm))
  have hφ_card : Fintype.card (Fin (terminalConnectivity G T v)) = Fintype.card {t // t ∈ T} := by
    rw [Fintype.card_fin, Fintype.card_coe, hlen]
  let e : Fin (terminalConnectivity G T v) ≃ {t // t ∈ T} :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hφ_card⟩)
  let eT' : Fin T'.card ≃ {t // t ∈ T'} := T'.equivFin.symm
  let idx : Fin T'.card → Fin (terminalConnectivity G T v) :=
    fun i => e.symm ⟨(eT' i).1, hT' (eT' i).2⟩
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    have hsub : (⟨(eT' i).1, hT' (eT' i).2⟩ : {t // t ∈ T}) = ⟨(eT' j).1, hT' (eT' j).2⟩ :=
      e.symm.injective hij
    exact eT'.injective (Subtype.ext (congrArg (fun a : {t // t ∈ T} => a.1) hsub))
  refine ⟨hv, Or.inr ⟨fun i => P (idx i), ?_, ?_⟩⟩
  · intro i
    have hspec := hendpt (idx i)
    have hval : endpt (idx i) = (eT' i).1 :=
      congrArg (fun a : {t // t ∈ T} => a.1) (e.apply_symm_apply ⟨(eT' i).1, hT' (eT' i).2⟩)
    exact ⟨(eT' i).1, (eT' i).2, hval ▸ hspec⟩
  · intro i j hij x hxi hxj
    exact Or.inl (hP.eq_of_mem (hidx_inj.ne hij) x hxi hxj)

/-! ### Lemma A.4: `k`-`T`-connectivity implies local connectivity -/

/-- **Lemma A.4** (Appendix A, `k`-`T`-connectivity implies local connectivity): if `G` is
`k`-`T`-connected with `|T| = k`, then `G` satisfies the local connectivity condition for any
nonnegative capacities `c` satisfying `∑_{t ∈ T} c_t = |V \ T|`. -/
theorem lemma_A_4 [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (k : ℕ)
    (c : V → ℕ) (hkT : IsKTConnected G T k) (hc : ∑ t ∈ T, c t = (univ \ T).card) :
    SatisfiesLocalConnectivityCondition G T c := by
  refine ⟨by rw [hc, card_univ_sdiff_eq], ?_⟩
  intro T' hT'
  have hloc : localSet G T T' = univ \ T := by
    ext v
    rw [mem_localSet_iff, Finset.mem_sdiff]
    exact ⟨fun hv => ⟨Finset.mem_univ v, hv.left⟩,
      fun hv => isLocallyConnected_of_isKTConnected hkT hT' hv.right⟩
  rw [hloc, ← hc]
  exact Finset.sum_le_sum_of_subset hT'

/-! ### Lemma A.8: Compact connectivity and witness assignment -/

/-- A witness assignment `σ : V \ T → T` for the compact connectivity condition (Lemma A.8):
every non-terminal `v ∉ T` is assigned to a terminal `σ v ∈ T` to which `v` is compact-connected,
and every terminal `t ∈ T` receives `|σ⁻¹(t)| = c t` vertices. -/
structure IsCompactWitness [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V)
    (c : V → ℕ) (σ : V → V) : Prop where
  /-- Every non-terminal is assigned to a terminal. -/
  mem_terminals : ∀ v, v ∉ T → σ v ∈ T
  /-- Every non-terminal is compact-connected to its assigned terminal. -/
  isCompactConnected : ∀ v, v ∉ T → IsCompactConnected G T (σ v) v
  /-- Every terminal `t ∈ T` receives exactly `c t` non-terminals. -/
  card_assignedTo : ∀ t ∈ T, (assignedTo T σ t).card = c t

/-- Hall's condition on the expanded terminal-copy bipartite graph follows from the compact
connectivity condition. -/
private theorem hall_of_compact [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {c : V → ℕ} (hcomp : SatisfiesCompactConnectivityCondition G T c) :
    ∀ S : Finset (Σ t : {t // t ∈ T}, Fin (c t.val)),
      S.card ≤ (S.biUnion fun x => compactSet G T x.fst.val).card := by
  intro S
  let T' : Finset V := S.image fun x => x.fst.val
  have hT'sub : T' ⊆ T := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    exact x.fst.property
  have hbiUnion :
      S.biUnion (fun x => compactSet G T x.fst.val) = T'.biUnion (compactSet G T) := by
    ext v
    simp only [Finset.mem_biUnion, T', Finset.mem_image]
    constructor
    · rintro ⟨x, hxS, hv⟩
      exact ⟨x.fst.val, ⟨x, hxS, rfl⟩, hv⟩
    · rintro ⟨t, ⟨x, hxS, rfl⟩, hv⟩
      exact ⟨x, hxS, hv⟩
  let base : Finset {t // t ∈ T} := univ.filter fun t => t.val ∈ T'
  let copies : Finset (Σ t : {t // t ∈ T}, Fin (c t.val)) := base.sigma fun _ => univ
  have hSsub : S ⊆ copies := fun x hx =>
    Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩, Finset.mem_univ _⟩
  have hbase_img : base.image Subtype.val = T' := by
    ext t
    simp only [Finset.mem_image, base, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨_, _, ht, heq⟩ => heq ▸ ht, fun ht => ⟨t, hT'sub ht, ht, rfl⟩⟩
  have hcopies_card : copies.card = ∑ t ∈ T', c t := by
    rw [Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [← hbase_img, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  calc S.card ≤ copies.card := Finset.card_le_card hSsub
    _ = ∑ t ∈ T', c t := hcopies_card
    _ ≤ (T'.biUnion (compactSet G T)).card := hcomp.right T' hT'sub
    _ = (S.biUnion fun x => compactSet G T x.fst.val).card := hbiUnion.symm ▸ rfl

/-- The number of terminal copies equals the number of non-terminals when
`∑_{t ∈ T} c_t = |V| - |T|`. -/
private theorem card_copies_eq_card_nonterm [Fintype V] [DecidableEq V] {T : Finset V}
    {c : V → ℕ} (hc : ∑ t ∈ T, c t = Fintype.card V - T.card) :
    Fintype.card (Σ t : {t // t ∈ T}, Fin (c t.val)) = Fintype.card {v // v ∉ T} := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∑ t : {t // t ∈ T}, c t.val = ∑ t ∈ T, c t := Finset.sum_coe_sort T c
  have hnonterm : Fintype.card {v // v ∉ T} = Fintype.card V - T.card := by
    rw [← card_univ_sdiff_eq T, ← Fintype.card_coe (univ \ T)]
    exact Fintype.card_congr
      { toFun := fun ⟨v, hv⟩ => ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
        invFun := fun ⟨v, hv⟩ => ⟨v, (Finset.mem_sdiff.mp hv).right⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hsum, hc, hnonterm]

/-- Each terminal `t ∈ T` receives exactly `c t` non-terminals under the assignment induced by a
bijection `e` between terminal copies and `V \ T`. -/
private theorem card_assignedTo_of_copy_equiv [Fintype V] [DecidableEq V] {T : Finset V}
    {c : V → ℕ} (e : (Σ t : {t // t ∈ T}, Fin (c t.val)) ≃ {v // v ∉ T}) {t : V} (ht : t ∈ T) :
    (assignedTo T (fun v => if hv : v ∉ T then (e.symm ⟨v, hv⟩).fst.val else v) t).card = c t := by
  let σ : V → V := fun v => if hv : v ∉ T then (e.symm ⟨v, hv⟩).fst.val else v
  have himg : assignedTo T σ t = Finset.univ.image (fun j : Fin (c t) => (e ⟨⟨t, ht⟩, j⟩).val) := by
    ext v
    simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hv, hσv⟩
      simp only [σ, dite_eq_left_of_eq_true (eq_true hv)] at hσv
      have hfv : (e (e.symm ⟨v, hv⟩)).val = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
      rcases hx : e.symm ⟨v, hv⟩ with ⟨a, j⟩
      rw [hx] at hσv hfv
      have ha : a = ⟨t, ht⟩ := Subtype.ext hσv
      subst ha
      exact ⟨j, hfv⟩
    · rintro ⟨j, rfl⟩
      have hnotT : (e ⟨⟨t, ht⟩, j⟩).val ∉ T := (e ⟨⟨t, ht⟩, j⟩).property
      refine ⟨hnotT, ?_⟩
      simp only [σ, dite_eq_left_of_eq_true (eq_true hnotT)]
      have hsymm : e.symm ⟨(e ⟨⟨t, ht⟩, j⟩).val, hnotT⟩ = ⟨⟨t, ht⟩, j⟩ := e.symm_apply_apply _
      rw [hsymm]
  have hrow_inj : Function.Injective (fun j : Fin (c t) => (e ⟨⟨t, ht⟩, j⟩).val) := fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (e.injective (Subtype.ext h))).right
  rw [himg, Finset.card_image_of_injective Finset.univ hrow_inj, Finset.card_univ, Fintype.card_fin]

/-- Converting a Hall injection from terminal copies to `V \ T` into a witness assignment `σ`. -/
private theorem exists_compactWitness_of_compact [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {c : V → ℕ} (hcomp : SatisfiesCompactConnectivityCondition G T c) :
    ∃ σ : V → V, IsCompactWitness G T c σ := by
  let Copy := Σ t : {t // t ∈ T}, Fin (c t.val)
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun x : Copy => compactSet G T x.fst.val)).mp (hall_of_compact hcomp)
  have hf_comp : ∀ x : Copy, IsCompactConnected G T x.fst.val (f x) := fun x =>
    mem_compactSet_iff.mp (hfmem x)
  let f' : Copy → {v // v ∉ T} := fun x => ⟨f x, (hf_comp x).left⟩
  have hf'_inj : Function.Injective f' := fun _ _ h => hfinj (congrArg Subtype.val h)
  let e : Copy ≃ {v // v ∉ T} :=
    Equiv.ofBijective f' ((Fintype.bijective_iff_injective_and_card f').mpr
      ⟨hf'_inj, card_copies_eq_card_nonterm hcomp.left⟩)
  let σ : V → V := fun v => if hv : v ∉ T then (e.symm ⟨v, hv⟩).fst.val else v
  refine ⟨σ, ?_, ?_, fun _ ht => card_assignedTo_of_copy_equiv e ht⟩
  · intro v hv
    simp only [σ, dite_eq_left_of_eq_true (eq_true hv)]
    exact (e.symm ⟨v, hv⟩).fst.property
  · intro v hv
    simp only [σ, dite_eq_left_of_eq_true (eq_true hv)]
    have hfv : f (e.symm ⟨v, hv⟩) = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
    have hcc := hf_comp (e.symm ⟨v, hv⟩)
    rw [hfv] at hcc
    exact hcc

/-- **Lemma A.8** (Appendix A, Compact connectivity and witness assignment): given capacities `c`
with `∑_{t ∈ T} c_t = |V| - |T|`, `G` satisfies the compact connectivity condition with respect to
`T` and `c` if and only if there exists a witness assignment `σ : V \ T → T` assigning each
non-terminal to a terminal to which it is compact-connected with `|σ⁻¹(t)| = c_t` for all `t ∈ T`.
-/
theorem lemma_A_8 [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (c : V → ℕ)
    (hc : ∑ t ∈ T, c t = Fintype.card V - T.card) :
    SatisfiesCompactConnectivityCondition G T c ↔ ∃ σ : V → V, IsCompactWitness G T c σ := by
  constructor
  · exact exists_compactWitness_of_compact
  · rintro ⟨σ, hσ⟩
    refine ⟨hc, fun T' hT' => ?_⟩
    have hdisj : Set.PairwiseDisjoint (T' : Set V) (assignedTo T σ) := by
      intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
      have h1 := (Finset.mem_filter.mp hv₁).right.right
      have h2 := (Finset.mem_filter.mp hv₂).right.right
      exact hne (h1.symm.trans h2)
    have hsub : T'.biUnion (assignedTo T σ) ⊆ T'.biUnion (compactSet G T) := by
      intro v hv
      obtain ⟨t, ht, hv_assgn⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hvT, hσv⟩ := (Finset.mem_filter.mp hv_assgn).right
      refine Finset.mem_biUnion.mpr ⟨t, ht, mem_compactSet_iff.mpr ?_⟩
      exact hσv ▸ hσ.isCompactConnected v hvT
    calc ∑ t ∈ T', c t
        = ∑ t ∈ T', (assignedTo T σ t).card :=
          Finset.sum_congr rfl fun t ht => (hσ.card_assignedTo t (hT' ht)).symm
      _ = (T'.biUnion (assignedTo T σ)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (T'.biUnion (compactSet G T)).card := Finset.card_le_card hsub

/-! ### Lemma A.9: Compact connectivity implies local connectivity to subsets -/

/-- In a compact-connection family `P` of `|T|` paths for `v` to `t ∈ T' ⊆ T`, at least `|T'|`
paths end in `T'`. -/
private theorem card_paths_ending_in_subset [DecidableEq V] {G : Digraph V} {T T' : Finset V}
    {v t : V} {P : Fin T.card → List V} (hT' : T' ⊆ T) (ht : t ∈ T')
    (huniq : ∀ t' ∈ T, t' ≠ t → (univ.filter fun i => (P i).getLast? = some t').card ≤ 1)
    {endpt : Fin T.card → V} (hendpt : ∀ i, endpt i ∈ T ∧ IsTerminalPath G T v (endpt i) (P i)) :
    T'.card ≤ (univ.filter fun i => endpt i ∈ T').card := by
  let I_in : Finset (Fin T.card) := univ.filter fun i => endpt i ∈ T'
  let I_out : Finset (Fin T.card) := univ.filter fun i => endpt i ∈ T \ T'
  have hdisj : Disjoint I_in I_out := by
    refine Finset.disjoint_left.mpr fun i hi_in hi_out => ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi_out).right).right
      (Finset.mem_filter.mp hi_in).right
  have hunion : I_in ∪ I_out = univ := by
    ext i
    simp only [Finset.mem_union, I_in, I_out, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, iff_true]
    by_cases hi : endpt i ∈ T'
    · exact Or.inl hi
    · exact Or.inr ⟨(hendpt i).left, hi⟩
  have hsum : I_in.card + I_out.card = T.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hI_out_eq :
      I_out = (T \ T').biUnion (fun u => univ.filter fun i => (P i).getLast? = some u) := by
    ext i
    simp only [I_out, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hi
      exact ⟨endpt i, hi, (hendpt i).right.getLast?_eq⟩
    · rintro ⟨u, hu, hlast⟩
      have heq : endpt i = u := Option.some.inj ((hendpt i).right.getLast?_eq.symm.trans hlast)
      exact heq ▸ hu
  have hI_out_le : I_out.card ≤ (T \ T').card := by
    rw [hI_out_eq]
    calc ((T \ T').biUnion (fun u => univ.filter fun i => (P i).getLast? = some u)).card
        ≤ ∑ u ∈ T \ T', (univ.filter fun i => (P i).getLast? = some u).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ T \ T', 1 := by
          refine Finset.sum_le_sum fun u hu => ?_
          obtain ⟨huT, huT'⟩ := Finset.mem_sdiff.mp hu
          exact huniq u huT (fun hut => huT' (hut ▸ ht))
      _ = (T \ T').card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_sdiff : (T \ T').card = T.card - T'.card := Finset.card_sdiff_of_subset hT'
  have hT'_le_T : T'.card ≤ T.card := Finset.card_le_card hT'
  dsimp only [I_in] at hsum
  omega

/-- **Lemma A.9** (Appendix A, Compact connectivity implies local connectivity to subsets): if a
non-terminal `v ∉ T` is compact-connected to a terminal `t ∈ T`, then `v` is locally connected to
every subset `T' ⊆ T` containing `t`. -/
theorem lemma_A_9 [DecidableEq V] (G : Digraph V) (T T' : Finset V) {v t : V}
    (hT' : T' ⊆ T) (ht : t ∈ T') (hcomp : IsCompactConnected G T t v) :
    IsLocallyConnected G T T' v := by
  obtain ⟨hv, hcase⟩ := hcomp
  rcases hcase with hadj | ⟨P, hP, huniq⟩
  · exact ⟨hv, Or.inl ⟨t, ht, hadj⟩⟩
  · choose endpt hendpt using hP.left
    let I_in : Finset (Fin T.card) := univ.filter fun i => endpt i ∈ T'
    have hle : T'.card ≤ I_in.card := card_paths_ending_in_subset hT' ht huniq hendpt
    let f : Fin T'.card → Fin T.card := fun j => (I_in.equivFin.symm (Fin.castLE hle j)).1
    have hfinj : Function.Injective f := by
      intro a b hab
      exact Fin.castLE_injective hle (I_in.equivFin.symm.injective (Subtype.ext hab))
    refine ⟨hv, Or.inr ⟨fun j => P (f j), ?_, ?_⟩⟩
    · intro j
      have hf_mem : f j ∈ I_in := (I_in.equivFin.symm (Fin.castLE hle j)).2
      exact ⟨endpt (f j), (Finset.mem_filter.mp hf_mem).right, (hendpt (f j)).right⟩
    · intro a b hab x hxa hxb
      exact hP.right (hfinj.ne hab) x hxa hxb

/-! ### Lemma A.10 and Corollary A.11 -/

/-- In a `k`-`T`-connected graph, every non-terminal is compact-connected to every terminal. -/
private theorem isCompactConnected_of_isKTConnected [DecidableEq V] {G : Digraph V} {T : Finset V}
    {k : ℕ} (hkT : IsKTConnected G T k) {v t : V} (hv : v ∉ T) :
    IsCompactConnected G T t v := by
  obtain ⟨P, hP⟩ := exists_isDisjointTerminalPaths_terminalConnectivity G T v
  have hlen : terminalConnectivity G T v = T.card := by
    rw [hkT.right v hv, hkT.left]
  let Q : Fin T.card → List V := fun i => P (Fin.cast hlen.symm i)
  refine ⟨hv, Or.inr ⟨Q, ⟨?_, ?_⟩, ?_⟩⟩
  · intro i
    obtain ⟨u, hu⟩ := hP.isTerminalPath (Fin.cast hlen.symm i)
    exact ⟨u, hu.mem_terminals, hu⟩
  · intro i j hij x hxi hxj
    exact Or.inl (hP.eq_of_mem (fun h => hij (Fin.cast_injective hlen.symm h)) x hxi hxj)
  · intro t' _ _
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    by_contra hne
    have h1 := (Finset.mem_filter.mp hi).right
    have h2 := (Finset.mem_filter.mp hj).right
    exact hP.ends_ne (fun h => hne (Fin.cast_injective hlen.symm h)) (h1.trans h2.symm)

/-- **Lemma A.10** (Appendix A, Comparing local, compact, and `k`-`T`-connectivity): for capacities
`c` with `∑_{t ∈ T} c_t = |V| - |T|`,
1. `k`-`T`-connectivity implies the compact connectivity condition, and
2. the compact connectivity condition implies the local connectivity condition. -/
theorem lemma_A_10 [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (k : ℕ)
    (c : V → ℕ) (hc : ∑ t ∈ T, c t = Fintype.card V - T.card) :
    (IsKTConnected G T k → SatisfiesCompactConnectivityCondition G T c) ∧
      (SatisfiesCompactConnectivityCondition G T c →
        SatisfiesLocalConnectivityCondition G T c) := by
  constructor
  · intro hkT
    refine ⟨hc, fun T' hT' => ?_⟩
    rcases T'.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · simp only [Finset.sum_empty, Nat.zero_le]
    · have hsub : univ \ T ⊆ T'.biUnion (compactSet G T) := by
        intro v hv
        have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).right
        exact Finset.mem_biUnion.mpr ⟨t₀, ht₀,
          mem_compactSet_iff.mpr (isCompactConnected_of_isKTConnected hkT hvT)⟩
      calc ∑ t ∈ T', c t ≤ ∑ t ∈ T, c t := Finset.sum_le_sum_of_subset hT'
        _ = Fintype.card V - T.card := hc
        _ = (univ \ T).card := (card_univ_sdiff_eq T).symm
        _ ≤ (T'.biUnion (compactSet G T)).card := Finset.card_le_card hsub
  · intro hcomp
    refine ⟨hcomp.left, fun T' hT' => ?_⟩
    have hsub : T'.biUnion (compactSet G T) ⊆ localSet G T T' := by
      intro v hv
      obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.mp hv
      exact mem_localSet_iff.mpr (lemma_A_9 G T T' hT' ht (mem_compactSet_iff.mp hvt))
    exact (hcomp.right T' hT').trans (Finset.card_le_card hsub)

/-- **Corollary A.11** (Appendix A): if `G` satisfies the compact connectivity condition with
respect to `T` and `c`, then there exists a partition `⟨V_t⟩_{t ∈ T}` of `V` into parts connected
to their terminals with `|V_t \ {t}| = c_t` for every `t ∈ T`. -/
theorem corollary_A_11 {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c : V → ℕ)
    (hcomp : SatisfiesCompactConnectivityCondition G T c) :
    ∃ part : V → V, IsConnectedPartition G T part ∧
      ∀ t ∈ T, ((partOf part t).erase t).card = c t := by
  have hloc : SatisfiesLocalConnectivityCondition G T c :=
    (lemma_A_10 G T T.card c hcomp.left).right hcomp
  have hc : ∑ t ∈ T, c t = (univ \ T).card := by
    rw [card_univ_sdiff_eq, hcomp.left]
  exact LocalConnectivity.theorem_7 V G T c hc hloc

/-! ### Lemmas A.13 and A.14: Compact connectivity implies essentiality -/

/-- A pre-terminal `v ∉ T` with an outgoing edge to `t ∈ T` has `t` essential for `v`. -/
private theorem isEssential_of_adj [Finite V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {v t : V} (hv : v ∉ T) (ht : t ∈ T) (hadj : G.Adj v t) :
    IsEssential G T t v := by
  have : Fintype V := Fintype.ofFinite V
  have hC : (tightestMinCut G T v).Separates G T v := (tightestMinCut_isMinCut G T hv).left
  have htS : t ∈ (tightestMinCut G T v).S := by
    rcases hC.cover t with htL | htS | htR
    · exact absurd hadj (hC.no_edge v hC.mem_R t htL)
    · exact htS
    · exact absurd htR (Finset.disjoint_left.mp hC.disjoint_T_R ht)
  exact (lemma_3_1 G T hv ht).mpr htS

/-- Any vertex in `T` belonging to a terminal path `p` to `u` must be `u` itself. -/
private theorem eq_end_of_mem_of_mem_terminals {G : Digraph V} {T : Finset V} {v u x : V}
    {p : List V} (hp : IsTerminalPath G T v u p) (hxp : x ∈ p) (hxT : x ∈ T) :
    x = u := by
  rcases hp.mem_dropLast_or_eq hxp with hdl | rfl
  · exact absurd hxT (hp.not_mem_terminals_dropLast x hdl)
  · rfl

/-- If `P` witnesses compact connectivity of `v` to `t` and a cut `C` separating `v` from `T` does
not contain `t` in its separator, then `P` hits `C.S` in `|T|` distinct vertices. -/
private theorem card_terminals_le_cut_size_of_compact [DecidableEq V] {G : Digraph V}
    {T : Finset V} {v t : V} {P : Fin T.card → List V} {C : Cut V}
    (hC : C.Separates G T v) (ht_notS : t ∉ C.S)
    (hP : IsInternallyDisjointTerminalPaths G T T v P)
    (huniq : ∀ t' ∈ T, t' ≠ t → (univ.filter fun i => (P i).getLast? = some t').card ≤ 1) :
    T.card ≤ C.size := by
  have hex : ∀ i : Fin T.card, ∃ x ∈ P i, x ∈ C.S := fun i => by
    obtain ⟨u, _, hp⟩ := hP.left i
    exact hC.exists_mem_S_of_isTerminalPath hp
  choose x hxP hxS using hex
  let f : Fin T.card → {y // y ∈ C.S} := fun i => ⟨x i, hxS i⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hxeq : x i = x j := congrArg Subtype.val hij
    rcases hP.right hne (x i) (hxP i) (hxeq ▸ hxP j) with hxv | hxT
    · exact Finset.disjoint_left.mp hC.disjoint_SR (hxS i) (hxv ▸ hC.mem_R)
    · have hne_t : x i ≠ t := fun h => ht_notS (h ▸ hxS i)
      obtain ⟨_, _, hpᵢ⟩ := hP.left i
      obtain ⟨_, _, hpⱼ⟩ := hP.left j
      have hi_end : (P i).getLast? = some (x i) :=
        eq_end_of_mem_of_mem_terminals hpᵢ (hxP i) hxT ▸ hpᵢ.getLast?_eq
      have hj_end : (P j).getLast? = some (x i) :=
        eq_end_of_mem_of_mem_terminals hpⱼ (hxeq ▸ hxP j) hxT ▸ hpⱼ.getLast?_eq
      have hpair : ({i, j} : Finset (Fin T.card)) ⊆
          univ.filter fun m => (P m).getLast? = some (x i) := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
        rcases hm with rfl | rfl
        · exact hi_end
        · exact hj_end
      have hcard2 : 2 ≤ (univ.filter fun m => (P m).getLast? = some (x i)).card :=
        Finset.card_pair hne ▸ Finset.card_le_card hpair
      have hle1 := huniq (x i) hxT hne_t
      omega
  have hcard := Fintype.card_le_of_injective f hfinj
  simpa only [Cut.size, Fintype.card_fin, Fintype.card_coe] using hcard

/-- **Lemma A.13** (Appendix A, Compact connectivity implies essentiality): if a non-terminal
`v ∉ T` is compact-connected to a terminal `t ∈ T`, then `t` is essential for `v`. -/
theorem lemma_A_13 [Finite V] [DecidableEq V] (G : Digraph V) (T : Finset V) {v t : V}
    (ht : t ∈ T) (hcomp : IsCompactConnected G T t v) :
    IsEssential G T t v := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hv, hcase⟩ := hcomp
  rcases hcase with hadj | ⟨P, hP, huniq⟩
  · exact isEssential_of_adj hv ht hadj
  · by_contra hnot_ess
    have hCmin : (tightestMinCut G T v).IsMinCut G T v := tightestMinCut_isMinCut G T hv
    have ht_notS : t ∉ (tightestMinCut G T v).S := fun htS =>
      hnot_ess ((lemma_3_1 G T hv ht).mpr htS)
    have hge : T.card ≤ terminalConnectivity G T v :=
      (card_terminals_le_cut_size_of_compact hCmin.left ht_notS hP huniq).trans hCmin.right.le
    have hle : terminalConnectivity G T v ≤ T.card := terminalConnectivity_le_card_terminals G T v
    have hrem_le : terminalConnectivity (removeVertex G t) (T.erase t) v ≤ (T.erase t).card :=
      terminalConnectivity_le_card_terminals (removeVertex G t) (T.erase t) v
    have hrem_ge : terminalConnectivity G T v ≤
        terminalConnectivity (removeVertex G t) (T.erase t) v + 1 :=
      terminalConnectivity_le_removeVertex_add_one G T hv ht
    have her : (T.erase t).card + 1 = T.card := Finset.card_erase_add_one ht
    exact hnot_ess ⟨hv, ht, by omega⟩

/-- **Lemma A.14** (Appendix A, Compact connectivity condition implies the Flow-Essential
Assignment Condition): if `G` satisfies the compact connectivity condition with respect to `T` and
`c`, then `G` satisfies the Flow-Essential Assignment Condition with respect to `T` and `c`. -/
theorem lemma_A_14 [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (c : V → ℕ)
    (hcomp : SatisfiesCompactConnectivityCondition G T c) :
    SatisfiesFlowEssentialAssignmentCondition G T c := by
  obtain ⟨σ, hσ⟩ := (lemma_A_8 G T c hcomp.left).mp hcomp
  exact ⟨σ, fun v hv => lemma_A_13 G T (hσ.mem_terminals v hv) (hσ.isCompactConnected v hv),
    hσ.card_assignedTo⟩

end Papers.arxiv_2608_30945

end
