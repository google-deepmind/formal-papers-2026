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

public import Papers.arxiv_2611_05981.Geometry

/-!
# Auxiliary cores

The directed graph of Definition 8.3 is represented by its edge predicate. The greatest
core is the union of all admissible subsets. The least outgoing-closed extension used
in a core jump is an intersection. Both constructions refer to the original set of
forced disagreements when computing exceptional clauses.
-/

namespace Papers.arxiv_2611_05981

public section

namespace AuxiliaryCore

open Finset

variable {n m : ℕ} {F : Formula n m} {x : Assignment n}
  {W W' K S A B : Finset (Fin n)} {u v : Fin n} {j : Fin m}

/-- The variables with no clause forcing them at `x`. -/
def unforced (F : Formula n m) (x : Assignment n) : Finset (Fin n) :=
  univ.filter fun v => ∀ j, ¬ Forces (F j) x v

@[simp] theorem mem_unforced : v ∈ unforced F x ↔ ∀ j, ¬ Forces (F j) x v := by
  simp [unforced]

/-- Definition 8.3. An edge records a second forced variable that can repair a clause. -/
@[expose] def Arc (F : Formula n m) (x : Assignment n) (u v : Fin n) : Prop :=
  u ≠ v ∧ v ∉ unforced F x ∧ ∃ j, Forces (F j) x u ∧ v ∈ (F j).vars

open scoped Classical in
/-- Sources in the induced directed graph, including isolated vertices. -/
noncomputable def sources (F : Formula n m) (x : Assignment n) (W : Finset (Fin n)) :
    Finset (Fin n) :=
  W.filter fun v => ∀ u ∈ W, ¬ Arc F x u v

open scoped Classical in
theorem mem_sources : v ∈ sources F x W ↔ v ∈ W ∧ ∀ u ∈ W, ¬ Arc F x u v :=
  mem_filter

/-- Outgoing closure relative to the subgraph induced by `W`. -/
@[expose] def Closed (F : Formula n m) (x : Assignment n) (W A : Finset (Fin n)) : Prop :=
  A ⊆ W ∧ ∀ u ∈ A, ∀ v ∈ W, Arc F x u v → v ∈ A

/-- Definition 8.3. All true literals are in the enlarged set, as are at least three
distinct variables of the clause. -/
@[expose] def Exceptional (F : Formula n m) (x : Assignment n) (W : Finset (Fin n))
    (j : Fin m) : Prop :=
  sat (F j) x ⊆ unforced F x ∪ W ∧ 3 ≤ ((F j).vars ∩ (unforced F x ∪ W)).card

open scoped Classical in
/-- The set denoted by `W_{≥3}` in the paper. -/
noncomputable def exceptionalSet (F : Formula n m) (x : Assignment n) (W : Finset (Fin n)) :
    Finset (Fin n) :=
  W.filter fun v => ∃ j, Exceptional F x W j ∧ v ∈ (F j).vars

open scoped Classical in
theorem mem_exceptionalSet : v ∈ exceptionalSet F x W ↔
    v ∈ W ∧ ∃ j, Exceptional F x W j ∧ v ∈ (F j).vars :=
  mem_filter

/-- A candidate for the auxiliary core. -/
def Admissible (F : Formula n m) (x : Assignment n) (W K : Finset (Fin n)) : Prop :=
  K ⊆ W ∧ ∀ v ∈ K, v ∈ exceptionalSet F x W ∨ ∃ u ∈ K, Arc F x u v

open scoped Classical in
/-- Definition 8.3. The largest admissible subset of `W`. -/
noncomputable def core (F : Formula n m) (x : Assignment n) (W : Finset (Fin n)) :
    Finset (Fin n) :=
  univ.filter fun v => ∃ K, Admissible F x W K ∧ v ∈ K

theorem mem_core : v ∈ core F x W ↔ ∃ K, Admissible F x W K ∧ v ∈ K := by
  simp [core]

theorem Admissible.subset_core (h : Admissible F x W K) : K ⊆ core F x W :=
  fun _ hv => mem_core.mpr ⟨K, h, hv⟩

theorem core_subset : core F x W ⊆ W := by
  intro v hv
  obtain ⟨K, hK, hvK⟩ := mem_core.mp hv
  exact hK.1 hvK

theorem core_admissible : Admissible F x W (core F x W) := by
  refine ⟨core_subset, fun v hv => ?_⟩
  obtain ⟨K, hK, hvK⟩ := mem_core.mp hv
  rcases hK.2 _ hvK with he | ⟨u, hu, h⟩
  · exact Or.inl he
  · exact Or.inr ⟨u, hK.subset_core hu, h⟩

theorem exceptionalSet_subset_core : exceptionalSet F x W ⊆ core F x W := by
  apply Admissible.subset_core
  exact ⟨fun _ hv => (mem_exceptionalSet.mp hv).1, fun _ hv => Or.inl hv⟩

theorem core_closed : Closed F x W (core F x W) := by
  refine ⟨core_subset, fun u hu v hv h => ?_⟩
  suffices h' : Admissible F x W (insert v (core F x W)) from
    h'.subset_core (mem_insert_self _ _)
  refine ⟨insert_subset hv core_subset, fun w hw => ?_⟩
  rcases mem_insert.mp hw with rfl | hw'
  · exact Or.inr ⟨u, mem_insert_of_mem hu, h⟩
  rcases core_admissible.2 w hw' with he | ⟨a, ha, harc⟩
  · exact Or.inl he
  · exact Or.inr ⟨a, mem_insert_of_mem ha, harc⟩

/-- The remaining directed graph is acyclic, in the finite source characterization. -/
theorem residual_has_source (hA : A ⊆ W \ core F x W) (hn : A.Nonempty) :
    (sources F x A).Nonempty := by
  by_contra hnone
  have hadm : Admissible F x W A := by
    refine ⟨fun _ hv => (mem_sdiff.mp (hA hv)).1, fun v hv => Or.inr ?_⟩
    by_contra! h
    exact hnone ⟨v, mem_sources.mpr ⟨hv, h⟩⟩
  obtain ⟨v, hv⟩ := hn
  exact (mem_sdiff.mp (hA hv)).2 (hadm.subset_core hv)

/-- Exceptional clauses stay exceptional if all their variables in the old set remain. -/
theorem Exceptional.transfer (h : Exceptional F x W j) (hkeep : (F j).vars ∩ W ⊆ S) :
    Exceptional F x S j := by
  have hsub : (F j).vars ∩ (unforced F x ∪ W) ⊆ (F j).vars ∩ (unforced F x ∪ S) := by
    intro v hv
    obtain ⟨hvj, hm⟩ := mem_inter.mp hv
    refine mem_inter.mpr ⟨hvj, ?_⟩
    rcases mem_union.mp hm with hu | hw
    · exact mem_union_left _ hu
    · exact mem_union_right _ (hkeep (mem_inter.mpr ⟨hvj, hw⟩))
  refine ⟨fun v hv => ?_, h.2.trans (card_le_card hsub)⟩
  exact (mem_inter.mp (hsub (mem_inter.mpr ⟨(mem_sat.mp hv).1, h.1 hv⟩))).2

theorem exceptionalSet_eq (hSW : S ⊆ W) (hcore : core F x W ⊆ S) :
    exceptionalSet F x S = exceptionalSet F x W := by
  ext v
  constructor
  · intro h
    obtain ⟨hv, j, hj, hvj⟩ := mem_exceptionalSet.mp h
    exact mem_exceptionalSet.mpr
      ⟨hSW hv, j, hj.transfer (inter_subset_right.trans hSW), hvj⟩
  · intro h
    obtain ⟨_, j, hj, hvj⟩ := mem_exceptionalSet.mp h
    refine mem_exceptionalSet.mpr
      ⟨hcore (exceptionalSet_subset_core h), j, hj.transfer ?_, hvj⟩
    intro u hu
    obtain ⟨huj, huW⟩ := mem_inter.mp hu
    exact hcore (exceptionalSet_subset_core (mem_exceptionalSet.mpr ⟨huW, j, hj, huj⟩))

theorem closed_union (hA : Closed F x (W \ core F x W) A) :
    Closed F x W (core F x W ∪ A) := by
  refine ⟨union_subset core_subset (fun _ hv => (mem_sdiff.mp (hA.1 hv)).1), ?_⟩
  intro u hu v hv h
  rcases mem_union.mp hu with huc | hua
  · exact mem_union_left _ (core_closed.2 _ huc _ hv h)
  by_cases hvc : v ∈ core F x W
  · exact mem_union_left _ hvc
  exact mem_union_right _ (hA.2 _ hua _ (mem_sdiff.mpr ⟨hv, hvc⟩) h)

/-- Flip the indicated coordinates, including any chosen unforced variables. -/
@[expose] def flipSet (x : Assignment n) (S : Finset (Fin n)) : Assignment n :=
  fun v => if v ∈ S then !x v else x v

/-- A violated clause has had all its previously true variables flipped, and only those. -/
theorem violation_iff {C : Clause n} :
    ¬ (sat C (flipSet x S)).Nonempty ↔ C.vars ∩ S = sat C x := by
  constructor
  · intro h
    ext v
    rw [mem_inter, mem_sat]
    apply and_congr_right
    intro hv
    have ht : flipSet x S v ≠ C.sign v := fun he => h ⟨v, mem_sat.mpr ⟨hv, he⟩⟩
    by_cases hs : v ∈ S
    · simpa [flipSet, hs] using ht
    · simpa [flipSet, hs] using ht
  · rintro he ⟨v, hv⟩
    obtain ⟨hvj, htrue⟩ := mem_sat.mp hv
    have hm : v ∈ S ↔ x v = C.sign v := by
      have hiff := Finset.ext_iff.mp he v
      simpa [hvj] using hiff
    by_cases hs : v ∈ S
    · simp [flipSet, hs, ← hm.mp hs] at htrue
    · exact hs (hm.mpr (by simpa [flipSet, hs] using htrue))

/-- Restoring deleted variables never newly violates a clause. -/
theorem trim_violation (hx : Satisfies F univ x) (hW : ∀ v ∈ W, v ∉ unforced F x)
    (hB : B ⊆ unforced F x) (hS : Closed F x W S) (hcore : core F x W ⊆ S)
    (h : ¬ (sat (F j) (flipSet x (S ∪ B))).Nonempty) :
    ¬ (sat (F j) (flipSet x (W ∪ B))).Nonempty := by
  have he := violation_iff.mp h
  have hsub : sat (F j) x ⊆ unforced F x ∪ W := by
    rw [← he]
    exact inter_subset_right.trans
      (union_subset (hS.1.trans subset_union_right) (hB.trans subset_union_left))
  apply violation_iff.mpr
  refine Subset.antisymm ?_ ?_
  · intro v hv
    obtain ⟨hvj, hw⟩ := mem_inter.mp hv
    by_contra hn
    have hout : v ∉ S ∪ B := fun hm => hn (he ▸ mem_inter.mpr ⟨hvj, hm⟩)
    have hvW : v ∈ W := (mem_union.mp hw).resolve_right (fun hb => hout (mem_union_right _ hb))
    have hvS : v ∉ S := fun hs => hout (mem_union_left _ hs)
    by_cases htwo : 2 ≤ (sat (F j) x).card
    · have hinc : insert v (sat (F j) x) ⊆ (F j).vars ∩ (unforced F x ∪ W) := by
        refine insert_subset (mem_inter.mpr ⟨hvj, mem_union_right _ hvW⟩) ?_
        exact fun _ hu => mem_inter.mpr ⟨(mem_sat.mp hu).1, hsub hu⟩
      have hcard := card_le_card hinc
      rw [card_insert_of_notMem hn] at hcard
      have hex : Exceptional F x W j := ⟨hsub, by omega⟩
      exact hvS (hcore (exceptionalSet_subset_core
        (mem_exceptionalSet.mpr ⟨hvW, j, hex, hvj⟩)))
    · have hpos := card_pos.mpr (hx j (mem_univ _))
      obtain ⟨u, hforce⟩ := card_eq_one.mp (show (sat (F j) x).card = 1 by omega)
      have hu : u ∈ sat (F j) x := hforce.symm ▸ mem_singleton_self u
      have huB : u ∉ B := fun hb => mem_unforced.mp (hB hb) j hforce
      have huS : u ∈ S := (mem_union.mp (mem_inter.mp (he.symm ▸ hu)).2).resolve_right huB
      have hne : u ≠ v := fun huv => hn (huv ▸ hu)
      exact hvS (hS.2 u huS v hvW ⟨hne, hW v hvW, j, hforce, hvj⟩)
  · rw [← he]
    exact inter_subset_inter (Subset.refl _)
      (union_subset (hS.1.trans subset_union_left) subset_union_right)

/-- Lemma 8.5. The trimmed disagreement set has no more violated clause occurrences. Its
nonexceptional sources are all sources of the residual induced subgraph on `A`. -/
theorem closed_trimming (hx : Satisfies F univ x) (hW : ∀ v ∈ W, v ∉ unforced F x)
    (hB : B ⊆ unforced F x) (hA : Closed F x (W \ core F x W) A) :
    energy F (flipSet x ((core F x W ∪ A) ∪ B)) ≤ energy F (flipSet x (W ∪ B)) ∧
    sources F x (core F x W ∪ A) \ exceptionalSet F x (core F x W ∪ A) ⊆ sources F x A := by
  have hcl := closed_union hA
  constructor
  · apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, trim_violation hx hW hB hcl subset_union_left
      (mem_filter.mp hj).2⟩
  · rw [exceptionalSet_eq hcl.1 subset_union_left]
    intro v hv
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hv
    obtain ⟨hm, hsrc⟩ := mem_sources.mp hs
    have hnc : v ∉ core F x W := by
      intro hc
      obtain ⟨u, hu, ha⟩ := (core_admissible.2 v hc).resolve_left hn
      exact hsrc u (mem_union_left _ hu) ha
    exact mem_sources.mpr ⟨(mem_union.mp hm).resolve_left hnc,
      fun u hu => hsrc u (mem_union_right _ hu)⟩

open scoped Classical in
/-- The least outgoing-closed set containing `K ⊆ W`, defined by intersection. -/
noncomputable def closure (F : Formula n m) (x : Assignment n) (W K : Finset (Fin n)) :
    Finset (Fin n) :=
  W.filter fun v => ∀ A, Closed F x W A → K ⊆ A → v ∈ A

open scoped Classical in
theorem mem_closure : v ∈ closure F x W K ↔
    v ∈ W ∧ ∀ A, Closed F x W A → K ⊆ A → v ∈ A := mem_filter

theorem closure_closed : Closed F x W (closure F x W K) := by
  refine ⟨fun _ hv => (mem_closure.mp hv).1, fun u hu v hv h => ?_⟩
  exact mem_closure.mpr ⟨hv, fun A hA hK => hA.2 _ ((mem_closure.mp hu).2 A hA hK) _ hv h⟩

theorem subset_closure (h : K ⊆ W) : K ⊆ closure F x W K :=
  fun _ hv => mem_closure.mpr ⟨h hv, fun _ _ hK => hK hv⟩

/-- Deleting a source from a closed set leaves it closed. Consequently, any source of a
least closed extension already belongs to the initial set. -/
theorem sources_closure_subset (hk : K ⊆ W) : sources F x (closure F x W K) ⊆ K := by
  intro v hv
  obtain ⟨hm, hs⟩ := mem_sources.mp hv
  by_contra hvK
  have hcl : Closed F x W ((closure F x W K).erase v) := by
    refine ⟨(erase_subset _ _).trans closure_closed.1, ?_⟩
    intro a ha b hb h
    have ha' := (mem_erase.mp ha).2
    exact mem_erase.mpr ⟨fun he => hs a ha' (he ▸ h), closure_closed.2 a ha' b hb h⟩
  apply notMem_erase v (closure F x W K)
  refine (mem_closure.mp hm).2 _ hcl ?_
  intro u hu
  exact mem_erase.mpr ⟨fun he => hvK (he ▸ hu), subset_closure hk hu⟩

/-- The set `A₀` in Lemma 8.6, an outgoing-closed subset of the old residual graph. -/
noncomputable def jumpSet (F : Formula n m) (x : Assignment n) (W W' : Finset (Fin n)) :
    Finset (Fin n) :=
  closure F x (W \ core F x W) ((core F x W' ∩ W) \ core F x W)

theorem jumpSet_closed : Closed F x (W \ core F x W) (jumpSet F x W W') :=
  closure_closed

theorem seed_subset : (core F x W' ∩ W) \ core F x W ⊆ W \ core F x W := by
  intro v hv
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨(mem_inter.mp hm).2, hn⟩

theorem jumpSet_cover : core F x W' ∩ W ⊆ core F x W ∪ jumpSet F x W W' := by
  intro v hv
  by_cases hc : v ∈ core F x W
  · exact mem_union_left _ hc
  exact mem_union_right _ (subset_closure seed_subset (mem_sdiff.mpr ⟨hv, hc⟩))

/-- Lemma 8.6. The additive form of the size bound avoids truncated subtraction. The
conclusion remains true without requiring that the base assignment is a solution. -/
theorem core_jump (F : Formula n m) (x : Assignment n) (W W' : Finset (Fin n)) :
    (core F x W').card ≤ (core F x W ∪ jumpSet F x W W').card + (W' \ W).card ∧
    ∀ z ∈ sources F x (jumpSet F x W W'), z ∉ W' \ W ∧
      ∃ j, z ∈ (F j).vars ∧ ∃ u ∈ W' \ W, u ∈ (F j).vars := by
  constructor
  · refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro v hv
    by_cases hm : v ∈ W
    · exact mem_union_left _ (jumpSet_cover (mem_inter.mpr ⟨hv, hm⟩))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨core_subset hv, hm⟩)
  intro z hz
  have hseed := sources_closure_subset seed_subset hz
  obtain ⟨hm, hnc⟩ := mem_sdiff.mp hseed
  obtain ⟨hnew, hold⟩ := mem_inter.mp hm
  refine ⟨fun h => (mem_sdiff.mp h).2 hold, ?_⟩
  rcases core_admissible.2 z hnew with he | ⟨u, hu, harc⟩
  · obtain ⟨_, j, hj, hzj⟩ := mem_exceptionalSet.mp he
    refine ⟨j, hzj, ?_⟩
    by_contra! hn
    have hkeep : (F j).vars ∩ W' ⊆ W := by
      intro u h
      obtain ⟨huj, hu'⟩ := mem_inter.mp h
      by_contra hnot
      exact hn u (mem_sdiff.mpr ⟨hu', hnot⟩) huj
    exact hnc (exceptionalSet_subset_core
      (mem_exceptionalSet.mpr ⟨hold, j, hj.transfer hkeep, hzj⟩))
  · have hnot : u ∉ W := by
      intro huW
      rcases mem_union.mp (jumpSet_cover (W := W) (mem_inter.mpr ⟨hu, huW⟩)) with hc | ha
      · exact hnc (core_closed.2 _ hc _ hold harc)
      · exact (mem_sources.mp hz).2 u ha harc
    obtain ⟨j, hj, hzj⟩ := harc.2.2
    have huj : u ∈ sat (F j) x := hj.symm ▸ mem_singleton_self u
    exact ⟨j, hzj, u, mem_sdiff.mpr ⟨core_subset hu, hnot⟩, (mem_sat.mp huj).1⟩

/-- A two-cycle of binary clauses realizes a genuine jump. The old singleton has no
core, the new core has both variables, and trimming the old singleton to its empty
core strictly lowers the energy. -/
theorem exists_nontrivial :
    ∃ (G : Formula 2 2) (z : Assignment 2),
      Satisfies G univ z ∧ (∀ v, v ∉ unforced G z) ∧
      core G z {0} = ∅ ∧ core G z univ = univ ∧
      sources G z (jumpSet G z {0} univ) = {0} ∧
      Closed G z ({0} \ core G z {0}) ∅ ∧
      energy G (flipSet z (core G z {0})) < energy G (flipSet z {0}) := by
  let G : Formula 2 2 := fun j => ⟨univ, fun v => decide (v = j)⟩
  let z : Assignment 2 := fun _ => true
  have hf (j : Fin 2) : Forces (G j) z j := by
    ext v
    simp [G, z]
  have hx : Satisfies G univ z := fun j _ => ⟨j, by simp [G, z]⟩
  have hu (v : Fin 2) : v ∉ unforced G z := fun h => mem_unforced.mp h v (hf v)
  have hsmall : core G z {0} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    have hv0 := mem_singleton.mp (core_subset hv)
    rcases core_admissible.2 v hv with he | ⟨w, hw, harc⟩
    · obtain ⟨_, j, hj, _⟩ := mem_exceptionalSet.mp he
      have hn := hj.2.trans (card_le_univ _)
      simp at hn
    · exact harc.1 ((mem_singleton.mp (core_subset hw)).trans hv0.symm)
  have hfull : core G z univ = univ := by
    refine Subset.antisymm (subset_univ _) (Admissible.subset_core ?_)
    refine ⟨Subset.refl _, fun v _ => Or.inr ?_⟩
    let w : Fin 2 := if v = 0 then 1 else 0
    have hw : w ≠ v := by unfold w; split <;> omega
    exact ⟨w, mem_univ _, hw, hu v, w, hf w, mem_univ _⟩
  have hjump : jumpSet G z {0} univ = {0} := by
    refine Subset.antisymm (jumpSet_closed.1.trans sdiff_subset) ?_
    have h := jumpSet_cover (F := G) (x := z) (W := {0}) (W' := univ)
    simpa [hsmall, hfull] using h
  refine ⟨G, z, hx, hu, hsmall, hfull, ?_, ⟨empty_subset _, by simp⟩, ?_⟩
  · rw [hjump]
    ext v
    rw [mem_sources]
    simp [Arc]
    grind
  · rw [hsmall, show flipSet z ∅ = z by ext; simp [flipSet], energy_eq_zero.mpr hx]
    apply Nat.pos_of_ne_zero
    intro h
    have hn := energy_eq_zero.mp h 0 (mem_univ _)
    apply (violation_iff (C := G 0) (x := z) (S := {0})).mpr _ hn
    simpa [G] using (show sat (G 0) z = {0} from hf 0).symm

end AuxiliaryCore

end

end Papers.arxiv_2611_05981
