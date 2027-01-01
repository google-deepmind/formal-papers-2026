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

public import Papers.arxiv_2611_05981.FindPath
public import PaperLib.Probability.GraphicalModel.FactorGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Complete forcing trees

Use the Levi graph on variable and clause indices for the acyclicity test. Each tree
clause has an oriented incidence pair, with levels increasing by one from parent to child.
Acyclicity prevents an outside clause from containing two tree variables, since removing
one of their incidences would leave its endpoints connected through the tree.
-/

namespace Papers.arxiv_2611_05981

public section

open SimpleGraph BooleanFunction

variable {n m : ℕ}

/-- Definitions 2.1 and 3.1. Factor graph of a subformula restricted to the variables in
`U`. Vertices removed by restriction are retained as isolated vertices. Taking both sets
to be universal gives the full factor graph. -/
def restrictedFactorGraph (F : Formula n m) (I : Finset (Fin m)) (U : Finset (Fin n)) :
    ProbabilityTheory.FactorGraph (Fin n) (Fin m) where
  factorNbrs j := if j ∈ I then (F j).vars ∩ U else ∅
  varNbrs v := I.filter fun j => v ∈ (F j).vars ∩ U
  mem_varNbrs_iff v j := by by_cases h : j ∈ I <;> simp [h]

theorem restrictedFactorGraph_adj {F : Formula n m} {I : Finset (Fin m)} {U : Finset (Fin n)}
    {v : Fin n} {j : Fin m} :
    (restrictedFactorGraph F I U).leviGraph.Adj (.inl v) (.inr j) ↔
      j ∈ I ∧ v ∈ (F j).vars ∧ v ∈ U := by
  by_cases h : j ∈ I <;> simp [restrictedFactorGraph, h]

/-- Definition 3.1. Each clause of the rooted subtree has one parent and one child.
All non-root variables are children exactly once. The level equations ensure the parent
chains reach the root. Values of the maps off the tree are irrelevant. -/
structure ForcingTree (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) where
  /-- Variable vertices. -/
  vars : Finset (Fin n)
  /-- Clause vertices. -/
  clauses : Finset (Fin m)
  /-- Root variable. -/
  root : Fin n
  /-- Variable above a clause. -/
  parent : Fin m → Fin n
  /-- The chosen variable below a clause. -/
  child : Fin m → Fin n
  /-- Depth in variable generations. -/
  level : Fin n → ℕ
  /-- The root belongs to the tree. -/
  root_mem : root ∈ vars
  /-- The root starts at depth zero. -/
  level_root : level root = 0
  /-- Only clauses of the subformula are used. -/
  clauses_sub : clauses ⊆ I
  /-- The parent is a variable of the tree. -/
  parent_mem : ∀ j ∈ clauses, parent j ∈ vars
  /-- The child is a variable of the tree. -/
  child_mem : ∀ j ∈ clauses, child j ∈ vars
  /-- The only true literal of a tree clause is at its parent. -/
  forces : ∀ j ∈ clauses, Forces (F j) x (parent j)
  /-- The clause contains its child. -/
  incident : ∀ j ∈ clauses, child j ∈ (F j).vars
  /-- The child is one variable generation deeper. -/
  level_child : ∀ j ∈ clauses, level (child j) = level (parent j) + 1
  /-- Every non-root variable has exactly one incoming clause. -/
  incoming : ∀ v ∈ vars, v ≠ root → ∃! j, j ∈ clauses ∧ child j = v

namespace ForcingTree

variable {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  (T : ForcingTree F I x)

/-- Definition 3.1. No clause forcing a tree variable has been left out. -/
@[expose] def Complete : Prop :=
  ∀ v ∈ T.vars, ∀ j ∈ I, Forces (F j) x v → j ∈ T.clauses

/-- Definition 3.1. Count only the variable vertices. -/
def size : ℕ := T.vars.card

/-- Definition 3.1. Maximum variable depth. -/
def depth : ℕ := T.vars.sup T.level

private theorem parent_true {j : Fin m} (hj : j ∈ T.clauses) :
    T.parent j ∈ (F j).vars ∧ x (T.parent j) = (F j).sign (T.parent j) := by
  apply mem_sat.mp
  rw [show sat (F j) x = {T.parent j} from T.forces j hj]
  exact Finset.mem_singleton_self _

private theorem child_false {j : Fin m} (hj : j ∈ T.clauses) :
    x (T.child j) ≠ (F j).sign (T.child j) := by
  intro h
  have hm : T.child j ∈ sat (F j) x := mem_sat.mpr ⟨T.incident j hj, h⟩
  rw [show sat (F j) x = {T.parent j} from T.forces j hj] at hm
  have hl := T.level_child j hj
  rw [Finset.mem_singleton.mp hm] at hl
  omega

/-- All the variables remain connected to the root in any graph retaining the tree edges. -/
private theorem reachable_root {G : SimpleGraph (Fin n ⊕ Fin m)}
    (hp : ∀ j ∈ T.clauses, G.Adj (.inl (T.parent j)) (.inr j))
    (hc : ∀ j ∈ T.clauses, G.Adj (.inl (T.child j)) (.inr j))
    (v : Fin n) (hv : v ∈ T.vars) : G.Reachable (.inl v) (.inl T.root) := by
  by_cases hroot : v = T.root
  · subst v
    exact Reachable.refl _
  obtain ⟨j, ⟨hj, hchild⟩, _⟩ := T.incoming v hv hroot
  rw [← hchild]
  exact ((hc j hj).reachable.trans (hp j hj).symm.reachable).trans
    (reachable_root hp hc (T.parent j) (T.parent_mem j hj))
termination_by T.level v
decreasing_by simp [← hchild, T.level_child j hj]

/-- An outside clause meets at most one variable of the tree. -/
theorem outside_unique (ha : (restrictedFactorGraph F I T.vars).leviGraph.IsAcyclic)
    {j : Fin m} (hj : j ∈ I) (hout : j ∉ T.clauses)
    {v w : Fin n} (hv : v ∈ T.vars) (hvj : v ∈ (F j).vars)
    (hw : w ∈ T.vars) (hwj : w ∈ (F j).vars) : v = w := by
  by_contra hne
  let G := (restrictedFactorGraph F I T.vars).leviGraph
  let H := G.deleteEdges {s(.inl v, .inr j)}
  have hadj : G.Adj (.inl v) (.inr j) := restrictedFactorGraph_adj.mpr ⟨hj, hvj, hv⟩
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ha hadj)
  have keep (k : Fin m) (hk : k ∈ T.clauses) (u : Fin n) (hu : u ∈ T.vars)
      (huk : u ∈ (F k).vars) : H.Adj (.inl u) (.inr k) := by
    have hkj : k ≠ j := fun he => hout (he ▸ hk)
    exact deleteEdges_adj.mpr
      ⟨restrictedFactorGraph_adj.mpr ⟨T.clauses_sub hk, huk, hu⟩, by simp [hkj]⟩
  have reach := T.reachable_root (G := H)
    (fun k hk => keep k hk _ (T.parent_mem k hk) (T.parent_true hk).1)
    (fun k hk => keep k hk _ (T.child_mem k hk) (T.incident k hk))
  have hw' : H.Adj (.inl w) (.inr j) := deleteEdges_adj.mpr
    ⟨restrictedFactorGraph_adj.mpr ⟨hj, hwj, hw⟩, by simp [Ne.symm hne]⟩
  exact ((reach v hv).trans (reach w hw).symm).trans hw'.reachable

/-- Completeness guarantees a true literal outside the tree in every outside clause. -/
theorem outside_true (hx : Satisfies F I x) (hcomp : T.Complete)
    (ha : (restrictedFactorGraph F I T.vars).leviGraph.IsAcyclic)
    {j : Fin m} (hj : j ∈ I) (hout : j ∉ T.clauses) :
    ∃ v ∈ sat (F j) x, v ∉ T.vars := by
  by_contra! h
  obtain ⟨v, hv⟩ := hx j hj
  apply hout
  apply hcomp v (h v hv) j hj
  refine Finset.ext fun w => ?_
  rw [Finset.mem_singleton]
  exact ⟨fun hw => T.outside_unique ha hj hout (h w hw) (mem_sat.mp hw).1
    (h v hv) (mem_sat.mp hv).1, fun he => he.symm ▸ hv⟩

/-! The list `w` records the variables still to be flipped. -/

private def stage (w : List (Fin n)) : Assignment n :=
  fun v => if v ∈ T.vars ∧ v ∉ w then !x v else x v

private theorem stage_satisfies (hx : Satisfies F I x) (hcomp : T.Complete)
    (ha : (restrictedFactorGraph F I T.vars).leviGraph.IsAcyclic)
    (w : List (Fin n)) (hclosed : ∀ j ∈ T.clauses, T.child j ∈ w → T.parent j ∈ w) :
    Satisfies F I (T.stage w) := by
  intro j hj
  by_cases ht : j ∈ T.clauses
  · by_cases hp : T.parent j ∈ w
    · refine ⟨T.parent j, mem_sat.mpr ⟨(T.parent_true ht).1, ?_⟩⟩
      simp [stage, hp, (T.parent_true ht).2]
    · have hc : T.child j ∉ w := mt (hclosed j ht) hp
      refine ⟨T.child j, mem_sat.mpr ⟨T.incident j ht, ?_⟩⟩
      simpa [stage, hc, T.child_mem j ht] using Bool.not_eq_iff.mpr (T.child_false ht)
  · obtain ⟨v, hv, hout⟩ := T.outside_true hx hcomp ha hj ht
    refine ⟨v, mem_sat.mpr ⟨(mem_sat.mp hv).1, ?_⟩⟩
    simp [stage, hout, (mem_sat.mp hv).2]

private theorem flip_stage {v : Fin n} {w : List (Fin n)} (hv : v ∈ T.vars) (hw : v ∉ w) :
    flipCoord v (T.stage (v :: w)) = T.stage w := by
  funext u
  by_cases he : u = v
  · subst u
    simp [stage, hv, hw]
  · rw [flipCoord_of_ne _ he]
    simp [stage, he]

private theorem stage_path (hx : Satisfies F I x) (hcomp : T.Complete)
    (ha : (restrictedFactorGraph F I T.vars).leviGraph.IsAcyclic)
    (w : List (Fin n)) (hsub : ∀ v ∈ w, v ∈ T.vars) (hnd : w.Nodup)
    (hsort : w.Pairwise fun u v => T.level v ≤ T.level u)
    (hclosed : ∀ j ∈ T.clauses, T.child j ∈ w → T.parent j ∈ w) :
    SatisfyingPath F I (T.stage w) (T.stage []) w := by
  induction w with
  | nil => exact .nil (T.stage_satisfies hx hcomp ha [] hclosed)
  | cons v w ih =>
    obtain ⟨hvw, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hmax, hs⟩ := List.pairwise_cons.mp hsort
    refine .cons v (T.stage_satisfies hx hcomp ha _ hclosed) ?_
    rw [T.flip_stage (hsub v List.mem_cons_self) hvw]
    refine ih (fun u hu => hsub u (List.mem_cons_of_mem v hu)) hnd' hs ?_
    intro j hj hc
    rcases List.mem_cons.mp (hclosed j hj (List.mem_cons_of_mem v hc)) with hp | hp
    · have hle := hmax _ hc
      rw [T.level_child j hj, hp] at hle
      omega
    · exact hp

/-- A non-increasing depth order always exists, including when some depths coincide. -/
theorem exists_order :
    ∃ w : List (Fin n), w.Nodup ∧ w.toFinset = T.vars ∧
      w.Pairwise fun u v => T.level v ≤ T.level u := by
  let le := fun u v => decide (T.level v ≤ T.level u)
  refine ⟨T.vars.toList.mergeSort le, T.vars.nodup_toList.mergeSort, ?_, ?_⟩
  · ext v
    rw [List.mem_toFinset, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
  · have h : ∀ a b c, le a b = true → le b c = true → le a c = true := by
      simp only [le, decide_eq_true_eq]
      exact fun _ _ _ hab hbc => hbc.trans hab
    have h' : ∀ a b, (le a b || le b a) = true := by
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    simpa only [le, decide_eq_true_eq] using List.pairwise_mergeSort h h' T.vars.toList

/-- Observation 3.2. Every bottom-up enumeration, with any tie-breaking, yields a satisfying
path of single-variable flips with exactly the prescribed disagreement set. -/
theorem flip_complete_tree (hx : Satisfies F I x) (hcomp : T.Complete)
    (ha : (restrictedFactorGraph F I T.vars).leviGraph.IsAcyclic)
    (w : List (Fin n)) (hnd : w.Nodup) (he : w.toFinset = T.vars)
    (hsort : w.Pairwise fun u v => T.level v ≤ T.level u) :
    ∃ y, Satisfies F I y ∧ SatisfyingPath F I x y w ∧
      w.length = T.size ∧ delta x y = T.vars := by
  have hmem (v : Fin n) : v ∈ w ↔ v ∈ T.vars := by rw [← he, List.mem_toFinset]
  have hinit : T.stage w = x := by
    funext v
    simp [stage, hmem]
  have hpath := T.stage_path hx hcomp ha w (fun v hv => (hmem v).mp hv) hnd hsort
    (fun j hj _ => (hmem _).mpr (T.parent_mem j hj))
  rw [hinit] at hpath
  refine ⟨T.stage [], T.stage_satisfies hx hcomp ha [] (by simp), hpath, ?_, ?_⟩
  · rw [size, ← he, List.toFinset_card_of_nodup hnd]
  · ext v
    by_cases hv : v ∈ T.vars <;> simp [stage, hv]

/-- A binary clause with one true literal gives a two-variable complete forcing tree. -/
theorem exists_nontrivial :
    ∃ (G : Formula 2 1) (z : Assignment 2) (S : ForcingTree G Finset.univ z),
      Satisfies G Finset.univ z ∧ S.Complete ∧
      (restrictedFactorGraph G Finset.univ S.vars).leviGraph.IsAcyclic ∧ S.size = 2 := by
  let G : Formula 2 1 := fun _ => ⟨Finset.univ, fun _ => true⟩
  let z : Assignment 2 := fun i => decide (i = 0)
  let S : ForcingTree G Finset.univ z :=
    { vars := Finset.univ
      clauses := Finset.univ
      root := 0
      parent := fun _ => 0
      child := fun _ => 1
      level := Fin.val
      root_mem := Finset.mem_univ _
      level_root := rfl
      clauses_sub := Finset.Subset.refl _
      parent_mem := fun _ _ => Finset.mem_univ _
      child_mem := fun _ _ => Finset.mem_univ _
      forces := by
        intro j _
        ext i
        simp [G, z]
      incident := fun _ _ => Finset.mem_univ _
      level_child := fun _ _ => rfl
      incoming := by
        intro v _ hv
        exact ⟨0, ⟨Finset.mem_univ _, by omega⟩, fun j _ => Subsingleton.elim _ _⟩ }
  refine ⟨G, z, S, fun j _ => ⟨0, by simp [G, z]⟩, fun _ _ _ _ _ => Finset.mem_univ _, ?_, ?_⟩
  · refine SimpleGraph.IsAcyclic.anti ?_ (isAcyclic_starGraph (.inr (0 : Fin 1)))
    intro u v h
    apply starGraph_adj.mpr
    refine ⟨h.ne, ?_⟩
    cases u with
    | inr j => exact Or.inl (congrArg Sum.inr (Subsingleton.elim j _))
    | inl i =>
      cases v with
      | inr j => exact Or.inr (congrArg Sum.inr (Subsingleton.elim j _))
      | inl k => exact False.elim h
  · simp [size, S]

/-! ### Pruning under clause deletion -/

/-- Keep a variable exactly when its path to the root uses only retained clauses. -/
private inductive Retained (J : Finset (Fin m)) : Fin n → Prop where
  | root : Retained J T.root
  | step (j : Fin m) (hj : j ∈ T.clauses) (hJ : j ∈ J) (hp : Retained J (T.parent j)) :
      Retained J (T.child j)

/-- The pruning argument at the start of the proof of Lemma 3.3. Passing to an arbitrary
subformula preserves the root and completeness while shrinking the tree. In particular,
every forbidden set avoided by the original tree is avoided by the pruned tree. -/
theorem prune (hcomp : T.Complete) {J : Finset (Fin m)} (hJI : J ⊆ I) :
    ∃ S : ForcingTree F J x, S.Complete ∧ S.root = T.root ∧
      S.vars ⊆ T.vars ∧ S.clauses ⊆ T.clauses ∧ S.size ≤ T.size ∧ S.depth ≤ T.depth := by
  classical
  let U := T.vars.filter (T.Retained J)
  let A := T.clauses.filter fun j => j ∈ J ∧ T.Retained J (T.parent j)
  have hU : U ⊆ T.vars := Finset.filter_subset _ _
  have hA : A ⊆ T.clauses := Finset.filter_subset _ _
  have hret (j : Fin m) (hj : j ∈ A) : j ∈ J ∧ T.Retained J (T.parent j) :=
    (Finset.mem_filter.mp hj).2
  let S : ForcingTree F J x :=
    { vars := U
      clauses := A
      root := T.root
      parent := T.parent
      child := T.child
      level := T.level
      root_mem := Finset.mem_filter.mpr ⟨T.root_mem, .root⟩
      level_root := T.level_root
      clauses_sub := fun {j} hj => (hret j hj).1
      parent_mem := fun j hj => Finset.mem_filter.mpr ⟨T.parent_mem j (hA hj), (hret j hj).2⟩
      child_mem := fun j hj => Finset.mem_filter.mpr
        ⟨T.child_mem j (hA hj), .step j (hA hj) (hret j hj).1 (hret j hj).2⟩
      forces := fun j hj => T.forces j (hA hj)
      incident := fun j hj => T.incident j (hA hj)
      level_child := fun j hj => T.level_child j (hA hj)
      incoming := by
        intro v hv hne
        have huniq := T.incoming v (hU hv) hne
        have hvret : T.Retained J v := (Finset.mem_filter.mp hv).2
        cases hvret with
        | root => exact (hne rfl).elim
        | step j hj hJ hp =>
          exact ⟨j, ⟨Finset.mem_filter.mpr ⟨hj, hJ, hp⟩, rfl⟩, fun k hk =>
            huniq.unique ⟨hA hk.1, hk.2⟩ ⟨hj, rfl⟩⟩ }
  refine ⟨S, ?_, rfl, hU, hA, Finset.card_le_card hU, Finset.sup_mono hU⟩
  intro v hv j hj hforce
  have ht := hcomp v (hU hv) j (hJI hj) hforce
  have he : T.parent j = v :=
    Finset.singleton_injective ((T.forces j ht).symm.trans hforce)
  refine Finset.mem_filter.mpr ⟨ht, hj, ?_⟩
  rw [he]
  exact (Finset.mem_filter.mp hv).2

end ForcingTree

end

end Papers.arxiv_2611_05981
