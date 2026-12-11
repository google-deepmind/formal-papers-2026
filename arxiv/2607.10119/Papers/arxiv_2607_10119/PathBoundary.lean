module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.PathStatistic
import Mathlib.Tactic

/-!
# Boundary edges of a two-color component on a path
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph
open scoped BigOperators

private theorem reachable_path_lt_iff {N : ℕ} {S : Set (Fin N)} {m : Fin N}
    (hm : m ∉ S) {u v : S} (h : ((pathGraph N).induce S).Reachable u v) :
    u.val.val < m.val ↔ v.val.val < m.val := by
  have hne (x : S) : x.val.val ≠ m.val := by
    intro he
    exact hm (Fin.ext he ▸ x.property)
  have hadj (x y : S) (hxy : ((pathGraph N).induce S).Adj x y) :
      x.val.val < m.val ↔ y.val.val < m.val := by
    have ha : x.val.val + 1 = y.val.val ∨ y.val.val + 1 = x.val.val :=
      pathGraph_adj.mp hxy
    have hx := hne x
    have hy := hne y
    omega
  have hg := (reachable_iff_reflTransGen u v).mp h
  clear h
  induction hg with
  | refl => rfl
  | tail _ hxy ih =>
    exact ih.trans (hadj _ _ hxy)

variable {C : Type*} {n : ℕ}

/-- The active component touching a path edge with one active endpoint. -/
@[expose] noncomputable def pathBoundaryComponent (σ : (pathGraph (n + 2)).Coloring C) (a b : C)
    (i : Fin (n + 1)) : Option (KempeComponent σ a b) := by
  classical
  let H := (pathGraph (n + 2)).induce (kempeVertices σ a b)
  exact if hl : i.castSucc ∈ kempeVertices σ a b then
    if i.succ ∈ kempeVertices σ a b then none else some (H.connectedComponentMk ⟨i.castSucc, hl⟩)
  else
    if hr : i.succ ∈ kempeVertices σ a b then some (H.connectedComponentMk ⟨i.succ, hr⟩)
    else none

/-- The boundary path edges incident to a fixed active component. -/
noncomputable def componentBoundaryEdges (σ : (pathGraph (n + 2)).Coloring C)
    (a b : C) (k : KempeComponent σ a b) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun i ↦ pathBoundaryComponent σ a b i = some k)

theorem mem_componentBoundaryEdges {σ : (pathGraph (n + 2)).Coloring C} {a b : C}
    {k : KempeComponent σ a b} {i : Fin (n + 1)} :
    i ∈ componentBoundaryEdges σ a b k ↔ pathBoundaryComponent σ a b i = some k := by
  classical
  simp [componentBoundaryEdges]

/-- A component of an induced subgraph of a path has at most two boundary edges. -/
theorem card_componentBoundaryEdges_le_two (σ : (pathGraph (n + 2)).Coloring C) (a b : C)
    (k : KempeComponent σ a b) : (componentBoundaryEdges σ a b k).card ≤ 2 := by
  classical
  let S := kempeVertices σ a b
  let H := (pathGraph (n + 2)).induce S
  let E := componentBoundaryEdges σ a b k
  let side (i : E) : Bool := decide (i.val.castSucc ∈ S)
  have hpair (i j : E) (hij : i.val < j.val)
      (hs : i.val.castSucc ∈ S ↔ j.val.castSucc ∈ S) : False := by
    have hi := mem_componentBoundaryEdges.mp i.property
    have hj := mem_componentBoundaryEdges.mp j.property
    by_cases hil : i.val.castSucc ∈ S
    · have hjl := hs.mp hil
      have hir : i.val.succ ∉ S := by
        intro h
        simp [pathBoundaryComponent, ← show S = kempeVertices σ a b from rfl, hil, h] at hi
      have hjr : j.val.succ ∉ S := by
        intro h
        simp [pathBoundaryComponent, ← show S = kempeVertices σ a b from rfl, hjl, h] at hj
      have hi' : H.connectedComponentMk ⟨i.val.castSucc, hil⟩ = k := by
        simpa [pathBoundaryComponent, ← show S = kempeVertices σ a b from rfl, hil, hir] using hi
      have hj' : H.connectedComponentMk ⟨j.val.castSucc, hjl⟩ = k := by
        simpa [pathBoundaryComponent, ← show S = kempeVertices σ a b from rfl, hjl, hjr] using hj
      have hc := reachable_path_lt_iff hir (ConnectedComponent.exact (hi'.trans hj'.symm))
      change i.val.val < i.val.val + 1 ↔ j.val.val < i.val.val + 1 at hc
      have hlt : i.val.val < j.val.val := hij
      omega
    · have hjl : j.val.castSucc ∉ S := fun h ↦ hil (hs.mpr h)
      have hir : i.val.succ ∈ S := by
        by_contra h
        simp [pathBoundaryComponent, ← show S = kempeVertices σ a b from rfl, hil, h] at hi
      have hjr : j.val.succ ∈ S := by
        by_contra h
        simp [pathBoundaryComponent, ← show S = kempeVertices σ a b from rfl, hjl, h] at hj
      have hi' : H.connectedComponentMk ⟨i.val.succ, hir⟩ = k := by
        simpa [pathBoundaryComponent, ← show S = kempeVertices σ a b from rfl, hil, hir] using hi
      have hj' : H.connectedComponentMk ⟨j.val.succ, hjr⟩ = k := by
        simpa [pathBoundaryComponent, ← show S = kempeVertices σ a b from rfl, hjl, hjr] using hj
      have hc := reachable_path_lt_iff hjl (ConnectedComponent.exact (hi'.trans hj'.symm))
      change i.val.val + 1 < j.val.val ↔ j.val.val + 1 < j.val.val at hc
      have hlt : i.val.val < j.val.val := hij
      have hne : i.val.val + 1 ≠ j.val.val := by
        intro he
        have heq : i.val.succ = j.val.castSucc := Fin.ext he
        exact hjl (heq ▸ hir)
      omega
  have hinj : Function.Injective side := by
    intro i j h
    have hs : i.val.castSucc ∈ S ↔ j.val.castSucc ∈ S := by
      simpa only [side, decide_eq_decide] using h
    apply Subtype.ext
    exact le_antisymm (le_of_not_gt fun hj ↦ hpair j i hj hs.symm)
      (le_of_not_gt fun hi ↦ hpair i j hi hs)
  have hn := Fintype.card_le_of_injective side hinj
  simpa only [Fintype.card_coe, Fintype.card_bool, E] using hn

/-- Summing within component boundary fibers is equivalent to summing over path edges. -/
theorem sum_componentBoundaryEdges {R : Type*} [AddCommMonoid R]
    (σ : (pathGraph (n + 2)).Coloring C) (a b : C) [Fintype (KempeComponent σ a b)]
    (f : KempeComponent σ a b → Fin (n + 1) → R) :
    (∑ k, ∑ i ∈ componentBoundaryEdges σ a b k, f k i) =
      ∑ i, (pathBoundaryComponent σ a b i).elim 0 (fun k ↦ f k i) := by
  classical
  simp only [componentBoundaryEdges, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases pathBoundaryComponent σ a b i <;> simp

/-- Each boundary edge is assigned to its unique active component. -/
theorem sum_card_componentBoundaryEdges_le (σ : (pathGraph (n + 2)).Coloring C)
    (a b : C) [Fintype (KempeComponent σ a b)] :
    (∑ k, (componentBoundaryEdges σ a b k).card) ≤ n + 1 := by
  calc
    _ = ∑ k, ∑ i ∈ componentBoundaryEdges σ a b k, (1 : ℕ) := by simp
    _ = ∑ i, (pathBoundaryComponent σ a b i).elim (0 : ℕ) (fun _ ↦ 1) :=
      sum_componentBoundaryEdges σ a b (fun _ _ ↦ 1)
    _ ≤ ∑ _i : Fin (n + 1), (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      cases pathBoundaryComponent σ a b i <;> simp
    _ = _ := by simp

end

end Papers.arxiv_2607_10119
