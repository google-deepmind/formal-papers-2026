module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortClusterModel

/-!
# First steps of an infinite open connection

Deleting the origin splits its open cluster, apart from the origin itself, into
at most `2d` components. A direction is a possible first step if the corresponding
edge is open and the neighbour still lies in an infinite component after deletion.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open MeasureTheory

/-- Adjacency along open bonds in the lattice with the origin removed. -/
def OpenAvoid {d : ℕ} (ω : Config d) (x y : Site d) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ OpenAdj ω x y

/-- The bond in direction `s` is open and its far endpoint belongs to an infinite
component in the punctured lattice. -/
def First {d : ℕ} (s : Step d) : Set (Config d) :=
  {ω | ω (stepBond 0 s) = true ∧
    {y | Relation.ReflTransGen (OpenAvoid ω) (stepSite 0 s) y}.Infinite}

theorem first_open {d : ℕ} {s : Step d} {ω : Config d} (h : ω ∈ First s) :
    ω (stepBond 0 s) = true := h.1

lemma OpenAvoid.symm {d : ℕ} {ω : Config d} {x y : Site d}
    (h : OpenAvoid ω x y) : OpenAvoid ω y x := ⟨h.2.1, h.1, h.2.2.symm⟩

lemma openAvoid_path_symm {d : ℕ} {ω : Config d} {x y : Site d}
    (h : Relation.ReflTransGen (OpenAvoid ω) x y) :
    Relation.ReflTransGen (OpenAvoid ω) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact .head hxy.symm ih

/-- A detour avoiding the origin transfers a possible first step to any other
open first bond whose far endpoint is joined by the detour. -/
theorem first_detour {d : ℕ} {s t : Step d} {ω : Config d}
    (hs : ω ∈ First s) (ht : ω (stepBond 0 t) = true)
    (hpath : Relation.ReflTransGen (OpenAvoid ω) (stepSite 0 s) (stepSite 0 t)) :
    ω ∈ First t := by
  refine ⟨ht, hs.2.mono ?_⟩
  intro y hy
  exact (openAvoid_path_symm hpath).trans hy

/-- Take the last departure from the origin. In an induction on walks this
amounts to resetting the first bond each time the walk leaves zero. -/
private lemma openCluster_last_departure {d : ℕ} {ω : Config d} {y : Site d}
    (hy : y ∈ OpenCluster ω) :
    y = 0 ∨ ∃ s : Step d, ω (stepBond 0 s) = true ∧
      Relation.ReflTransGen (OpenAvoid ω) (stepSite 0 s) y := by
  change Relation.ReflTransGen (OpenAdj ω) 0 y at hy
  induction hy with
  | refl => exact Or.inl rfl
  | @tail x y _ hxy ih =>
    by_cases hy : y = 0
    · exact Or.inl hy
    right
    by_cases hx : x = 0
    · subst x
      obtain ⟨s, rfl, hs⟩ := hxy
      exact ⟨s, hs, .refl⟩
    · obtain ⟨s, hs, hp⟩ := ih.resolve_left hx
      exact ⟨s, hs, hp.tail ⟨hx, hy, hxy⟩⟩

lemma first_subset_infClusterEvent {d : ℕ} (s : Step d) :
    First s ⊆ InfClusterEvent d := by
  intro ω h
  refine h.2.mono ?_
  intro y hy
  change Relation.ReflTransGen (OpenAvoid ω) (stepSite 0 s) y at hy
  change Relation.ReflTransGen (OpenAdj ω) 0 y
  induction hy with
  | refl => exact .single ⟨s, rfl, h.1⟩
  | tail _ hxy ih => exact ih.tail hxy.2.2

/-- An infinite cluster at the origin has an infinite branch through some
open first bond, since only finitely many bonds meet the origin. -/
theorem first_union (d : ℕ) : InfClusterEvent d = ⋃ s : Step d, First s := by
  apply Set.Subset.antisymm _ (Set.iUnion_subset first_subset_infClusterEvent)
  intro ω hω
  by_contra hn
  let B (s : Step d) : Set (Site d) :=
    {y | ω (stepBond 0 s) = true ∧
      Relation.ReflTransGen (OpenAvoid ω) (stepSite 0 s) y}
  have hB (s : Step d) : (B s).Finite := by
    by_cases hs : ω (stepBond 0 s) = true
    · have hfin : {y | Relation.ReflTransGen (OpenAvoid ω) (stepSite 0 s) y}.Finite := by
        by_contra hinf
        exact hn (Set.mem_iUnion.mpr ⟨s, hs, hinf⟩)
      exact hfin.subset (fun _ hy => hy.2)
    · simp [B, hs]
  apply hω
  refine ((Set.finite_iUnion hB).insert 0).subset ?_
  intro y hy
  rcases openCluster_last_departure hy with h | ⟨s, hs, hpath⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion.mpr ⟨s, hs, hpath⟩)

private lemma open_of_true_le {a b : Bool} (ha : a = true) (hle : a ≤ b) : b = true := by
  subst a
  exact le_antisymm le_top hle

private lemma first_local_mono {d : ℕ} (s : Step d) (ω ω' : Config d)
    (h : ∀ e, (e ∉ incidentBonds 0 ∨ e = stepBond 0 s) → ω e ≤ ω' e)
    (hs : ω ∈ First s) : ω' ∈ First s := by
  refine ⟨open_of_true_le hs.1 (h _ (Or.inr rfl)), hs.2.mono ?_⟩
  intro y hy
  change Relation.ReflTransGen (OpenAvoid ω) (stepSite 0 s) y at hy
  change Relation.ReflTransGen (OpenAvoid ω') (stepSite 0 s) y
  induction hy with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    obtain ⟨hx, hy, t, rfl, ht⟩ := hxy
    refine ih.tail ⟨hx, hy, t, rfl, open_of_true_le ht (h _ (Or.inl ?_))⟩
    rw [mem_incidentBonds_iff]
    rcases stepBond_endpoints x t with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, hx, hy]

theorem first_mono {d : ℕ} (s : Step d) : IsUpperSet (First s) := by
  intro ω ω' hle
  exact first_local_mono s ω ω' (fun e _ => hle e)

/-- Changing the other bonds incident to the origin does not affect `First s`. -/
theorem first_agree {d : ℕ} (s : Step d) (ω ω' : Config d)
    (h : ∀ e, (e ∉ incidentBonds 0 ∨ e = stepBond 0 s) → ω e = ω' e) :
    ω ∈ First s ↔ ω' ∈ First s :=
  ⟨first_local_mono s ω ω' (fun e he => (h e he).le),
   first_local_mono s ω' ω (fun e he => (h e he).ge)⟩

/-- Close every incident bond except the chosen first bond. -/
private def pruneFirst {d : ℕ} (s : Step d) (ω : Config d) : Config d :=
  fun e => if e ∉ incidentBonds 0 ∨ e = stepBond 0 s then ω e else false

private lemma pruneFirst_measurable {d : ℕ} (s : Step d) : Measurable (pruneFirst s) := by
  apply Measurable.of_eval
  intro e
  by_cases h : e ∉ incidentBonds 0 ∨ e = stepBond 0 s
  · simp only [pruneFirst, ite_eq_left h]
    exact measurable_pi_apply e
  · simp only [pruneFirst, ite_eq_right h]
    exact measurable_const

/-- After pruning, only the chosen bond can serve as the first step. -/
theorem first_measurable {d : ℕ} (s : Step d) : MeasurableSet (First s) := by
  have heq : First s = (pruneFirst s) ⁻¹' InfClusterEvent d := by
    ext ω
    have hagree : ω ∈ First s ↔ pruneFirst s ω ∈ First s :=
      first_agree s ω (pruneFirst s ω) (by intro e he; simp only [pruneFirst, ite_eq_left he])
    rw [hagree, Set.mem_preimage]
    refine ⟨fun h => first_subset_infClusterEvent s h, ?_⟩
    rw [first_union, Set.mem_iUnion]
    rintro ⟨t, ht⟩
    have hts : t = s := by
      by_contra hne
      have hb : stepBond 0 t ≠ stepBond 0 s := fun h => hne (stepBond_injective 0 h)
      have hopen := first_open ht
      simp [pruneFirst, stepBond_mem_incidentBonds, hb] at hopen
    exact hts ▸ ht
  rw [heq]
  exact (measurableSet_infClusterEvent d).preimage (pruneFirst_measurable s)

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
