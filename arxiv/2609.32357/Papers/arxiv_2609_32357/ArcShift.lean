/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Mathlib.Basic.Real.Basic
public import PaperLib.Optimization.Combinatorial.ShortestPath

import Mathlib.Tactic

/-!
# Shortest paths and exponential-shift scores

The deterministic scoring construction of §4.2 uses unit-length directed
arcs. We use the paper's multiset of arcs for deletion and the induced
quiver for reachability. Infinite distances give bottom scores.
-/

namespace Papers.arxiv_2609_32357

public section

variable {V : Type}

/-- The directed adjacency quiver of a multiset of arcs. Parallel arcs preserve their
multiplicities in the multiset, and determine the same shortest-path lengths. -/
@[expose, instance_reducible] def arcQuiver (E : Multiset (V × V)) : Quiver V where
  Hom u v := PLift ((u, v) ∈ E)

/-- A walk in the directed adjacency of the arc multiset. -/
abbrev ArcWalk (E : Multiset (V × V)) (u v : V) := @Quiver.Path V (arcQuiver E) u v

/-- The length of a walk in the quiver selected by the arc multiset. -/
abbrev ArcWalk.length {E : Multiset (V × V)} {u v : V} (P : ArcWalk E u v) : ℕ :=
  @Quiver.Path.length V (arcQuiver E) u v P

/-- The length-zero walk at a vertex. -/
abbrev ArcWalk.nil {E : Multiset (V × V)} (u : V) : ArcWalk E u u :=
  @Quiver.Path.nil V (arcQuiver E) u

/-- Append an arc of the multiset to a walk. -/
abbrev ArcWalk.snoc {E : Multiset (V × V)} {u v w : V} (P : ArcWalk E u v)
    (e : (v, w) ∈ E) : ArcWalk E u w :=
  @Quiver.Path.cons V (arcQuiver E) u v w P ⟨e⟩

/-- Unit-weight directed distance, with top marking an unreachable target. -/
noncomputable def arcDistance (E : Multiset (V × V)) (u v : V) : WithTop ℕ :=
  @Quiver.shortestPathDist V (arcQuiver E) ℕ _ _ (fun {_ _} _ => 1) u v

private theorem arcWalk_unitWeight {E : Multiset (V × V)} {u v : V} (P : ArcWalk E u v) :
    @Quiver.Path.addWeight V (arcQuiver E) ℕ _ (fun _ => 1) u v P = ArcWalk.length P := by
  let _ := arcQuiver E
  induction P with
  | nil => simp only [Quiver.Path.addWeight_nil, ArcWalk.length, Quiver.Path.length_nil]
  | cons P e ih =>
    rw [Quiver.Path.addWeight_cons, ih]
    rfl

/-- If the target is reachable, its directed distance is attained by a shortest walk. -/
theorem exists_arcWalk_shortest {E : Multiset (V × V)} {u v : V}
    (h : Nonempty (ArcWalk E u v)) :
    ∃ P : ArcWalk E u v, arcDistance E u v = ArcWalk.length P ∧
      ∀ Q : ArcWalk E u v, ArcWalk.length P ≤ ArcWalk.length Q := by
  classical
  let _ := arcQuiver E
  have hn : ∃ n, ∃ P : ArcWalk E u v, ArcWalk.length P = n := by
    obtain ⟨P⟩ := h
    exact ⟨ArcWalk.length P, P, rfl⟩
  obtain ⟨P, hP⟩ := Nat.find_spec hn
  have hmin (Q : ArcWalk E u v) : ArcWalk.length P ≤ ArcWalk.length Q := by
    rw [hP]
    exact Nat.find_min' hn ⟨Q, rfl⟩
  refine ⟨P, ?_, hmin⟩
  unfold arcDistance
  apply Quiver.shortestPathDist_eq_of_isGLB
  refine IsLeast.isGLB ⟨⟨P, by simp [arcWalk_unitWeight]⟩, ?_⟩
  rintro _ ⟨Q, rfl⟩
  change (ArcWalk.length P : WithTop ℕ) ≤
    (↑(@Quiver.Path.addWeight V (arcQuiver E) ℕ _ (fun _ => 1) u v Q) : WithTop ℕ)
  rw [arcWalk_unitWeight]
  exact WithTop.coe_le_coe.mpr (hmin Q)

/-- Unreachability is equivalent to infinite directed distance. -/
theorem arcDistance_eq_top_iff (E : Multiset (V × V)) (u v : V) :
    arcDistance E u v = ⊤ ↔ ¬ Nonempty (ArcWalk E u v) := by
  refine ⟨fun h hn => ?_, fun h => ?_⟩
  · obtain ⟨P, hp, _⟩ := exists_arcWalk_shortest hn
    exact WithTop.coe_ne_top (hp.symm.trans h)
  · unfold arcDistance
    apply @Quiver.shortestPathDist_eq_top_of_isEmpty V (arcQuiver E) ℕ
    exact ⟨fun P => h ⟨P⟩⟩

/-- Every walk bounds the directed distance by its length. -/
theorem arcDistance_le_length {E : Multiset (V × V)} {u v : V} (P : ArcWalk E u v) :
    arcDistance E u v ≤ (ArcWalk.length P : WithTop ℕ) := by
  obtain ⟨Q, hQ, hmin⟩ := exists_arcWalk_shortest ⟨P⟩
  rw [hQ]
  exact WithTop.coe_le_coe.mpr (hmin P)

@[simp]
theorem arcDistance_self (E : Multiset (V × V)) (u : V) : arcDistance E u u = 0 := by
  let P₀ := ArcWalk.nil (E := E) u
  obtain ⟨P, hP, hp⟩ := exists_arcWalk_shortest ⟨P₀⟩
  have hl : ArcWalk.length P = 0 := Nat.le_zero.mp (hp P₀)
  rw [hP, hl]
  rfl

/-- The successive arc pairs used in a walk, listed from the last arc to the first. -/
@[expose] def ArcWalk.pairs {E : Multiset (V × V)} {u v : V}
    (P : ArcWalk E u v) : List (V × V) := by
  induction P with
  | nil => exact []
  | @cons w z P _ ih => exact (w, z) :: ih

/-- The list of arc pairs records every walk step. -/
theorem ArcWalk.length_pairs {E : Multiset (V × V)} {u v : V} (P : ArcWalk E u v) :
    P.pairs.length = ArcWalk.length P := by
  induction P with
  | nil => rfl
  | @cons w z P e ih =>
    change ((w, z) :: ArcWalk.pairs P).length = ArcWalk.length P + 1
    rw [List.length_cons, ih]

/-- Every recorded pair is an actual arc of the graph. -/
theorem ArcWalk.mem_of_pair_mem {E : Multiset (V × V)} {u v : V} (P : ArcWalk E u v)
    {e : V × V} (he : e ∈ P.pairs) : e ∈ E := by
  induction P with
  | nil => simp [ArcWalk.pairs] at he
  | @cons w z P e' ih =>
    rcases List.mem_cons.mp he with rfl | ht
    · exact e'.down
    · exact ih ht

/-- If all the used arcs survive, the same walk is valid in the new graph. -/
def ArcWalk.restrict {E F : Multiset (V × V)} {u v : V} (P : ArcWalk E u v)
    (h : ∀ e ∈ P.pairs, e ∈ F) : ArcWalk F u v := by
  induction P with
  | nil => exact ArcWalk.nil _
  | @cons w z P _ ih =>
    exact ArcWalk.snoc (ih (fun e he => h e (List.mem_cons_of_mem _ he)))
      (h (w, z) (List.mem_cons_self ..))

@[simp]
theorem ArcWalk.length_restrict {E F : Multiset (V × V)} {u v : V} (P : ArcWalk E u v)
    (h : ∀ e ∈ P.pairs, e ∈ F) : ArcWalk.length (P.restrict h) = ArcWalk.length P := by
  induction P with
  | nil => rfl
  | @cons w z P e ih =>
    have ht : ∀ d ∈ ArcWalk.pairs P, d ∈ F := fun d hd => h d (List.mem_cons_of_mem _ hd)
    change ArcWalk.length (ArcWalk.restrict P ht) + 1 = ArcWalk.length P + 1
    rw [ih]

/-- Removing arcs can only increase the directed distance. -/
theorem arcDistance_antitone {E F : Multiset (V × V)} (hFE : F ⊆ E) (u v : V) :
    arcDistance E u v ≤ arcDistance F u v := by
  by_cases h : Nonempty (ArcWalk F u v)
  · obtain ⟨P, hp, _⟩ := exists_arcWalk_shortest h
    rw [hp, ← P.length_restrict (F := E) (fun e he => hFE (P.mem_of_pair_mem he))]
    exact arcDistance_le_length _
  · rw [(arcDistance_eq_top_iff F u v).mpr h]
    exact le_top

/-- The length of a shortest walk is preserved by retaining all its arcs. -/
theorem arcDistance_eq_of_shortest_retained {E F : Multiset (V × V)} (hFE : F ⊆ E)
    {u v : V} (P : ArcWalk E u v) (hp : arcDistance E u v = ArcWalk.length P)
    (h : ∀ e ∈ P.pairs, e ∈ F) : arcDistance F u v = arcDistance E u v := by
  apply le_antisymm ?_ (arcDistance_antitone hFE u v)
  rw [hp, ← P.length_restrict h]
  exact arcDistance_le_length _

/-- Append an arc to a shortest walk when relaxing the distance. -/
theorem arcDistance_le_add_arc {E : Multiset (V × V)} {r u v : V}
    (he : (u, v) ∈ E) : arcDistance E r v ≤ arcDistance E r u + 1 := by
  by_cases h : Nonempty (ArcWalk E r u)
  · obtain ⟨P, hp, _⟩ := exists_arcWalk_shortest h
    have h := arcDistance_le_length (ArcWalk.snoc P he)
    change arcDistance E r v ≤ ((ArcWalk.length P + 1 : ℕ) : WithTop ℕ) at h
    simpa only [hp, Nat.cast_add, Nat.cast_one] using h
  · rw [(arcDistance_eq_top_iff E r u).mpr h, WithTop.top_add]
    exact le_top

/-- Interpreting an adjacency walk in the reflexive transitive closure. -/
theorem ArcWalk.reachable {E : Multiset (V × V)} {u v : V} (P : ArcWalk E u v) :
    Relation.ReflTransGen (fun a b => (a, b) ∈ E) u v := by
  induction P with
  | nil => exact .refl
  | cons P e ih => exact .tail ih e.down

/-- A root's contribution at a target is its shift minus the shortest-path length. -/
@[expose] noncomputable def shiftContribution (E : Multiset (V × V)) (δ : V → ℝ)
    (r v : V) : WithBot ℝ :=
  WithTop.recTopCoe ⊥ (fun d => ↑(δ r - (d : ℝ))) (arcDistance E r v)

/-- The greatest contribution from any allowed root. Its value is bottom when
none of the allowed roots can reach the target. -/
@[expose] noncomputable def shiftedScore (E : Multiset (V × V)) (F : Finset V) (δ : V → ℝ)
    (v : V) : WithBot ℝ :=
  F.sup fun r => shiftContribution E δ r v

/-- A finite distance gives the corresponding real contribution. -/
theorem shiftContribution_eq_of_distance {E : Multiset (V × V)} {r v : V} {d : ℕ}
    (hd : arcDistance E r v = d) (δ : V → ℝ) :
    shiftContribution E δ r v = ↑(δ r - (d : ℝ)) := by
  rw [shiftContribution, hd]
  rfl

/-- A root that cannot reach the target has bottom contribution. -/
theorem shiftContribution_eq_bot_of_unreachable {E : Multiset (V × V)} {r v : V}
    (h : ¬ Nonempty (ArcWalk E r v)) (δ : V → ℝ) : shiftContribution E δ r v = ⊥ := by
  rw [shiftContribution, (arcDistance_eq_top_iff E r v).mpr h]
  rfl

/-- A reachable root has a finite real contribution attained along a shortest walk. -/
theorem exists_arcWalk_of_contribution_ne_bot {E : Multiset (V × V)} {r v : V}
    {δ : V → ℝ} (h : shiftContribution E δ r v ≠ ⊥) :
    ∃ P : ArcWalk E r v, arcDistance E r v = ArcWalk.length P ∧
      shiftContribution E δ r v = ↑(δ r - (ArcWalk.length P : ℝ)) := by
  have hn : Nonempty (ArcWalk E r v) := by
    by_contra hs
    exact h (shiftContribution_eq_bot_of_unreachable hs δ)
  obtain ⟨P, hp, _⟩ := exists_arcWalk_shortest hn
  exact ⟨P, hp, shiftContribution_eq_of_distance hp δ⟩

/-- The score at a root is at least its own shift. -/
theorem le_shiftedScore_self {E : Multiset (V × V)} {F : Finset V} {r : V}
    (hr : r ∈ F) (δ : V → ℝ) : (δ r : WithBot ℝ) ≤ shiftedScore E F δ r := by
  have h : shiftContribution E δ r r ≤ shiftedScore E F δ r :=
    Finset.le_sup (f := fun s => shiftContribution E δ s r) hr
  simpa [shiftContribution_eq_of_distance (arcDistance_self E r) δ]
    using h

/-- A finite score is obtained by an allowed root. -/
theorem exists_root_of_shiftedScore_ne_bot {E : Multiset (V × V)} {F : Finset V}
    {δ : V → ℝ} {v : V} (h : shiftedScore E F δ v ≠ ⊥) :
    ∃ r ∈ F, shiftContribution E δ r v = shiftedScore E F δ v := by
  have hF : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact h (Finset.sup_empty)
  obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup F hF (fun r => shiftContribution E δ r v)
  exact ⟨r, hr, he.symm⟩

/-- Deleting arcs can only decrease the contribution of each root. -/
theorem shiftContribution_mono {E F : Multiset (V × V)} (hFE : F ⊆ E)
    (δ : V → ℝ) (r v : V) : shiftContribution F δ r v ≤ shiftContribution E δ r v := by
  by_cases h : Nonempty (ArcWalk F r v)
  · obtain ⟨P, hp, _⟩ := exists_arcWalk_shortest h
    let Q := P.restrict (F := E) (fun e he => hFE (P.mem_of_pair_mem he))
    obtain ⟨R, hr, _⟩ := exists_arcWalk_shortest (show Nonempty (ArcWalk E r v) from ⟨Q⟩)
    have hle := arcDistance_antitone hFE r v
    rw [hp, hr] at hle
    have hle' : ArcWalk.length R ≤ ArcWalk.length P := WithTop.coe_le_coe.mp hle
    rw [shiftContribution_eq_of_distance hp δ, shiftContribution_eq_of_distance hr δ,
      WithBot.coe_le_coe]
    exact sub_le_sub_left (Nat.cast_le.mpr hle') _
  · rw [shiftContribution_eq_bot_of_unreachable h δ]
    exact bot_le

/-- Deleting arcs can only decrease the maximum score. -/
theorem shiftedScore_mono {E F : Multiset (V × V)} (hFE : F ⊆ E)
    (S : Finset V) (δ : V → ℝ) (v : V) : shiftedScore F S δ v ≤ shiftedScore E S δ v := by
  apply Finset.sup_le
  intro r hr
  exact (shiftContribution_mono hFE δ r v).trans
    (Finset.le_sup (f := fun s => shiftContribution E δ s v) hr)

/-- A root can preserve all but one unit of its real-valued contribution across an arc. -/
theorem le_shiftedScore_of_arc {E : Multiset (V × V)} {F : Finset V} {δ : V → ℝ}
    {u v : V} {s : ℝ} (he : (u, v) ∈ E) (hs : shiftedScore E F δ u = ↑s) :
    ((s - 1 : ℝ) : WithBot ℝ) ≤ shiftedScore E F δ v := by
  have hne : shiftedScore E F δ u ≠ ⊥ := hs ▸ WithBot.coe_ne_bot
  obtain ⟨r, hr, hroot⟩ := exists_root_of_shiftedScore_ne_bot hne
  obtain ⟨P, hp, hpval⟩ := exists_arcWalk_of_contribution_ne_bot (hroot.symm ▸ hne)
  obtain ⟨Q, hq, _⟩ := exists_arcWalk_shortest
    (show Nonempty (ArcWalk E r v) from ⟨ArcWalk.snoc P he⟩)
  have hle := arcDistance_le_add_arc (r := r) he
  rw [hp, hq] at hle
  have hle' : ArcWalk.length Q ≤ ArcWalk.length P + 1 := by exact_mod_cast hle
  have hre : δ r - (ArcWalk.length P : ℝ) = s :=
    WithBot.coe_inj.mp (hpval.symm.trans (hroot.trans hs))
  apply le_trans _ (Finset.le_sup (f := fun r => shiftContribution E δ r v) hr)
  rw [shiftContribution_eq_of_distance hq δ, WithBot.coe_le_coe, ← hre]
  have hcast : (ArcWalk.length Q : ℝ) ≤ (ArcWalk.length P : ℝ) + 1 := by exact_mod_cast hle'
  linarith

end

end Papers.arxiv_2609_32357
