/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Parity
public import Papers.arxiv_2609_32357.LocalConsistency
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Local consistency for the parity language

A toroidal grid with one odd charge supplies an unsatisfiable instance.
A partial assignment can hide its unique violated vertex in an untouched
row or column, and can move the violation along unassigned edges.
-/

namespace Papers.arxiv_2609_32357

public section

namespace ParityTorus

/-- A vertex of the square torus of side length `n + 2`. -/
abbrev Vertex (n : ℕ) := ZMod (n + 2) × ZMod (n + 2)

/-- An edge indexed by its starting vertex and its horizontal or vertical direction. -/
abbrev Edge (n : ℕ) := Vertex n × Bool

variable {n : ℕ}

/-- Take one horizontal step in the positive direction. -/
def east (v : Vertex n) : Vertex n := (v.1 + 1, v.2)

/-- Take one horizontal step in the negative direction. -/
def west (v : Vertex n) : Vertex n := (v.1 - 1, v.2)

/-- Take one vertical step in the positive direction. -/
def north (v : Vertex n) : Vertex n := (v.1, v.2 + 1)

/-- Take one vertical step in the negative direction. -/
def south (v : Vertex n) : Vertex n := (v.1, v.2 - 1)

@[simp] theorem west_east (v : Vertex n) : west (east v) = v := by simp [west, east]

@[simp] theorem east_west (v : Vertex n) : east (west v) = v := by simp [west, east]

@[simp] theorem south_north (v : Vertex n) : south (north v) = v := by simp [south, north]

@[simp] theorem north_south (v : Vertex n) : north (south v) = v := by simp [south, north]

/-- The end vertex is east of a horizontal edge and north of a vertical edge. -/
def head (e : Edge n) : Vertex n := if e.2 then north e.1 else east e.1

/-- The origin carries the only odd charge. -/
def charge (v : Vertex n) : Bool := decide (v = (0, 0))

/-- The parity constraint reads the outgoing and incoming edges in each direction. -/
def atVertex (v : Vertex n) : Constraint (Edge n) :=
  parityConstraint (charge v) (v, false) (west v, false) (v, true) (south v, true)

/-- One parity constraint for each vertex. -/
def instanceAt (n : ℕ) : Instance (Edge n) :=
  (Finset.univ : Finset (Vertex n)).val.map atVertex

theorem instanceAt_over (n : ℕ) : (instanceAt n).Over parityLanguage := by
  intro c hc
  obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hc
  exact parityConstraint_mem_language _ _ _ _ _

/-- The parity discrepancy at a vertex. -/
def defectBit (x : Edge n → Bool) (v : Vertex n) : Bool :=
  parity4 (x (v, false)) (x (west v, false)) (x (v, true)) (x (south v, true)) ^^ charge v

theorem atVertex_satisfies_iff (x : Edge n → Bool) (v : Vertex n) :
    (atVertex v).Satisfies x ↔ defectBit x v = false := by
  rw [atVertex, parityConstraint_satisfies, defectBit]
  cases parity4 (x (v, false)) (x (west v, false)) (x (v, true)) (x (south v, true)) <;>
    cases charge v <;> decide

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

private def westEquiv (n : ℕ) : Vertex n ≃ Vertex n :=
  ⟨west, east, east_west, west_east⟩

private def southEquiv (n : ℕ) : Vertex n ≃ Vertex n :=
  ⟨south, north, north_south, south_north⟩

private theorem sum_defectBit (x : Edge n → Bool) : ∑ v : Vertex n, bit (defectBit x v) = 1 := by
  simp only [defectBit, parity4, bit_xor, Finset.sum_add_distrib]
  have hw : (∑ v : Vertex n, bit (x (west v, false))) = ∑ v : Vertex n, bit (x (v, false)) :=
    (westEquiv n).sum_comp (fun v => bit (x (v, false)))
  have hs : (∑ v : Vertex n, bit (x (south v, true))) = ∑ v : Vertex n, bit (x (v, true)) :=
    (southEquiv n).sum_comp (fun v => bit (x (v, true)))
  have hc : (∑ v : Vertex n, bit (charge v)) = 1 := by simp [charge, bit]
  rw [hw, hs, hc]
  have h (a b : ZMod 2) : a + a + b + b + 1 = 1 := by
    calc
      _ = 2 * (a + b) + 1 := by ring
      _ = 1 := by rw [show (2 : ZMod 2) = 0 by decide]; simp
  exact h _ _

/-- The instance is unsatisfiable because the total charge has odd parity. -/
theorem instanceAt_unsatisfiable (n : ℕ) : ¬ (instanceAt n).Satisfiable := by
  rintro ⟨x, hx⟩
  have hzero (v : Vertex n) : defectBit x v = false := by
    apply (atVertex_satisfies_iff x v).mp
    exact hx _ (Multiset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩)
  simpa [hzero, bit] using sum_defectBit x

/-- A total assignment whose only violation is at a specified vertex. -/
def HasDefect (x : Edge n → Bool) (v : Vertex n) : Prop :=
  ∀ w : Vertex n, defectBit x w = decide (w = v)

theorem zero_hasDefect_origin (n : ℕ) : HasDefect (n := n) (fun _ => false) (0, 0) := by
  intro w
  simp [defectBit, parity4, charge]

/-- Undirected adjacency by an unassigned edge. -/
def Adj (U : Finset (Edge n)) (v w : Vertex n) : Prop :=
  ∃ e ∉ U, (e.1 = v ∧ head e = w) ∨ (e.1 = w ∧ head e = v)

/-- Reachability by a walk through edges outside the assigned set `U`. -/
abbrev Reachable (U : Finset (Edge n)) : Vertex n → Vertex n → Prop :=
  Relation.ReflTransGen (Adj U)

theorem adj_symm {U : Finset (Edge n)} {v w : Vertex n} (h : Adj U v w) : Adj U w v := by
  obtain ⟨e, hU, h⟩ := h
  exact ⟨e, hU, h.symm⟩

theorem reachable_symm {U : Finset (Edge n)} {v w : Vertex n}
    (h : Reachable U v w) : Reachable U w v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (adj_symm hstep)).trans ih

theorem reachable_of_subset {S U : Finset (Edge n)} (hSU : S ⊆ U)
    {v w : Vertex n} (h : Reachable U v w) : Reachable S v w := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨e, he, hends⟩ := hstep
    exact ih.tail ⟨e, fun heS => he (hSU heS), hends⟩

/-- A row avoids all starts of assigned edges. Its horizontal edges are unassigned. -/
def GoodRow (U : Finset (Edge n)) (b : ZMod (n + 2)) : Prop :=
  ∀ e ∈ U, e.1.2 ≠ b

/-- A column avoids all starts of assigned edges. Its vertical edges are unassigned. -/
def GoodColumn (U : Finset (Edge n)) (a : ZMod (n + 2)) : Prop :=
  ∀ e ∈ U, e.1.1 ≠ a

theorem exists_goodRow (U : Finset (Edge n)) (hU : U.card < n + 2) : ∃ b, GoodRow U b := by
  classical
  let bad := U.image fun e => e.1.2
  have hcard : bad.card < Fintype.card (ZMod (n + 2)) := by
    rw [ZMod.card]
    exact Finset.card_image_le.trans_lt hU
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := bad) (t := Finset.univ) (by rwa [Finset.card_univ])
  exact ⟨b, fun e he h => hb (Finset.mem_image.mpr ⟨e, he, h⟩)⟩

theorem exists_goodColumn (U : Finset (Edge n)) (hU : U.card < n + 2) :
    ∃ a, GoodColumn U a := by
  classical
  let bad := U.image fun e => e.1.1
  have hcard : bad.card < Fintype.card (ZMod (n + 2)) := by
    rw [ZMod.card]
    exact Finset.card_image_le.trans_lt hU
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := bad) (t := Finset.univ) (by rwa [Finset.card_univ])
  exact ⟨a, fun e he h => ha (Finset.mem_image.mpr ⟨e, he, h⟩)⟩

theorem reachable_row {U : Finset (Edge n)} {b : ZMod (n + 2)} (hb : GoodRow U b)
    (a a' : ZMod (n + 2)) : Reachable U (a, b) (a', b) := by
  have hstep (j : ℕ) : Reachable U (a, b) (a + (j : ZMod (n + 2)), b) := by
    induction j with
    | zero => simpa using (Relation.ReflTransGen.refl (a := (a, b)))
    | succ j ih =>
      apply ih.tail
      refine ⟨((a + (j : ZMod (n + 2)), b), false), fun h => hb _ h rfl, Or.inl ⟨rfl, ?_⟩⟩
      simp [head, east, Nat.cast_succ, add_assoc]
  simpa [ZMod.natCast_zmod_val] using hstep (a' - a).val

theorem reachable_column {U : Finset (Edge n)} {a : ZMod (n + 2)} (ha : GoodColumn U a)
    (b b' : ZMod (n + 2)) : Reachable U (a, b) (a, b') := by
  have hstep (j : ℕ) : Reachable U (a, b) (a, b + (j : ZMod (n + 2))) := by
    induction j with
    | zero => simpa using (Relation.ReflTransGen.refl (a := (a, b)))
    | succ j ih =>
      apply ih.tail
      refine ⟨((a, b + (j : ZMod (n + 2))), true), fun h => ha _ h rfl, Or.inl ⟨rfl, ?_⟩⟩
      simp [head, north, Nat.cast_succ, add_assoc]
  simpa [ZMod.natCast_zmod_val] using hstep (b' - b).val

/-- The vertices on the untouched rows and columns form a connected part of the grid. -/
def GoodVertex (U : Finset (Edge n)) (v : Vertex n) : Prop :=
  GoodRow U v.2 ∨ GoodColumn U v.1

theorem reachable_of_goodVertices {U : Finset (Edge n)} (hU : U.card < n + 2)
    {v w : Vertex n} (hv : GoodVertex U v) (hw : GoodVertex U w) : Reachable U v w := by
  rcases v with ⟨a, b⟩
  rcases w with ⟨a', b'⟩
  rcases hv with hrow | hcol <;> rcases hw with hrow' | hcol'
  · obtain ⟨c, hc⟩ := exists_goodColumn U hU
    exact (reachable_row hrow a c).trans <|
      (reachable_column hc b b').trans (reachable_row hrow' c a')
  · exact (reachable_row hrow a a').trans (reachable_column hcol' b b')
  · exact (reachable_column hcol b b').trans (reachable_row hrow' a a')
  · obtain ⟨r, hr⟩ := exists_goodRow U hU
    exact (reachable_column hcol b r).trans <|
      (reachable_row hr a a').trans (reachable_column hcol' r b')

private theorem bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp [bit] at h ⊢

private theorem west_eq_iff {v w : Vertex n} : west v = w ↔ v = east w := by
  constructor
  · intro h
    rw [← east_west v, h]
  · intro h
    rw [h, west_east]

private theorem south_eq_iff {v w : Vertex n} : south v = w ↔ v = north w := by
  constructor
  · intro h
    rw [← north_south v, h]
  · intro h
    rw [h, south_north]

private theorem update_eq_xor (x : Edge n → Bool) (e f : Edge n) :
    Function.update x e (!(x e)) f = (x f ^^ decide (f = e)) := by
  by_cases h : f = e
  · subst f
    cases x e <;> simp
  · simp [h]

/-- Flipping one edge toggles the defect bits at its two endpoints. -/
theorem defectBit_update (x : Edge n → Bool) (e : Edge n) (v : Vertex n) :
    defectBit (Function.update x e (!(x e))) v =
      ((defectBit x v ^^ decide (v = e.1)) ^^ decide (v = head e)) := by
  apply bit_injective
  simp only [defectBit, parity4, update_eq_xor, bit_xor]
  obtain ⟨w, b⟩ := e
  cases b
  · simp only [head, Bool.false_eq_true, ite_false, Prod.mk.injEq, and_true,
      Bool.true_eq_false, and_false, decide_false, bit, west_eq_iff]
    abel
  · simp only [head, ite_true, Prod.mk.injEq, and_true,
      Bool.false_eq_true, and_false, decide_false, bit, south_eq_iff]
    abel_nf
    simp

private theorem shift_defect_step {U : Finset (Edge n)} {v w : Vertex n}
    {x : Edge n → Bool} (hx : HasDefect x v) (h : Adj U v w) :
    ∃ y, HasDefect y w ∧ ∀ f ∈ U, y f = x f := by
  obtain ⟨e, he, hends⟩ := h
  let y := Function.update x e (!(x e))
  refine ⟨y, ?_, fun f hf => ?_⟩
  swap
  · have hne : f ≠ e := fun heq => he (heq ▸ hf)
    exact Function.update_of_ne hne _ _
  intro d
  dsimp [y]
  rw [defectBit_update, hx]
  rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · rw [ht, hh]
    by_cases h₁ : d = v <;> by_cases h₂ : d = w <;> simp [h₁, h₂]
  · rw [ht, hh]
    by_cases h₁ : d = v <;> by_cases h₂ : d = w <;> simp [h₁, h₂]

/-- A violation can be moved inside an unassigned-edge component while keeping all
fixed edge values. -/
theorem shift_defect {U : Finset (Edge n)} {v w : Vertex n}
    {x : Edge n → Bool} (hx : HasDefect x v) (h : Reachable U v w) :
    ∃ y, HasDefect y w ∧ ∀ f ∈ U, y f = x f := by
  induction h with
  | refl => exact ⟨x, hx, fun _ _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨y, hy, hyx⟩ := ih
    obtain ⟨z, hz, hzy⟩ := shift_defect_step hy hstep
    exact ⟨z, hz, fun f hf => (hzy f hf).trans (hyx f hf)⟩

private theorem edge_mem_atVertex_tail (e : Edge n) : e ∈ (atVertex e.1).variables := by
  rcases e with ⟨v, b⟩
  cases b
  · exact Finset.mem_image.mpr ⟨(0 : Fin 4), Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨(2 : Fin 4), Finset.mem_univ _, rfl⟩

private theorem edge_mem_atVertex_head (e : Edge n) : e ∈ (atVertex (head e)).variables := by
  rcases e with ⟨v, b⟩
  cases b
  · refine Finset.mem_image.mpr ⟨(1 : Fin 4), Finset.mem_univ _, ?_⟩
    change (west (east v), false) = (v, false)
    rw [west_east]
  · refine Finset.mem_image.mpr ⟨(3 : Fin 4), Finset.mem_univ _, ?_⟩
    change (south (north v), true) = (v, true)
    rw [south_north]

private theorem no_adj_of_scope {U : Finset (Edge n)} {v : Vertex n}
    (hv : (atVertex v).variables ⊆ U) (w : Vertex n) : ¬ Adj U v w := by
  rintro ⟨e, he, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
  · exact he (hv (ht ▸ edge_mem_atVertex_tail e))
  · exact he (hv (hh ▸ edge_mem_atVertex_head e))

/-- If a vertex can reach an untouched row or column, one of its incident edges
is still unassigned. -/
theorem scope_not_subset_of_reaches_good {U : Finset (Edge n)} {v w : Vertex n}
    (hw : GoodVertex U w) (hvw : Reachable U v w) : ¬ (atVertex v).variables ⊆ U := by
  intro hsub
  have heq : w = v := by
    clear hw
    induction hvw with
    | refl => rfl
    | tail _ hstep ih =>
      rw [ih] at hstep
      exact (no_adj_of_scope hsub _ hstep).elim
  subst w
  rcases hw with hrow | hcol
  · exact hrow (v, false) (hsub (edge_mem_atVertex_tail (v, false))) rfl
  · exact hcol (v, true) (hsub (edge_mem_atVertex_tail (v, true))) rfl

private theorem goodVertex_of_subset {U T : Finset (Edge n)} (hUT : U ⊆ T)
    {w : Vertex n} (hw : GoodVertex T w) : GoodVertex U w := by
  rcases hw with hrow | hcol
  · exact Or.inl fun e he => hrow e (hUT he)
  · exact Or.inr fun e he => hcol e (hUT he)

/-- The locally visible portion of an assignment also records a hidden violation
in a component meeting an untouched row or column. -/
def Compatible (ℓ : ℕ) (p : PartialAssignment (Edge n)) : Prop :=
  p.domain.card ≤ ℓ ∧ ∃ x d w, HasDefect x d ∧ GoodVertex p.domain w ∧
    Reachable p.domain d w ∧ ∀ e ∈ p.domain, p.fill e = x e

private theorem compatible_locallySatisfying {ℓ : ℕ} {p : PartialAssignment (Edge n)}
    (hp : Compatible ℓ p) : p.LocallySatisfying (instanceAt n) := by
  obtain ⟨_, x, d, w, hdefect, hw, hdw, hagree⟩ := hp
  intro c hc
  obtain ⟨hc, hscope⟩ := Instance.mem_inducedOn.mp hc
  obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hc
  have hne : v ≠ d := by
    intro heq
    subst v
    exact scope_not_subset_of_reaches_good hw hdw hscope
  have hx : (atVertex v).Satisfies x := by
    rw [atVertex_satisfies_iff, hdefect, decide_eq_false hne]
  unfold Constraint.Satisfies at hx ⊢
  have heq :
      (fun i => p.fill ((atVertex v).scope i)) = fun i => x ((atVertex v).scope i) := by
    funext i
    exact hagree _ (hscope (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rwa [heq]

private theorem compatible_restrict {ℓ : ℕ} {p : PartialAssignment (Edge n)}
    (hp : Compatible ℓ p) (S : Finset (Edge n)) (hS : S ⊆ p.domain) :
    Compatible ℓ (p.restrict S hS) := by
  obtain ⟨hcard, x, d, w, hdefect, hw, hreach, hagree⟩ := hp
  refine ⟨(Finset.card_le_card hS).trans hcard, x, d, w, hdefect,
    goodVertex_of_subset hS hw, reachable_of_subset hS hreach, ?_⟩
  intro e he
  have heS : e ∈ S := he
  simpa [PartialAssignment.fill, PartialAssignment.restrict, heS, hS heS] using
    (hagree e (hS heS))

private theorem compatible_extension {ℓ : ℕ} (hℓ : ℓ < n + 2)
    {p : PartialAssignment (Edge n)} (hp : Compatible ℓ p)
    (U : Finset (Edge n)) (hU : p.domain ⊆ U) (hcard : U.card ≤ ℓ) :
    ∃ q, Compatible ℓ q ∧ q.domain = U ∧ q.Extends p := by
  obtain ⟨hpcard, x, d, w, hdefect, hw, hreach, hagree⟩ := hp
  obtain ⟨r, hr⟩ := exists_goodRow U (hcard.trans_lt hℓ)
  let d' : Vertex n := (0, r)
  have hdU : GoodVertex U d' := Or.inl hr
  have hdP := goodVertex_of_subset hU hdU
  have hreachable : Reachable p.domain d d' :=
    hreach.trans (reachable_of_goodVertices (hpcard.trans_lt hℓ) hw hdP)
  obtain ⟨y, hy, hxy⟩ := shift_defect hdefect hreachable
  let q : PartialAssignment (Edge n) := ⟨U, fun e => y e.val⟩
  refine ⟨q, ⟨hcard, y, d', d', hy, hdU, .refl, ?_⟩, rfl, ⟨hU, ?_⟩⟩
  · intro e he
    simp [q, PartialAssignment.fill, he]
  · cases p with
    | mk domain value =>
      change (⟨domain, fun e => y e.val⟩ : PartialAssignment _) = ⟨domain, value⟩
      congr 1
      funext e
      have hv := hagree e.val e.property
      have he := hxy e.val e.property
      simpa [PartialAssignment.fill, e.property, he] using hv.symm

/-- The grid instances admit local strategies of every prescribed finite width once the
side length exceeds the larger width parameter. -/
def strategy (n k ℓ : ℕ) (hℓ : ℓ < n + 2) : LocalStrategy (instanceAt n) k ℓ where
  family := {p | Compatible ℓ p}
  nonempty := by
    refine ⟨⟨∅, fun e => (Finset.notMem_empty e.val e.property).elim⟩, ?_⟩
    refine ⟨by simp, fun _ => false, (0, 0), (0, 0), zero_hasDefect_origin n, ?_, .refl, ?_⟩
    · exact Or.inl (fun e he => (Finset.notMem_empty e he).elim)
    · exact fun e he => (Finset.notMem_empty e he).elim
  localSatisfaction := fun _ => compatible_locallySatisfying
  domainBound := fun _ hp => hp.1
  closedUnderRestriction := fun _ hp S hS => compatible_restrict hp S hS
  extensions := fun _ hp _ U hU hcard => compatible_extension hℓ hp U hU hcard

end ParityTorus

/-- The language of four-variable parity relations has unbounded width. -/
theorem parityLanguage_not_boundedWidth : ¬ parityLanguage.BoundedWidth := by
  rintro ⟨k, ℓ, _, _, hw⟩
  exact ParityTorus.instanceAt_unsatisfiable ℓ <|
    hw _ (ParityTorus.instanceAt_over ℓ) ⟨ParityTorus.strategy ℓ k ℓ (by omega)⟩

end

end Papers.arxiv_2609_32357
