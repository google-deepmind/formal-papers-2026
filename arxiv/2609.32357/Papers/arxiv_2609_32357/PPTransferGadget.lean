/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.PrimitivePositive
public import Papers.arxiv_2609_32357.PPTransferIndex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Replacing a source constraint by a bounded existential gadget

All gadgets are allotted distinct slots in a common variable type. The tag records the
slot of a replacement occurrence, including when different slots produce identical constraints.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open scoped BigOperators

/-- Relabel every argument in the ordered scope, possibly identifying variables. -/
@[expose] def Constraint.relabelScope {V W : Type} (f : V → W)
    (c : Constraint V) : Constraint W :=
  ⟨c.relation, f ∘ c.scope⟩

@[simp]
theorem Constraint.relabelScope_relation {V W : Type} (f : V → W) (c : Constraint V) :
    (c.relabelScope f).relation = c.relation := rfl

@[simp]
theorem Constraint.relabelScope_satisfies {V W : Type} (f : V → W) (c : Constraint V)
    (x : W → Bool) : (c.relabelScope f).Satisfies x ↔ c.Satisfies (x ∘ f) := Iff.rfl

/-- A witness multiset for a bounded equality-free pp definition. -/
structure ReplacementGadget (Γ : Language) (R : BooleanRelation) (a b : ℕ) where
  /-- Number of existential variables. -/
  witnesses : ℕ
  /-- Ordered scopes are recorded in a multiset of occurrences. -/
  atoms : Instance (Fin R.arity ⊕ Fin witnesses)
  /-- The largest allowed number of existential variables. -/
  witnesses_le : witnesses ≤ b
  /-- The largest allowed number of atoms. -/
  atoms_le : atoms.card ≤ a
  /-- Every replacement atom uses one of the allowed target relations. -/
  over : atoms.Over Γ
  /-- Completing a tuple to a solution is equivalent to membership in the source relation. -/
  complete : ∀ x, (∃ y, atoms.IsSolution (Sum.elim x y)) ↔ x ∈ R.tuples

/-- Fix a bounded replacement for each source relation. -/
abbrev ReplacementSystem (Λ Γ : Language) (a b : ℕ) :=
  ∀ R : Λ, ReplacementGadget Γ R.val a b

theorem nonempty_replacementSystem {Λ Γ : Language} {a b : ℕ}
    (h : ∀ R ∈ Λ, Γ.BoundedEqualityFreePPDefines R a b) :
    Nonempty (ReplacementSystem Λ Γ a b) := by
  have hw (R : Λ) : Nonempty (ReplacementGadget Γ R.val a b) := by
    obtain ⟨n, I, hn, hcard, hI, hcomplete⟩ :=
      replacement_constraints_of_boundedEqualityFreePPDefines (h R.val R.property)
    exact ⟨⟨n, I, hn, hcard, hI, hcomplete⟩⟩
  exact ⟨fun R => Classical.choice (hw R)⟩

namespace ReplacementSystem

variable {Λ Γ : Language} {a b K : ℕ} {V ι : Type}

/-- Original variables and `K` disjoint spare blocks of `b` variables. -/
abbrev Augmented (V : Type) (K b : ℕ) := V ⊕ (Fin K × Fin b)

/-- The inclusion of the original variables in the expanded instance. -/
def originalEmbedding : V ↪ Augmented V K b := ⟨Sum.inl, Sum.inl_injective⟩

private def blockScope (c : Constraint V) (s : Fin K) {n : ℕ} (hb : n ≤ b) :
    Fin c.relation.arity ⊕ Fin n → Augmented V K b :=
  Sum.elim (Sum.inl ∘ c.scope) (fun i => Sum.inr (s, Fin.castLE hb i))

/-- Instantiate one replacement block with the original scope and its assigned spare variables. -/
def block (g : ReplacementSystem Λ Γ a b) (s : Fin K) (c : Constraint V) :
    Instance (Augmented V K b) :=
  if hc : c.relation ∈ Λ then
    let G := g ⟨c.relation, hc⟩
    G.atoms.map (Constraint.relabelScope (blockScope c s G.witnesses_le))
  else 0

theorem block_card_le (g : ReplacementSystem Λ Γ a b) (s : Fin K) (c : Constraint V) :
    (g.block s c).card ≤ a := by
  unfold block
  split
  next h => simpa only [Multiset.card_map] using (g ⟨c.relation, h⟩).atoms_le
  next => simp

theorem block_over (g : ReplacementSystem Λ Γ a b) (s : Fin K) (c : Constraint V) :
    (g.block s c).Over Γ := by
  intro d hd
  unfold block at hd
  split at hd
  next h =>
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hd
    exact (g ⟨c.relation, h⟩).over e he
  next => exact False.elim (Multiset.notMem_zero _ hd)

private theorem isSolution_relabelScope {W : Type} {I : Instance V} (f : V → W) (x : W → Bool) :
    Instance.IsSolution (I.map (Constraint.relabelScope f)) x ↔ I.IsSolution (x ∘ f) := by
  simp only [Instance.IsSolution, Multiset.mem_map]
  constructor
  · intro h c hc
    exact (Constraint.relabelScope_satisfies _ _ _).mp (h (c.relabelScope f) ⟨c, hc, rfl⟩)
  · rintro h _ ⟨c, hc, rfl⟩
    exact (Constraint.relabelScope_satisfies _ _ _).mpr (h c hc)

/-- A solution of an instantiated gadget satisfies the corresponding source constraint. -/
theorem satisfies_of_isSolution_block (g : ReplacementSystem Λ Γ a b) (s : Fin K)
    (c : Constraint V) (hc : c.relation ∈ Λ) (x : Augmented V K b → Bool)
    (hx : (g.block s c).IsSolution x) : c.Satisfies (x ∘ originalEmbedding) := by
  let G := g ⟨c.relation, hc⟩
  rw [block, dite_eq_left hc, isSolution_relabelScope] at hx
  let y := fun j => x (Sum.inr (s, Fin.castLE G.witnesses_le j))
  have h : x ∘ blockScope c s G.witnesses_le =
      Sum.elim (fun i => x (originalEmbedding (c.scope i))) y := by
    funext i
    cases i <;> rfl
  exact (G.complete _).mp ⟨y, h ▸ hx⟩

/-- A source tuple satisfying the constraint supplies values in its own spare block. -/
theorem exists_block_solution (g : ReplacementSystem Λ Γ a b) (s : Fin K)
    (c : Constraint V) (hc : c.relation ∈ Λ) (x : V → Bool) (hx : c.Satisfies x) :
    ∃ y : Fin b → Bool, ∀ z : Fin K × Fin b → Bool, (∀ i, z (s, i) = y i) →
      (g.block s c).IsSolution (Sum.elim x z) := by
  let G := g ⟨c.relation, hc⟩
  obtain ⟨w, hw⟩ := (G.complete (x ∘ c.scope)).mpr hx
  let y (j : Fin b) := if hj : j.val < G.witnesses then w ⟨j.val, hj⟩ else false
  refine ⟨y, fun z h => ?_⟩
  rw [block, dite_eq_left hc, isSolution_relabelScope]
  have heq : Sum.elim x z ∘ blockScope c s G.witnesses_le = Sum.elim (x ∘ c.scope) w := by
    funext i
    cases i with
    | inl j => rfl
    | inr j =>
      change z (s, Fin.castLE G.witnesses_le j) = w j
      rw [h]
      simp [y, j.isLt]
  exact heq.symm ▸ hw

/-- Any variable of an instantiated atom comes from the source scope or its own spare block. -/
theorem mem_variables_of_mem_block [DecidableEq V] (g : ReplacementSystem Λ Γ a b)
    (s : Fin K) (c : Constraint V) {e : Constraint (Augmented V K b)} (he : e ∈ g.block s c)
    {v : Augmented V K b} (hv : v ∈ e.variables) :
    (∃ u ∈ c.variables, v = Sum.inl u) ∨ ∃ j, v = Sum.inr (s, j) := by
  unfold block at he
  split at he
  next h =>
    obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    change (∃ u ∈ c.variables, blockScope c s _ (d.scope i) = Sum.inl u) ∨
      ∃ j, blockScope c s _ (d.scope i) = Sum.inr (s, j)
    cases hval : d.scope i with
    | inl t => exact .inl ⟨c.scope t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, rfl⟩
    | inr t => exact .inr ⟨_, rfl⟩
  next => exact False.elim (Multiset.notMem_zero _ he)

/-- A satisfying assignment for an expanded gadget transfers to any assignment agreeing on
its source variables and its own spare block. -/
theorem block_isSolution_of_agree [DecidableEq V] (g : ReplacementSystem Λ Γ a b)
    (s : Fin K) (c : Constraint V) (x y : Augmented V K b → Bool)
    (hx : (g.block s c).IsSolution x)
    (hOrig : ∀ u ∈ c.variables, y (Sum.inl u) = x (Sum.inl u))
    (hSpare : ∀ j, y (Sum.inr (s, j)) = x (Sum.inr (s, j))) : (g.block s c).IsSolution y := by
  intro e he
  have heq : (fun i => y (e.scope i)) = fun i => x (e.scope i) := by
    funext i
    have hv : e.scope i ∈ e.variables := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rcases g.mem_variables_of_mem_block s c he hv with ⟨u, hu, h⟩ | ⟨j, h⟩
    · rw [h, hOrig u hu]
    · rw [h, hSpare j]
  change (fun i => y (e.scope i)) ∈ e.relation.tuples
  rw [heq]
  exact hx e he

/-- The replacement multiset with each occurrence tagged by its assigned block. -/
def expansion [Fintype ι] (g : ReplacementSystem Λ Γ a b) (c : ι → Constraint V)
    (slot : ι ↪ Fin K) : Multiset (Fin K × Constraint (Augmented V K b)) :=
  ∑ i, (g.block (slot i) (c i)).map fun e => (slot i, e)

theorem expansion_card_le [Fintype ι] (g : ReplacementSystem Λ Γ a b) (c : ι → Constraint V)
    (slot : ι ↪ Fin K) : (g.expansion c slot).card ≤ a * Fintype.card ι := by
  simp only [expansion, Multiset.card_sum, Multiset.card_map]
  calc
    _ ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => g.block_card_le (slot i) (c i)
    _ = _ := by simp [Nat.mul_comm]

theorem expansion_over [Fintype ι] (g : ReplacementSystem Λ Γ a b) (c : ι → Constraint V)
    (slot : ι ↪ Fin K) : Instance.Over ((g.expansion c slot).map Prod.snd) Γ := by
  intro e he
  obtain ⟨⟨s, d⟩, htag, rfl⟩ := Multiset.mem_map.mp he
  rw [expansion, Multiset.mem_sum] at htag
  obtain ⟨i, _, hi⟩ := htag
  obtain ⟨d, hd, heq⟩ := Multiset.mem_map.mp hi
  cases heq
  exact g.block_over (slot i) (c i) d hd

theorem expansion_reindex {J : Type} [Fintype ι] [Fintype J]
    (g : ReplacementSystem Λ Γ a b) (c : J → Constraint V) (slot : J ↪ Fin K) (e : ι ≃ J) :
    g.expansion (c ∘ e) (e.toEmbedding.trans slot) = g.expansion c slot := by
  unfold expansion
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Distinct slots allow each local existential witness to be extended simultaneously. -/
theorem expansion_satisfiable [Fintype ι] (g : ReplacementSystem Λ Γ a b)
    (c : ι → Constraint V) (slot : ι ↪ Fin K) (hc : ∀ i, (c i).relation ∈ Λ)
    (hsat : Instance.Satisfiable (indexedMultiset c)) :
    Instance.Satisfiable ((g.expansion c slot).map Prod.snd) := by
  classical
  obtain ⟨x, hx⟩ := hsat
  let G (i : ι) := g ⟨(c i).relation, hc i⟩
  have hloc (i : ι) : ∃ y, (G i).atoms.IsSolution (Sum.elim (x ∘ (c i).scope) y) :=
    ((G i).complete _).mpr (hx _ ((mem_indexedMultiset c (c i)).mpr ⟨i, rfl⟩))
  choose w hw using hloc
  let fill (i : ι) (j : Fin b) :=
    if hj : j.val < (G i).witnesses then w i ⟨j.val, hj⟩ else false
  let fillAll := Function.extend slot fill (fun _ _ => false)
  let y : Augmented V K b → Bool := Sum.elim x (fun p => fillAll p.1 p.2)
  have hfill (i : ι) : y ∘ blockScope (c i) (slot i) (G i).witnesses_le =
      Sum.elim (x ∘ (c i).scope) (w i) := by
    funext v
    cases v with
    | inl j => rfl
    | inr j =>
      simp only [y, Function.comp_apply, blockScope, Sum.elim_inr, fillAll,
        slot.injective.extend_apply, fill, Fin.val_castLE, j.isLt, dite_eq_left]
  refine ⟨y, ?_⟩
  intro e he
  obtain ⟨⟨s, d⟩, htag, rfl⟩ := Multiset.mem_map.mp he
  rw [expansion, Multiset.mem_sum] at htag
  obtain ⟨i, _, hi⟩ := htag
  obtain ⟨d, hd, heq⟩ := Multiset.mem_map.mp hi
  cases heq
  have hlocal : (g.block (slot i) (c i)).IsSolution y := by
    rw [block, dite_eq_left (hc i), isSolution_relabelScope, hfill i]
    exact hw i
  exact hlocal d hd

private def taggedBlock (g : ReplacementSystem Λ Γ a b) (c : Constraint V) (s : Fin K) :
    Multiset (Fin K × Constraint (Augmented V K b)) :=
  (g.block s c).map fun e => (s, e)

/-- The tagged multiset of exactly one source occurrence's replacement atoms. -/
def occurrenceBlock (g : ReplacementSystem Λ Γ a b) (c : ι → Constraint V)
    (slot : ι ↪ Fin K) (i : ι) : Multiset (Fin K × Constraint (Augmented V K b)) :=
  taggedBlock g (c i) (slot i)

theorem occurrenceBlock_eq_map (g : ReplacementSystem Λ Γ a b) (c : ι → Constraint V)
    (slot : ι ↪ Fin K) (i : ι) :
    g.occurrenceBlock c slot i = (g.block (slot i) (c i)).map (fun e => (slot i, e)) := by
  simp only [occurrenceBlock, taggedBlock]

theorem occurrenceBlock_card_le (g : ReplacementSystem Λ Γ a b)
    (c : ι → Constraint V) (slot : ι ↪ Fin K) (i : ι) :
    (g.occurrenceBlock c slot i).card ≤ a := by
  simpa only [occurrenceBlock, taggedBlock, Multiset.card_map] using
    g.block_card_le (slot i) (c i)

theorem expansion_eq_sum_blocks [Fintype ι] (g : ReplacementSystem Λ Γ a b)
    (c : ι → Constraint V) (slot : ι ↪ Fin K) :
    g.expansion c slot = ∑ i, g.occurrenceBlock c slot i := by
  simp only [expansion, occurrenceBlock, taggedBlock]

/-- The slot injection for the constraints remaining after one occurrence is deleted. -/
@[expose] def remainingSlots (slot : ι ↪ Fin K) (i : ι) : {j // j ≠ i} ↪ Fin K :=
  (⟨Subtype.val, Subtype.val_injective⟩ : {j // j ≠ i} ↪ ι).trans slot

@[simp]
theorem remainingSlots_apply (slot : ι ↪ Fin K) (i : ι) (j : {j // j ≠ i}) :
    remainingSlots slot i j = slot j.val := rfl

/-- Deleting a source occurrence removes its block while leaving the labels of every other
replacement atom unchanged. -/
theorem expansion_eq_add_remaining [Fintype ι] [DecidableEq ι]
    (g : ReplacementSystem Λ Γ a b) (c : ι → Constraint V) (slot : ι ↪ Fin K) (i : ι) :
    g.expansion c slot = g.occurrenceBlock c slot i +
      g.expansion (fun j : {j // j ≠ i} => c j.val) (remainingSlots slot i) := by
  classical
  let f := g.occurrenceBlock c slot
  have hmem : f i ∈ indexedMultiset f := (mem_indexedMultiset f _).mpr ⟨i, rfl⟩
  have h := Multiset.cons_erase hmem
  rw [← indexedMultiset_delete f i] at h
  have hs := congrArg Multiset.sum h
  simpa only [Multiset.sum_cons, indexedMultiset_sum, expansion_eq_sum_blocks,
    f, occurrenceBlock, remainingSlots_apply] using hs.symm

/-- For any assignment, each violated source occurrence has a missing replacement atom or a
violated retained atom in its own tagged block. -/
theorem source_violations_le_missing_add_violations [Fintype ι]
    (g : ReplacementSystem Λ Γ a b) (c : ι → Constraint V) (slot : ι ↪ Fin K)
    (hc : ∀ i, (c i).relation ∈ Λ) (x : Augmented V K b → Bool)
    {S : Multiset (Fin K × Constraint (Augmented V K b))} (hS : S ≤ g.expansion c slot) :
    Instance.violations (indexedMultiset c) (x ∘ originalEmbedding) ≤
      (g.expansion c slot).card - S.card + Instance.violations (S.map Prod.snd) x := by
  classical
  let E := g.expansion c slot
  let D := E - S + S.filter fun e => ¬ e.2.Satisfies x
  let B := (Finset.univ : Finset ι).filter fun i => ¬ (c i).Satisfies (x ∘ originalEmbedding)
  have heq : Instance.violations (indexedMultiset c) (x ∘ originalEmbedding) = B.card := by
    simp only [Instance.violations, indexedMultiset, Multiset.filter_map, Multiset.card_map,
      B, Finset.card, Finset.filter_val]
    rfl
  have hcard : D.card = E.card - S.card + Instance.violations (S.map Prod.snd) x := by
    have hs : S ≤ E := hS
    simp only [D, Multiset.card_add, Multiset.card_sub hs, Instance.violations,
      Multiset.filter_map, Multiset.card_map, Function.comp_def]
  have hsubset : B.map slot ⊆ D.toFinset.image Prod.fst := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hs
    have hbad := (Finset.mem_filter.mp hi).2
    have hbadG : ¬ (g.block (slot i) (c i)).IsSolution x :=
      fun hx => hbad (g.satisfies_of_isSolution_block (slot i) (c i) (hc i) x hx)
    obtain ⟨d, hd, hdx⟩ : ∃ d ∈ g.block (slot i) (c i), ¬ d.Satisfies x := by
      unfold Instance.IsSolution at hbadG
      push Not at hbadG
      exact hbadG
    have hdE : (slot i, d) ∈ E := by
      apply Multiset.mem_sum.mpr
      exact ⟨i, Finset.mem_univ _, Multiset.mem_map.mpr ⟨d, hd, rfl⟩⟩
    have hmem : (slot i, d) ∈ D := by
      change (slot i, d) ∈ E - S + S.filter (fun e => ¬e.2.Satisfies x)
      by_cases hs : (slot i, d) ∈ S
      · exact Multiset.mem_add.mpr (.inr (Multiset.mem_filter.mpr ⟨hs, hdx⟩))
      · have hsub : (slot i, d) ∈ E - S + S := by rwa [tsub_add_cancel_of_le hS]
        exact Multiset.mem_add.mpr (.inl ((Multiset.mem_add.mp hsub).resolve_right hs))
    exact Finset.mem_image.mpr ⟨(slot i, d), Multiset.mem_toFinset.mpr hmem, rfl⟩
  rw [heq, ← hcard, ← Finset.card_map slot]
  exact (Finset.card_le_card hsubset).trans <|
    Finset.card_image_le.trans (Multiset.toFinset_card_le D)

end ReplacementSystem

end

end

end Papers.arxiv_2609_32357
