/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.PPTransferGadget
public import Papers.arxiv_2609_32357.LocalConsistency
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Bounded width transfers through equality-free pp definitions

A partial assignment to new variables remembers a local solution of each touched gadget.
The source partial assignment therefore includes the entire source scope of each such gadget.
An additional scope of room handles a visible atom in a gadget with no visible spare variables.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open scoped BigOperators
open ReplacementSystem

variable {Λ Γ : Language} {a b n : ℕ} {V : Type} [DecidableEq V]

private def sourceVariables (c : Fin n → Constraint V) : Augmented V n b → Finset V
  | .inl v => {v}
  | .inr (i, _) => (c i).variables

private def sourceSupport (c : Fin n → Constraint V) (U : Finset (Augmented V n b)) : Finset V :=
  U.biUnion (sourceVariables c)

private def touches (U : Finset (Augmented V n b)) (i : Fin n) : Prop :=
  ∃ j : Fin b, Sum.inr (i, j) ∈ U

private theorem sourceSupport_mono (c : Fin n → Constraint V) {U T : Finset (Augmented V n b)}
    (h : U ⊆ T) : sourceSupport c U ⊆ sourceSupport c T := by
  intro v hv
  obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨x, h hx, hvx⟩

private theorem sourceSupport_inl (c : Fin n → Constraint V) {U : Finset (Augmented V n b)}
    {v : V} (hv : Sum.inl v ∈ U) : v ∈ sourceSupport c U :=
  Finset.mem_biUnion.mpr ⟨Sum.inl v, hv, Finset.mem_singleton_self _⟩

private theorem sourceSupport_contains_scope (c : Fin n → Constraint V)
    {U : Finset (Augmented V n b)} {i : Fin n} (hi : touches U i) :
    (c i).variables ⊆ sourceSupport c U := by
  obtain ⟨j, hj⟩ := hi
  exact fun v hv => Finset.mem_biUnion.mpr ⟨Sum.inr (i, j), hj, hv⟩

private theorem sourceScope_card_le (c : Fin n → Constraint V)
    (hc : ∀ i, (c i).relation ∈ Λ) (i : Fin n) :
    (c i).variables.card ≤ max 1 Λ.maxArity :=
  ((c i).variables_card_le_arity.trans (Language.arity_le_maxArity (hc i))).trans
    (le_max_right _ _)

private theorem sourceSupport_card_le (c : Fin n → Constraint V) (hc : ∀ i, (c i).relation ∈ Λ)
    (U : Finset (Augmented V n b)) : (sourceSupport c U).card ≤ max 1 Λ.maxArity * U.card := by
  classical
  calc
    _ ≤ ∑ v ∈ U, (sourceVariables c v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ U, max 1 Λ.maxArity := by
      apply Finset.sum_le_sum
      rintro (v | ⟨i, j⟩) _
      · simp [sourceVariables]
      · exact sourceScope_card_le c hc i
    _ = _ := by simp [Nat.mul_comm]

private def truncate {X : Type} (U : Finset X) (x : X → Bool) : PartialAssignment X :=
  ⟨U, fun v => x v.val⟩

private theorem truncate_fill {X : Type} [DecidableEq X] (U : Finset X) (x : X → Bool)
    {v : X} (hv : v ∈ U) : (truncate U x).fill v = x v := by
  simp [truncate, PartialAssignment.fill, hv]

private theorem truncate_fill_eq {X : Type} [DecidableEq X] (p : PartialAssignment X) :
    truncate p.domain p.fill = p := by
  cases p with
  | mk U x =>
    change PartialAssignment.mk U (fun v => (PartialAssignment.mk U x).fill v.val) = _
    congr 1
    funext v
    simp [PartialAssignment.fill, v.property]

private theorem extends_truncate_of_agree {X : Type} [DecidableEq X]
    (p : PartialAssignment X) (U : Finset X) (x : X → Bool) (hU : p.domain ⊆ U)
    (hx : ∀ v ∈ p.domain, x v = p.fill v) : (truncate U x).Extends p := by
  refine ⟨hU, ?_⟩
  change truncate p.domain x = p
  calc
    _ = truncate p.domain p.fill :=
      congrArg (PartialAssignment.mk p.domain) (funext fun t => hx t.val t.property)
    _ = _ := truncate_fill_eq p

private def translatedInstance (g : ReplacementSystem Λ Γ a b) (c : Fin n → Constraint V) :
    Instance (Augmented V n b) :=
  (g.expansion c (Function.Embedding.refl (Fin n))).map Prod.snd

omit [DecidableEq V] in
private theorem mem_translatedInstance (g : ReplacementSystem Λ Γ a b)
    (c : Fin n → Constraint V) (e : Constraint (Augmented V n b)) :
    e ∈ translatedInstance g c ↔ ∃ i, e ∈ g.block i (c i) := by
  constructor
  · intro h
    obtain ⟨⟨s, d⟩, htag, rfl⟩ := Multiset.mem_map.mp h
    rw [expansion_eq_sum_blocks, Multiset.mem_sum] at htag
    obtain ⟨i, _, hi⟩ := htag
    rw [g.occurrenceBlock_eq_map] at hi
    obtain ⟨f, hf, hiseq⟩ := Multiset.mem_map.mp hi
    cases hiseq
    exact ⟨i, hf⟩
  · rintro ⟨i, hi⟩
    refine Multiset.mem_map.mpr ⟨(i, e), ?_, rfl⟩
    rw [expansion_eq_sum_blocks, Multiset.mem_sum]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [g.occurrenceBlock_eq_map]
    exact Multiset.mem_map.mpr ⟨e, hi, rfl⟩

omit [DecidableEq V] in
private theorem satisfy_of_translatedInstance (g : ReplacementSystem Λ Γ a b)
    (c : Fin n → Constraint V) (hc : ∀ i, (c i).relation ∈ Λ)
    (h : Instance.Satisfiable (translatedInstance g c)) :
    Instance.Satisfiable (indexedMultiset c) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x ∘ originalEmbedding, fun d hd => ?_⟩
  obtain ⟨i, rfl⟩ := (mem_indexedMultiset c d).mp hd
  exact g.satisfies_of_isSolution_block i (c i) (hc i) x
    (fun e he => hx e ((mem_translatedInstance g c e).mpr ⟨i, he⟩))

private def liftedFamily {k ℓ L : ℕ} (g : ReplacementSystem Λ Γ a b)
    (c : Fin n → Constraint V) (H : LocalStrategy (indexedMultiset c) k L) :
    Set (PartialAssignment (Augmented V n b)) :=
  {p | p.domain.card ≤ ℓ ∧ ∃ q ∈ H.family, q.domain = sourceSupport c p.domain ∧
    ∃ z : Fin n × Fin b → Bool,
      (∀ i, touches p.domain i → (g.block i (c i)).IsSolution (Sum.elim q.fill z)) ∧
      ∀ v ∈ p.domain, p.fill v = Sum.elim q.fill z v}

private theorem source_satisfies_of_scope_subset {k L : ℕ} {c : Fin n → Constraint V}
    (H : LocalStrategy (indexedMultiset c) k L) {q : PartialAssignment V} (hq : q ∈ H.family)
    (i : Fin n) (hi : (c i).variables ⊆ q.domain) : (c i).Satisfies q.fill :=
  H.localSatisfaction q hq (c i)
    (Instance.mem_inducedOn.mpr ⟨(mem_indexedMultiset c _).mpr ⟨i, rfl⟩, hi⟩)

private theorem liftedFamily_isLocal {ℓ : ℕ} (g : ReplacementSystem Λ Γ a b)
    (c : Fin n → Constraint V) (hc : ∀ i, (c i).relation ∈ Λ)
    (H : LocalStrategy (indexedMultiset c) (max 1 Λ.maxArity * ℓ)
      (max 1 Λ.maxArity * ℓ + max 1 Λ.maxArity))
    (p : PartialAssignment (Augmented V n b)) (hp : p ∈ liftedFamily (ℓ := ℓ) g c H) :
    p.LocallySatisfying (translatedInstance g c) := by
  classical
  obtain ⟨hcard, q, hq, hdom, z, hz, hval⟩ := hp
  intro e he
  obtain ⟨he, heU⟩ := Instance.mem_inducedOn.mp he
  obtain ⟨i, hei⟩ := (mem_translatedInstance g c e).mp he
  by_cases hi : touches p.domain i
  · have h := hz i hi e hei
    have heq : (fun j => p.fill (e.scope j)) = fun j => Sum.elim q.fill z (e.scope j) := by
      funext j
      exact hval _ (heU (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    change (fun j => p.fill (e.scope j)) ∈ e.relation.tuples
    rw [heq]
    exact h
  · let T := q.domain ∪ (c i).variables
    have hqCard : q.domain.card ≤ max 1 Λ.maxArity * ℓ := by
      rw [hdom]
      exact (sourceSupport_card_le c hc p.domain).trans (Nat.mul_le_mul_left _ hcard)
    have hT : T.card ≤ max 1 Λ.maxArity * ℓ + max 1 Λ.maxArity :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add hqCard (sourceScope_card_le c hc i))
    obtain ⟨r, hr, hrdom, hext⟩ := H.extensions q hq hqCard T Finset.subset_union_left hT
    have hrSat := source_satisfies_of_scope_subset H hr i
      (hrdom ▸ (Finset.subset_union_right : (c i).variables ⊆ T))
    obtain ⟨w, hw⟩ := g.exists_block_solution i (c i) (hc i) r.fill hrSat
    let y : Fin n × Fin b → Bool := fun j => w j.2
    have hsol := hw y (fun _ => rfl) e hei
    have heq : (fun j => p.fill (e.scope j)) = fun j => Sum.elim r.fill y (e.scope j) := by
      funext j
      have hj : e.scope j ∈ e.variables := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      rcases g.mem_variables_of_mem_block i (c i) hei hj with ⟨u, _, h⟩ | ⟨v, h⟩
      · have hu : Sum.inl u ∈ p.domain := h ▸ heU hj
        rw [h, hval _ hu]
        exact (PartialAssignment.fill_eq_of_extends hext (hdom ▸ sourceSupport_inl c hu)).symm
      · exact (hi ⟨v, h ▸ heU hj⟩).elim
    change (fun j => p.fill (e.scope j)) ∈ e.relation.tuples
    rw [heq]
    exact hsol

private theorem liftedFamily_restrict {k ℓ L : ℕ} (g : ReplacementSystem Λ Γ a b)
    (c : Fin n → Constraint V) (H : LocalStrategy (indexedMultiset c) k L)
    (p : PartialAssignment (Augmented V n b)) (hp : p ∈ liftedFamily (ℓ := ℓ) g c H)
    (U : Finset (Augmented V n b)) (hU : U ⊆ p.domain) :
    p.restrict U hU ∈ liftedFamily (ℓ := ℓ) g c H := by
  obtain ⟨hcard, q, hq, hdom, z, hz, hval⟩ := hp
  have hsub : sourceSupport c U ⊆ q.domain := hdom ▸ sourceSupport_mono c hU
  let r := q.restrict (sourceSupport c U) hsub
  refine ⟨(Finset.card_le_card hU).trans hcard,
    r, H.closedUnderRestriction q hq _ hsub, rfl, z, ?_, ?_⟩
  · intro i hi
    have hOld : touches p.domain i := by
      obtain ⟨j, hj⟩ := hi
      exact ⟨j, hU hj⟩
    refine g.block_isSolution_of_agree i (c i) _ _ (hz i hOld) ?_ (fun _ => rfl)
    exact fun v hv => PartialAssignment.fill_restrict_of_mem q _ hsub
      (sourceSupport_contains_scope c hi hv)
  · intro v hv
    have hV : v ∈ U := hv
    rw [PartialAssignment.fill_restrict_of_mem p U hU hV, hval _ (hU hV)]
    cases v with
    | inr j => rfl
    | inl v => exact (PartialAssignment.fill_restrict_of_mem q _ hsub
        (sourceSupport_inl c hV)).symm

private theorem liftedFamily_extend {ℓ : ℕ} (g : ReplacementSystem Λ Γ a b)
    (c : Fin n → Constraint V) (hc : ∀ i, (c i).relation ∈ Λ)
    (H : LocalStrategy (indexedMultiset c) (max 1 Λ.maxArity * ℓ)
      (max 1 Λ.maxArity * ℓ + max 1 Λ.maxArity))
    (p : PartialAssignment (Augmented V n b)) (hp : p ∈ liftedFamily (ℓ := ℓ) g c H)
    (T : Finset (Augmented V n b)) (hT : p.domain ⊆ T) (hTcard : T.card ≤ ℓ) :
    ∃ r ∈ liftedFamily (ℓ := ℓ) g c H, r.domain = T ∧ r.Extends p := by
  classical
  obtain ⟨hcard, q, hq, hdom, z, hz, hval⟩ := hp
  have hqCard : q.domain.card ≤ max 1 Λ.maxArity * ℓ := by
    rw [hdom]
    exact (sourceSupport_card_le c hc p.domain).trans (Nat.mul_le_mul_left _ hcard)
  have hT' : (sourceSupport c T).card ≤ max 1 Λ.maxArity * ℓ + max 1 Λ.maxArity :=
    (sourceSupport_card_le c hc T).trans
      ((Nat.mul_le_mul_left _ hTcard).trans (Nat.le_add_right _ _))
  obtain ⟨r, hr, hrdom, hext⟩ := H.extensions q hq hqCard (sourceSupport c T)
    (hdom ▸ sourceSupport_mono c hT) hT'
  have hWitness (i : Fin n) (hi : touches T i) := g.exists_block_solution i (c i) (hc i) r.fill
    (source_satisfies_of_scope_subset H hr i (hrdom ▸ sourceSupport_contains_scope c hi))
  let w (v : Fin n × Fin b) : Bool :=
    if touches p.domain v.1 then z v
    else if hi : touches T v.1 then (hWitness v.1 hi).choose v.2 else false
  let x := Sum.elim r.fill w
  refine ⟨truncate T x, ⟨hTcard, r, hr, hrdom, w, ?_, fun _ h => truncate_fill T x h⟩,
    rfl, extends_truncate_of_agree p T x hT ?_⟩
  · intro i hi
    change touches T i at hi
    by_cases hOld : touches p.domain i
    · refine g.block_isSolution_of_agree i (c i) _ _ (hz i hOld) ?_ ?_
      · exact fun v hv => PartialAssignment.fill_eq_of_extends hext
          (hdom ▸ sourceSupport_contains_scope c hOld hv)
      · intro j
        simp [w, hOld]
    · exact (hWitness i hi).choose_spec w (fun j => by simp [w, hOld, hi])
  · intro v hv
    rw [hval v hv]
    cases v with
    | inl v => exact PartialAssignment.fill_eq_of_extends hext (hdom ▸ sourceSupport_inl c hv)
    | inr v =>
      have hi : touches p.domain v.1 := ⟨v.2, by simpa using hv⟩
      simp [x, w, hi]

private theorem liftedStrategy {k ℓ : ℕ} (g : ReplacementSystem Λ Γ a b)
    (c : Fin n → Constraint V) (hc : ∀ i, (c i).relation ∈ Λ)
    (H : LocalStrategy (indexedMultiset c) (max 1 Λ.maxArity * ℓ)
      (max 1 Λ.maxArity * ℓ + max 1 Λ.maxArity)) :
    Nonempty (LocalStrategy (translatedInstance g c) k ℓ) := by
  refine ⟨⟨liftedFamily g c H, ?_, liftedFamily_isLocal g c hc H,
    fun _ hp => hp.1, liftedFamily_restrict g c H, ?_⟩⟩
  · obtain ⟨q, hq, hqDom⟩ := H.exists_on ∅ (by simp)
    let p := truncate (∅ : Finset (Augmented V n b)) (fun _ => false)
    have hp : p.domain = ∅ := rfl
    refine ⟨p, ?_⟩
    refine ⟨by simp [hp], q, hq, by simp [hp, sourceSupport, hqDom],
      fun _ => false, ?_, ?_⟩
    · rintro i ⟨j, hj⟩
      simp [hp] at hj
    · intro v hv
      simp [hp] at hv
  · intro p hp _ T hT hTcard
    exact liftedFamily_extend g c hc H p hp T hT hTcard

/-- Bounded width is inherited by any finite language interpreted by equality-free pp
definitions over a bounded-width language. -/
theorem Language.boundedWidth_of_equalityFreePPDefines (hΓ : Γ.BoundedWidth)
    (h : ∀ R ∈ Λ, Γ.EqualityFreePPDefines R) : Λ.BoundedWidth := by
  classical
  obtain ⟨a, b, _, hab⟩ := exists_boundedEqualityFreePPDefines h
  obtain ⟨g⟩ := nonempty_replacementSystem hab
  obtain ⟨k, ℓ, hk, hkℓ, hwidth⟩ := hΓ
  let B := max 1 Λ.maxArity
  have hB : 1 ≤ B := le_max_left _ _
  have hL : 1 ≤ B * ℓ := Nat.mul_pos (by omega) (by omega)
  refine ⟨B * ℓ, B * ℓ + B, hL, Nat.le_add_right _ _, ?_⟩
  intro W _ _ I hI hLocal
  obtain ⟨H⟩ := hLocal
  obtain ⟨c, hc⟩ := exists_indexedMultiset I
  have hOver (i : Fin I.card) : (c i).relation ∈ Λ :=
    hI _ (hc ▸ (mem_indexedMultiset c _).mpr ⟨i, rfl⟩)
  have hH : LocalStrategy (indexedMultiset c) (B * ℓ) (B * ℓ + B) := hc.symm ▸ H
  have htarget := hwidth (translatedInstance g c)
    (g.expansion_over c (Function.Embedding.refl _)) (liftedStrategy g c hOver hH)
  exact hc ▸ satisfy_of_translatedInstance g c hOver htarget

end

end

end Papers.arxiv_2609_32357
