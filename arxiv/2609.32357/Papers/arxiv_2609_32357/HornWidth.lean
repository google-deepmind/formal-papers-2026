/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Horn
public import Papers.arxiv_2609_32357.LocalConsistency

/-!
# Bounded width of Horn and dual-Horn languages

This proves the Horn and dual-Horn sufficient conditions of Proposition 2.9.
The assignment uses the distinguished bit when all strategy members on the
singleton domain force that bit. A failed Horn clause then forces its head in
every strategy member on its scope, contradicting the extension property.
-/

namespace Papers.arxiv_2609_32357

public section

open BooleanFunction (Literal evalClause evalClause_eq_true_iff)

private theorem fill_restrict {V : Type} [DecidableEq V] (p : PartialAssignment V)
    {U : Finset V} (hU : U ⊆ p.domain) {v : V} (hv : v ∈ U) :
    (p.restrict U hU).fill v = p.fill v := by
  simp [PartialAssignment.restrict, PartialAssignment.fill, hv, hU hv]

/-- A Horn or dual-Horn language has width `(1, max 1 Γ.maxArity)`. -/
theorem Language.hasWidth_of_hornAt {Γ : Language} {bias : Bool} (hΓ : Γ.HornAt bias) :
    Γ.HasWidth 1 (max 1 Γ.maxArity) := by
  classical
  refine ⟨le_rfl, le_max_left _ _, ?_⟩
  intro V _ _ I hI hStrategy
  obtain ⟨H⟩ := hStrategy
  let x (v : V) : Bool :=
    if ∀ p ∈ H.family, p.domain = {v} → p.fill v = bias then bias else !bias
  have hx (v : V) : x v = bias ↔ ∀ p ∈ H.family, p.domain = {v} → p.fill v = bias := by
    by_cases h : ∀ p ∈ H.family, p.domain = {v} → p.fill v = bias
    · simp [x]
    · cases bias <;> simp [x, h]
  have hforced (p : PartialAssignment V) (hp : p ∈ H.family) {v : V} (hv : v ∈ p.domain)
      (hb : x v = bias) : p.fill v = bias := by
    have hsub : {v} ⊆ p.domain := Finset.singleton_subset_iff.mpr hv
    have hr := H.closedUnderRestriction p hp {v} hsub
    have he := (hx v).mp hb (p.restrict {v} hsub) hr rfl
    rwa [fill_restrict p hsub (Finset.mem_singleton_self v)] at he
  refine ⟨x, fun c hc => ?_⟩
  obtain ⟨F, hF, hdef⟩ := hΓ _ (hI c hc)
  apply (hdef _).mpr
  intro C hC
  by_contra hbad
  have hscope (i : Fin c.relation.arity) : c.scope i ∈ c.variables :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hcard : c.variables.card ≤ max 1 Γ.maxArity :=
    (Finset.card_image_le.trans (by simp)).trans
      ((Language.arity_le_maxArity (hI c hc)).trans (le_max_right _ _))
  have hnot (l : Literal c.relation.arity) (hl : l ∈ C) :
      x (c.scope l.var) ≠ l.polarity := fun heq =>
    hbad (evalClause_eq_true_iff.mpr ⟨l, hl, (Literal.eval_eq_true_iff _ _).mpr heq⟩)
  have hhead (p : PartialAssignment V) (hp : p ∈ H.family)
      (hd : p.domain = c.variables) :
      ∃ l ∈ C, l.polarity = bias ∧ p.fill (c.scope l.var) = bias := by
    have hc' : c ∈ I.inducedOn p.domain := by
      rw [hd]
      exact Instance.mem_inducedOn.mpr ⟨hc, Finset.Subset.rfl⟩
    have hSat := H.localSatisfaction p hp c hc'
    obtain ⟨l, hl, hle⟩ := evalClause_eq_true_iff.mp ((hdef _).mp hSat C hC)
    have hle' := (Literal.eval_eq_true_iff _ _).mp hle
    have hb : l.polarity = bias := by
      by_contra hb
      have hxb : x (c.scope l.var) = bias := by
        rw [Bool.eq_not_of_ne (hnot l hl), Bool.eq_not_of_ne hb, Bool.not_not]
      have hpv : c.scope l.var ∈ p.domain := hd.symm ▸ hscope l.var
      exact hb (hle'.symm.trans (hforced p hp hpv hxb))
    exact ⟨l, hl, hb, hle'.trans hb⟩
  obtain ⟨p, hp, hdom⟩ := H.exists_on c.variables hcard
  obtain ⟨l, hl, hlb, _⟩ := hhead p hp hdom
  let v := c.scope l.var
  have hnone : x v ≠ bias := hlb ▸ hnot l hl
  have hsingle : ∃ q ∈ H.family, q.domain = {v} ∧ q.fill v ≠ bias := by
    by_contra hh
    apply hnone
    apply (hx v).mpr
    intro q hq hqd
    by_contra hqv
    exact hh ⟨q, hq, hqd, hqv⟩
  obtain ⟨q, hq, hqd, hqv⟩ := hsingle
  have hqsub : q.domain ⊆ c.variables := by
    rw [hqd, Finset.singleton_subset_iff]
    exact hscope l.var
  obtain ⟨r, hr, hrd, hext⟩ :=
    H.extensions q hq (by simp [hqd]) c.variables hqsub hcard
  obtain ⟨m, hm, hmb, hmv⟩ := hhead r hr hrd
  have hlm : l = m := (Finset.card_le_one.mp (hF C hC)) l
    (Finset.mem_filter.mpr ⟨hl, hlb⟩) m (Finset.mem_filter.mpr ⟨hm, hmb⟩)
  obtain ⟨hsub, hrestrict⟩ := hext
  have hvq : v ∈ q.domain := by rw [hqd]; exact Finset.mem_singleton_self _
  apply hqv
  calc
    q.fill v = (r.restrict q.domain hsub).fill v := by rw [hrestrict]
    _ = r.fill v := fill_restrict r hsub hvq
    _ = bias := by simpa only [v, hlm] using hmv

/-- The Horn and dual-Horn cases of the sufficient direction of Proposition 2.9. -/
theorem Language.boundedWidth_of_hornAt {Γ : Language} {bias : Bool} (hΓ : Γ.HornAt bias) :
    Γ.BoundedWidth :=
  ⟨1, max 1 Γ.maxArity, Language.hasWidth_of_hornAt hΓ⟩

end

end Papers.arxiv_2609_32357
