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

public import Papers.arxiv_2611_05981.LooseIndex
public import Papers.arxiv_2611_05981.LoosePath

/-!
# Local checks on a partial flip order
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

/-- A flip order and the distinct forcing occurrences already assigned a child. -/
structure Plan (n m : ℕ) where
  /-- Children precede their parents. -/
  flips : List (Fin n)
  /-- Occurrences already resolved. -/
  jobs : Finset (Fin m)

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {d e f : Plan n m} {R : Index n m} {b q : ℕ}

/-- The variables scheduled to be flipped. -/
@[expose] def Plan.vars (d : Plan n m) := d.flips.toFinset

/-- The initial request. -/
@[expose] def base (m : ℕ) (v : Fin n) : Plan n m := ⟨[v], ∅⟩

/-- Attach one fresh child. -/
@[expose] def Plan.push (d : Plan n m) (u : Fin n) (c : Fin m) : Plan n m :=
  ⟨u :: d.flips, insert c d.jobs⟩

/-- Attach an entire complete branch. -/
@[expose] def Plan.graft (d : Plan n m) (c : Fin m) (e : Plan n m) : Plan n m :=
  ⟨e.flips ++ d.flips, insert c (e.jobs ∪ d.jobs)⟩

/-- Outstanding occurrences, found using only the rows of scheduled variables. -/
@[expose] def todo (F : Formula n m) (x : Assignment n) (R : Index n m)
    (d : Plan n m) : Finset (Fin n ×ₗ Fin m) :=
  d.vars.biUnion fun p ↦
    ((R[p.val].toFinset \ d.jobs).filter fun i ↦ Forces (F i) x p).image fun i ↦ toLex (p, i)

/-- Choose the first forced parent and occurrence in lexicographic order. -/
@[expose] def pending (F : Formula n m) (x : Assignment n) (R : Index n m)
    (d : Plan n m) : Option (Fin n × Fin m) :=
  if h : (todo F x R d).Nonempty then some (ofLex ((todo F x R d).min' h)) else none

/-- Incidence sum over the rows meeting the proposed union. -/
@[expose] def localTotal (F : Formula n m) (R : Index n m) (U : Finset (Fin n)) :=
  tally F (U.biUnion fun p ↦ R[p.val].toFinset) U

/-- Test whether the new branch is disjoint and creates no extra incidence. -/
@[expose] def fitCheck (F : Formula n m) (R : Index n m) (U W : Finset (Fin n)) : Bool :=
  decide (Disjoint W U ∧ localTotal F R (U ∪ W) < (U ∪ W).card)

theorem localTotal_eq (F : Formula n m) (U : Finset (Fin n)) :
    localTotal F (build F) U = total F U := by
  refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
  have hn : (F i).vars ∩ U = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨h, h'⟩ := mem_inter.mp hp
    exact hi (mem_biUnion.mpr ⟨p, h', List.mem_toFinset.mpr (row_mem.mpr h)⟩)
  simp [surplus, hn]

theorem fitCheck_iff : fitCheck F (build F) U W = true ↔ fits F U W := by
  simp [fitCheck, localTotal_eq, fits]

theorem mem_todo {z : Fin n ×ₗ Fin m} :
    z ∈ todo F x (build F) d ↔ (ofLex z).1 ∈ d.vars ∧ (ofLex z).2 ∉ d.jobs ∧
      Forces (F (ofLex z).2) x (ofLex z).1 := by
  constructor
  · intro hz
    obtain ⟨p, hp, he⟩ := mem_biUnion.mp hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    obtain ⟨hi, hf⟩ := mem_filter.mp hi
    exact ⟨hp, (mem_sdiff.mp hi).2, hf⟩
  · rintro ⟨hp, hn, hf⟩
    have h : (ofLex z).1 ∈ sat (F (ofLex z).2) x := hf.symm ▸ mem_singleton_self _
    exact mem_biUnion.mpr ⟨_, hp, mem_image.mpr ⟨_, mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨List.mem_toFinset.mpr (row_mem.mpr (mem_sat.mp h).1), hn⟩, hf⟩, rfl⟩⟩

theorem pending_some (h : pending F x (build F) d = some (p, c)) :
    p ∈ d.vars ∧ c ∉ d.jobs ∧ Forces (F c) x p := by
  unfold pending at h
  split at h
  next he =>
    have hz := mem_todo.mp (min'_mem _ he)
    rw [Option.some.inj h] at hz
    exact hz
  contradiction

theorem pending_none (h : pending F x (build F) d = none) :
    forcing F x d.vars ⊆ d.jobs := by
  intro i hi
  obtain ⟨p, hp, hf⟩ := mem_forcing.mp hi
  by_contra hn
  have he : (todo F x (build F) d).Nonempty := ⟨toLex (p, i), mem_todo.mpr ⟨hp, hn, hf⟩⟩
  simp [pending, he] at h

end

end

end Papers.arxiv_2611_05981.Looseness
