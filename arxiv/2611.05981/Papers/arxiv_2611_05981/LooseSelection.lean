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

public import Papers.arxiv_2611_05981.LooseWitness
public import Papers.arxiv_2611_05981.RepairAlgorithm

/-!
# Priority for full branches in the deterministic search
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {d e f : Plan n m} {R : Index n m} {b q : ℕ}

/-- The clause variables with a false literal, visited in index order. -/
@[expose] def childrenOf (C : Clause n) (x : Assignment n) :=
  (C.vars.filter fun u ↦ x u ≠ C.sign u).sort

theorem mem_childrenOf {C : Clause n} :
    u ∈ childrenOf C x ↔ u ∈ C.vars ∧ x u ≠ C.sign u := by
  simp [childrenOf]

/-- Choose a fitting complete plan before considering any singleton fallback. -/
@[expose] def full (F : Formula n m) (x : Assignment n) (R : Index n m) (b : ℕ)
    (U : Finset (Fin n)) (c : Fin m) : Option (Plan n m) :=
  ((childrenOf (F c) x).flatMap fun u ↦ grow F x R (b - 1) (base m u)).find?
    fun e ↦ fitCheck F R U e.vars

/-- Try a single child, keeping just the disjointness and incidence conditions. -/
@[expose] def leaf (F : Formula n m) (x : Assignment n) (R : Index n m)
    (U : Finset (Fin n)) (c : Fin m) : Option (Fin n) :=
  (childrenOf (F c) x).find? fun u ↦ fitCheck F R U {u}

/-- Perform the preferred available extension. -/
@[expose] def extend (F : Formula n m) (x : Assignment n) (R : Index n m) (b : ℕ)
    (d : Plan n m) (c : Fin m) : Option (Plan n m) :=
  match full F x R b d.vars c with
  | some e => some (d.graft c e)
  | none => (leaf F x R d.vars c).map fun u ↦ d.push u c

theorem full_spec (h : full F x (build F) b U c = some e) :
    Script F x e.flips e.jobs ∧ fits F U e.vars ∧ forcing F x e.vars ⊆ e.jobs ∧
      e.vars.card ≤ max 1 b ∧ ∃ u ∈ e.flips, u ∈ (F c).vars := by
  obtain ⟨u, hu, he⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
  have hs : Script F x (base m u).flips (base m u).jobs := Script.start F x u
  obtain ⟨hs, hd, hf, hl⟩ := grow_sound hs he
  rw [vars_base] at hd hl
  rw [card_singleton] at hl
  have hh := List.find?_some h
  exact ⟨hs, fitCheck_iff.mp hh, hf, by omega,
    u, List.mem_toFinset.mp (hd (mem_singleton_self _)), (mem_childrenOf.mp hu).1⟩

theorem leaf_spec (h : leaf F x (build F) U c = some u) :
    u ∈ (F c).vars ∧ fits F U {u} :=
  let hh := List.find?_some h
  ⟨(mem_childrenOf.mp (List.mem_of_find?_eq_some h)).1, fitCheck_iff.mp hh⟩

theorem full_none (r : Room k F x U c) (h : OpenAt F x U c p)
    (he : full F x (build F) (LocalRepair.cutoff k) U c = none) :
    obstructed k F x (F c) := by
  by_contra ho
  obtain ⟨T, ht⟩ := r.full h ho
  obtain ⟨e, hm, hv⟩ := grow_complete ht.complete ((LocalRepair.cutoff_spec k _).mpr ht.size)
  refine List.find?_eq_none.mp he e (List.mem_flatMap.mpr
    ⟨T.root, mem_childrenOf.mpr ⟨ht.incident, ht.false_root⟩, hm⟩) (fitCheck_iff.mpr ?_)
  rw [hv]
  exact ht.fits

theorem leaf_exists (r : Room k F x U c) (h : OpenAt F x U c p) :
    ∃ u, leaf F x (build F) U c = some u := by
  cases he : leaf F x (build F) U c with
  | some u => exact ⟨_, rfl⟩
  | none =>
    obtain ⟨u, hi, hf, hu⟩ := r.leaf h
    exact (List.find?_eq_none.mp he u (mem_childrenOf.mpr ⟨hi, hf⟩) (fitCheck_iff.mpr hu)).elim

end

end

end Papers.arxiv_2611_05981.Looseness
