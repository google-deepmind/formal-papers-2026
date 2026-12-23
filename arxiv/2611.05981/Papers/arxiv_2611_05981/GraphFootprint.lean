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

public import Papers.arxiv_2611_05981.GraphReference

/-!
# A deterministic bound on sites inspected by a truncated reference calculation
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {n d k m N K t : ℕ} {F : Instance n k} {v i : Fin n}

open scoped Classical in
/-- Sites occurring with the queried variable, including the variable itself
when there is any incident clause. -/
@[expose] def neighbors (F : Instance n k) (i : Fin n) :=
  (incident F i).toFinset.biUnion fun c ↦ c.1.val

theorem mem_neighbors {j : Fin n} :
    j ∈ neighbors F i ↔ ∃ c ∈ incident F i, j ∈ c.1.val := by
  classical
  simp [neighbors]

theorem neighbors_card (F : Instance n k) (i : Fin n) :
    (neighbors F i).card ≤ (incident F i).card * k := by
  classical
  exact (card_biUnion_le_card_mul _ _ k (fun c _ ↦
    (mem_powersetCard.mp c.1.property).2.le)).trans
      (Nat.mul_le_mul_right _ (Multiset.toFinset_card_le _))

/-- Sites whose incident edges can affect a cutoff query when clauses are added. -/
@[expose] def inspected (K : ℕ) : ℕ → Instance n k → Fin n → Finset (Fin n)
  | 0, _, _ => ∅
  | t + 1, F, i =>
    if (incident F i).card < K then insert i ((neighbors F i).biUnion (inspected K t (rest F i)))
    else ∅

/-- Bound depending only on the fixed depth, arity and cutoff. -/
@[expose] def budget (k K : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => K * k * budget k K t + 1

theorem inspected_card (K t : ℕ) (F : Instance n k) (i : Fin n) :
    (inspected K t F i).card ≤ budget k K t := by
  induction t generalizing i F with
  | zero => simp [inspected, budget]
  | succ t ih =>
    rw [inspected, budget]
    split
    · next h =>
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact (card_biUnion_le_card_mul _ _ _ (fun j _ ↦ ih (rest F i) j)).trans
        (Nat.mul_le_mul_right _ ((neighbors_card F i).trans (Nat.mul_le_mul_right _ h.le)))
    exact Nat.zero_le _

theorem inspected_avoids (K t : ℕ) (hv : ∀ c ∈ F, v ∉ c.1.val) (hi : i ≠ v) :
    v ∉ inspected K t F i := by
  induction t generalizing i F with
  | zero => simp [inspected]
  | succ t ih =>
    rw [inspected]
    split
    · intro h
      obtain ⟨j, hj, h⟩ := mem_biUnion.mp ((mem_insert.mp h).resolve_left hi.symm)
      obtain ⟨c, hc, hj⟩ := mem_neighbors.mp hj
      have hn : j ≠ v := by
        rintro rfl
        exact hv c (Multiset.mem_filter.mp hc).1 hj
      exact ih (fun e he ↦ hv e (Multiset.mem_filter.mp he).1) hn h
    exact notMem_empty _

theorem likelihood_congr {H : Instance n k} {p q : Fin n → ℝ}
    (he : incident H i = incident F i) (h : ∀ j ∈ neighbors F i, p j = q j) :
    likelihood H p i = likelihood F q i := by
  funext b
  rw [likelihood, likelihood, he]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun c hc ↦ ?_)
  rw [multiplier, multiplier]
  split
  · exact congrArg (fun z : ℝ ↦ 1 - z) (prod_congr rfl fun j hj ↦ by
      rw [h j (mem_neighbors.mpr ⟨c, hc, (mem_erase.mp hj).2⟩)])
  rfl

theorem inspected_stable {H : Instance n k}
    (h : ∀ c ∈ H, ∀ j ∈ inspected K t F i, j ∉ c.1.val) :
    prior K t (F + H) i = prior K t F i := by
  induction t generalizing F H i with
  | zero => rfl
  | succ t ih =>
    rw [prior, prior]
    by_cases he : (incident F i).card < K
    · rw [inspected, ite_eq_left he] at h
      have hh : incident (F + H) i = incident F i := by
        rw [incident, Multiset.filter_add, Multiset.filter_eq_nil.mpr
          (fun c hc ↦ h c hc i (mem_insert_self _ _)), add_zero]
        rfl
      rw [hh, ite_eq_left he, ite_eq_left he]
      apply congrArg normalize
      apply likelihood_congr hh
      intro j hj
      rw [rest, Multiset.filter_add]
      exact ih (F := rest F i) (H := rest H i) fun c hc l hl ↦
        h c (Multiset.mem_filter.mp hc).1 l (mem_insert_of_mem
          (mem_biUnion.mpr ⟨j, hj, hl⟩))
    have hs : ¬ (incident (F + H) i).card < K := by
      rw [incident, Multiset.filter_add, Multiset.card_add]
      exact not_lt.mpr ((le_of_not_gt he).trans (Nat.le_add_right _ _))
    rw [ite_eq_right he, ite_eq_right hs]

end

end

end Papers.arxiv_2611_05981.GraphLaw
