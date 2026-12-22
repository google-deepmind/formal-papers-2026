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


public import Papers.arxiv_2611_05981.TreeGibbsSum
public import Papers.arxiv_2611_05981.WeakUpdate

/-!
# Gluing the subtrees at the root

An assignment of the tree of depth `r + 1` consists of the root value and assignments of the
depth-`r` trees below the children. Its weight is the acceptance indicator of the root clauses
times the product of the weights of these trees.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Finset PoissonTree TreeUpdate Weak LocalLaw Ordinary GraphLaw Pinning

variable {d N : ℕ}

/-- Falsifying values of the literals in the first `N` clauses at a vertex. The mark records the
satisfying value of each literal. -/
@[expose] def rootSigns (N : ℕ) (m : ℕ → Fin (d + 1) → Bool) : Fin N → Signs d :=
  fun j ↦ (!m j 0, fun i ↦ !m j i.succ)

/-- Assemble a root value and one assignment per child. -/
@[expose] def glue (b : Bool) (T : Fin (N * d) → Finset (Node d)) : Finset (Node d) :=
  (if b then {[]} else ∅) ∪ univ.biUnion fun i ↦ (T i).image (· ++ [slot i])

theorem glue_nil (b : Bool) (T : Fin (N * d) → Finset (Node d)) :
    [] ∈ glue b T ↔ b = true := by
  cases b <;> simp [glue]

theorem glue_slot (b : Bool) (T : Fin (N * d) → Finset (Node d)) (i : Fin (N * d))
    (a : Node d) : a ++ [slot i] ∈ glue b T ↔ a ∈ T i := by
  have h0 : a ++ [slot i] ∉ (if b then {[]} else ∅ : Finset (Node d)) := by
    cases b <;> simp
  rw [glue, mem_union, or_iff_right h0]
  simp only [mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨i', a', ha, he⟩
    obtain ⟨rfl, hs⟩ := List.append_inj' he rfl
    rwa [← slot_injective (List.singleton_injective hs)]
  · exact fun h ↦ ⟨i, a, h, rfl⟩

theorem glue_child (b : Bool) (T : Fin (N * d) → Finset (Node d)) (j : Fin N) (i : Fin d) :
    [(j.val, i)] ∈ glue b T ↔ [] ∈ T (finProdFinEquiv (j, i)) := by
  rw [← glue_slot b T, slot_pair, List.nil_append]

section Tree

variable (ω : Marked d) (p : Node d → BitProb) (r : ℕ)

/-- The tree below the child with index `i`. -/
abbrev below {X : Type} (t : Node d → X) (i : Fin (N * d)) : Node d → X := shift (slot i) t

/-- Restrict a set of vertices to the subtrees of the children. -/
@[expose] def cut (N : ℕ) (U : Finset (Node d)) (i : Fin (N * d)) : Finset (Node d) :=
  (ball (below ω i) r).filter fun a ↦ a ++ [slot i] ∈ U

variable {ω p r}

theorem glue_cut {U : Finset (Node d)} (hU : U ∈ whole ω (r + 1)) :
    glue (decide ([] ∈ U)) (cut ω r (ω []).1 U) = U := by
  ext v
  rcases List.eq_nil_or_concat v with rfl | ⟨a, c, rfl⟩
  · rw [glue_nil, decide_eq_true_iff]
  · rw [List.concat_eq_append]
    constructor
    · intro h
      rw [glue, mem_union] at h
      rcases h with h | h
      · revert h
        cases decide ([] ∈ U) <;> simp
      · simp only [mem_biUnion, mem_univ, true_and, mem_image] at h
        obtain ⟨i, a', ha, he⟩ := h
        exact he ▸ (mem_filter.mp ha).2
    · intro h
      obtain ⟨hc, hb⟩ := (ball_shift ω c r a).mp (mem_powerset.mp hU h)
      obtain ⟨i, rfl⟩ := slot_surjective hc
      exact (glue_slot _ _ i a).mpr (mem_filter.mpr ⟨hb, h⟩)

theorem cut_glue (b : Bool) {T : Fin ((ω []).1 * d) → Finset (Node d)}
    (hT : ∀ i, T i ∈ whole (below ω i) r) : cut ω r (ω []).1 (glue b T) = T := by
  funext i
  ext a
  rw [cut, mem_filter, glue_slot]
  exact and_iff_right_of_imp fun h ↦ mem_powerset.mp (hT i) h

theorem glue_mem (b : Bool) {T : Fin ((ω []).1 * d) → Finset (Node d)}
    (hT : ∀ i, T i ∈ whole (below ω i) r) : glue b T ∈ whole ω (r + 1) := by
  refine mem_powerset.mpr fun v hv ↦ ?_
  rcases List.eq_nil_or_concat v with rfl | ⟨a, c, rfl⟩
  · exact root_mem ω _
  · rw [List.concat_eq_append] at hv ⊢
    rw [glue, mem_union] at hv
    rcases hv with h | h
    · revert h
      cases b <;> simp
    · simp only [mem_biUnion, mem_univ, true_and, mem_image] at h
      obtain ⟨i, a', ha, he⟩ := h
      exact he ▸ (ball_shift ω _ r a').mpr ⟨slot_lt i, mem_powerset.mp (hT i) ha⟩

theorem cut_mem (N : ℕ) (U : Finset (Node d)) (i : Fin (N * d)) :
    cut ω r N U i ∈ whole (below ω i) r := mem_powerset.mpr (filter_subset _ _)

/-- A set of assignments of the deeper tree is a product over the children. -/
structure Factors (ω : Marked d) (r : ℕ) (C : Finset (Finset (Node d)))
    (B : Fin ((ω []).1 * d) → Finset (Finset (Node d))) : Prop where
  outer : C ⊆ whole ω (r + 1)
  inner : ∀ i, B i ⊆ whole (below ω i) r
  iff : ∀ b T, (∀ i, T i ∈ whole (below ω i) r) → (glue b T ∈ C ↔ ∀ i, T i ∈ B i)

variable {C : Finset (Finset (Node d))} {B : Fin ((ω []).1 * d) → Finset (Finset (Node d))}

theorem Factors.sum {A : Type} [AddCommMonoid A] (h : Factors ω r C B)
    (F : Finset (Node d) → A) :
    ∑ U ∈ C, F U = ∑ b, ∑ T ∈ Fintype.piFinset B, F (glue b T) := by
  rw [← sum_product']
  symm
  have hi {T : Fin ((ω []).1 * d) → Finset (Node d)} (hT : T ∈ Fintype.piFinset B) (i) :
      T i ∈ whole (below ω i) r := h.inner i (Fintype.mem_piFinset.mp hT i)
  refine sum_nbij' (fun x ↦ glue x.1 x.2)
    (fun U ↦ (decide ([] ∈ U), cut ω r (ω []).1 U)) (fun x hx ↦ ?_) (fun U hU ↦ ?_)
    (fun x hx ↦ ?_) (fun U hU ↦ glue_cut (h.outer hU)) (fun _ _ ↦ rfl)
  · have hT := (mem_product.mp hx).2
    exact (h.iff _ _ (hi hT)).mpr (Fintype.mem_piFinset.mp hT)
  · refine mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    refine (h.iff (decide ([] ∈ U)) _ (cut_mem _ U)).mp ?_
    rwa [glue_cut (h.outer hU)]
  · refine Prod.ext ?_ (cut_glue _ (hi (mem_product.mp hx).2))
    simp [glue_nil]

theorem factors_whole : Factors ω r (whole ω (r + 1)) fun i ↦ whole (below ω i) r :=
  ⟨Subset.rfl, fun _ ↦ Subset.rfl, fun b _ hT ↦ iff_of_true (glue_mem b hT) hT⟩

theorem edge_glue (b b' : Bool) (T U : Fin ((ω []).1 * d) → Finset (Node d)) :
    edge ω (r + 1) (glue b T) = edge ω (r + 1) (glue b' U) ↔
      ∀ i, edge (below ω i) r (T i) = edge (below ω i) r (U i) := by
  simp only [edge_eq]
  constructor
  · intro h i a ha
    have := h (a ++ [slot i]) ((generation_shift ω _ r a).mpr ⟨slot_lt i, ha⟩)
    rwa [glue_slot, glue_slot] at this
  · intro h v hv
    rcases List.eq_nil_or_concat v with rfl | ⟨a, c, rfl⟩
    · exact absurd hv (generation_nil ω r)
    · rw [List.concat_eq_append] at hv ⊢
      obtain ⟨hc, ha⟩ := (generation_shift ω c r a).mp hv
      obtain ⟨i, rfl⟩ := slot_surjective hc
      rw [glue_slot, glue_slot]
      exact h i a ha

theorem factors_fiber (b : Bool) {T : Fin ((ω []).1 * d) → Finset (Node d)} :
    Factors ω r (fiber ω (r + 1) (edge ω (r + 1) (glue b T)))
      fun i ↦ fiber (below ω i) r (edge (below ω i) r (T i)) := by
  refine ⟨filter_subset _ _, fun _ ↦ filter_subset _ _, fun b' U hU ↦ ?_⟩
  simp only [fiber, mem_filter, glue_mem b' hU, true_and, edge_glue, hU]

theorem good_glue (b : Bool) (T : Fin ((ω []).1 * d) → Finset (Node d)) :
    Good ω (r + 1) (glue b T) ↔
      accepts (rootSigns (ω []).1 (ω []).2) b (fun i ↦ decide ([] ∈ T i)) ∧
        ∀ i, Good (below ω i) r (T i) := by
  have hroot : accepts (rootSigns (ω []).1 (ω []).2) b (fun i ↦ decide ([] ∈ T i)) ↔
      ∀ j, ([], j) ∈ clauses ω (r + 1) →
        ∃ i, decide (scope [] j i ∈ glue b T) = (ω []).2 j i := by
    simp only [clauses_nil]
    refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
    · have hs := h ⟨j, hj⟩
      by_contra hn
      push Not at hn
      refine hs ?_ (funext fun i ↦ ?_)
      · have h0 := hn 0
        simp only [scope, Fin.cons_zero, glue_nil, Bool.decide_eq_true] at h0
        exact (Bool.eq_not_iff.mpr h0).symm
      · have h1 := hn i.succ
        simp only [scope, Fin.cons_succ] at h1
        have he := glue_child b T ⟨j, hj⟩ i
        simp only [he] at h1
        exact Bool.eq_not_iff.mpr h1
    · intro hb hx
      obtain ⟨i, hi⟩ := h j j.isLt
      cases i using Fin.cases with
      | zero =>
        simp only [scope, Fin.cons_zero, glue_nil, Bool.decide_eq_true] at hi
        exact Bool.not_ne_self _ (hb.trans hi)
      | succ i =>
        simp only [scope, Fin.cons_succ, glue_child b T j i] at hi
        exact Bool.not_ne_self _ ((congrFun hx i).symm.trans hi)
  rw [hroot]
  constructor
  · refine fun h ↦ ⟨fun j hj ↦ h [] j hj, fun i a j hj ↦ ?_⟩
    obtain ⟨l, hl⟩ := h _ j ((clauses_shift ω (slot i) r a j).mpr ⟨slot_lt i, hj⟩)
    refine ⟨l, ?_⟩
    simp only [scope_shift, glue_slot] at hl
    exact hl
  · rintro ⟨h0, h⟩ v j hv
    rcases List.eq_nil_or_concat v with rfl | ⟨a, c, rfl⟩
    · exact h0 j hv
    · rw [List.concat_eq_append] at hv ⊢
      obtain ⟨hc, ha⟩ := (clauses_shift ω c r a j).mp hv
      obtain ⟨i, rfl⟩ := slot_surjective hc
      obtain ⟨l, hl⟩ := h i a j ha
      refine ⟨l, ?_⟩
      simp only [scope_shift, glue_slot]
      exact hl

theorem prod_generation (f : Node d → ℝ) :
    ∏ u ∈ generation ω (r + 1), f u =
      ∏ i : Fin ((ω []).1 * d), ∏ a ∈ generation (below ω i) r, f (a ++ [slot i]) := by
  rw [prod_sigma']
  symm
  refine prod_bij (fun x _ ↦ x.2 ++ [slot x.1]) (fun x hx ↦ ?_) (fun x _ y _ h ↦ ?_)
    (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  · exact (generation_shift ω _ r _).mpr ⟨slot_lt _, (mem_sigma.mp hx).2⟩
  · obtain ⟨h2, h1⟩ := List.append_inj' h rfl
    exact Sigma.ext (slot_injective (List.singleton_injective h1)) (heq_of_eq h2)
  · rcases List.eq_nil_or_concat v with rfl | ⟨a, c, rfl⟩
    · exact absurd hv (generation_nil ω r)
    · rw [List.concat_eq_append] at hv ⊢
      obtain ⟨hc, ha⟩ := (generation_shift ω c r a).mp hv
      obtain ⟨i, rfl⟩ := slot_surjective hc
      exact ⟨⟨i, a⟩, mem_sigma.mpr ⟨mem_univ _, ha⟩, rfl⟩

open scoped Classical in
theorem dens_glue (b : Bool) (T : Fin ((ω []).1 * d) → Finset (Node d)) :
    dens ω p (r + 1) (glue b T) =
      (if accepts (rootSigns (ω []).1 (ω []).2) b (fun i ↦ decide ([] ∈ T i)) then 1 else 0) *
        ∏ i, dens (below ω i) (below p i) r (T i) := by
  simp only [dens, prod_generation, glue_slot, good_glue, prod_mul_distrib]
  rw [← mul_assoc]
  congr 1
  by_cases h : ∀ i, Good (below ω i) r (T i)
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right (fun hh ↦ h hh.2), prod_eq_zero (mem_univ i) (ite_eq_right hi), mul_zero]

end Tree

end

end

end Papers.arxiv_2611_05981.TreeGibbs
