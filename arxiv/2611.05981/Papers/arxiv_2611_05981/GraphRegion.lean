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

public import Papers.arxiv_2611_05981.GraphDistance

/-!
# The exterior observation for several simultaneous balls
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n d k m N r s l : ℕ} {v : Fin (n + 1)} {y : FormulaDraw n (d + 1) m}
  {x : Fin N → Ordered n d} {i j : Fin n}

theorem hidden_root :
    skip v j ∈ hidden (rebuild v y x) (r + 1) v ↔
      ∃ l, j ∈ hidden (bag y) r (partners x l) := by
  rw [hidden_succ]
  cases r with
  | zero => simp [reach_zero, skip_ne, hidden]
  | succ r => simp only [reach_root, hidden_succ]

theorem hidden_old (h : j ∈ hidden (bag y) r i) (v : Fin (n + 1)) (x : Fin N → Ordered n d) :
    skip v j ∈ hidden (rebuild v y x) r (skip v i) := by
  cases r with
  | zero => exact (notMem_empty _ h).elim
  | succ r => exact hidden_succ.mpr ((hidden_succ.mp h).old _ _)

theorem hidden_split (h : skip v j ∈ hidden (rebuild v y x) s (skip v i)) (hs : s ≤ r + 1) :
    j ∈ hidden (bag y) s i ∨ ∃ l, j ∈ hidden (bag y) r (partners x l) := by
  cases s with
  | zero => exact (notMem_empty _ h).elim
  | succ s =>
    rcases (hidden_succ.mp h).split with ⟨l, hl, he⟩ | ⟨l, hl⟩
    · rw [← (skip v).injective hl] at he
      exact .inl (hidden_succ.mpr he)
    exact .inr ⟨l, hidden_mono hl (by omega)⟩

/-- All sites hidden by at least one of the indicated balls. -/
@[expose] def region (F : Instance n k) (I : Fin l → Fin n) (R : Fin l → ℕ) :=
  univ.biUnion fun j ↦ hidden F (R j) (I j)

theorem mem_region {F : Instance n k} {I : Fin l → Fin n} {R : Fin l → ℕ} :
    j ∈ region F I R ↔ ∃ a, j ∈ hidden F (R a) (I a) := by simp [region]

/-- The cavity replaces one root of maximal radius by all its children, shrinking the
radius by one. All exterior coordinates correspond under the order-preserving embedding. -/
theorem region_restore (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Ordered n d) (I : Fin l → Fin n) (R : Fin l → ℕ) (hR : ∀ a, R a ≤ r + 1) :
    hidden (rebuild v y x) (r + 1) v ∪ region (rebuild v y x) (skip v ∘ I) R =
      insert v ((region (bag y) (partners x) (fun _ ↦ r) ∪ region (bag y) I R).map (skip v)) := by
  ext a
  by_cases ha : a = v
  · subst a
    exact iff_of_true (mem_union_left _ (hidden_succ.mpr (.refl _ _ _))) (mem_insert_self _ _)
  obtain ⟨j, rfl⟩ := (show ∃ j, skip v j = a from Fin.exists_succAbove_eq ha)
  rw [mem_insert, or_iff_right (skip_ne _ _), skip_mem, mem_union, mem_union,
    hidden_root, mem_region, mem_region, mem_region]
  constructor
  · rintro (h | ⟨a, h⟩)
    · exact .inl h
    rcases hidden_split h (hR a) with hl | hr
    · exact .inr ⟨a, hl⟩
    exact .inl hr
  rintro (h | ⟨a, h⟩)
  · exact .inl h
  exact .inr ⟨a, hidden_old h v x⟩

theorem ball_restore (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Ordered n d) (r : ℕ) :
    variableBall (neighbors (rebuild v y x)) (r + 1) v =
      insert v ((univ.biUnion fun a ↦ variableBall (neighbors (bag y)) r
        (partners x a)).map (skip v)) := by
  ext a
  by_cases ha : a = v
  · subst a
    exact iff_of_true (root_mem_ball _ _ _) (mem_insert_self _ _)
  obtain ⟨j, rfl⟩ := (show ∃ j, skip v j = a from Fin.exists_succAbove_eq ha)
  rw [mem_insert, or_iff_right (skip_ne _ _), skip_mem]
  simpa only [mem_biUnion, mem_univ, true_and, Reach] using
    (reach_root (v := v) (y := y) (x := x) (r := r) (j := j))

end

end

end Papers.arxiv_2611_05981.GraphLaw
