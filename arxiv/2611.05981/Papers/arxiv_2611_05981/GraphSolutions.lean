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

public import Papers.arxiv_2611_05981.GraphRows

/-!
# Identifying the restored solution space with the cavity extension
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n k d m N : ℕ}

/-- A formula as a multiset of simple signed clauses. -/
abbrev Instance (n k : ℕ) := Multiset (RandomClause n k)

/-- At least one bit avoids the forbidden pattern of the clause. -/
@[expose] def allows (c : RandomClause n k) (x : Assignment n) :=
  ∃ i ∈ c.1.val, x i ≠ wrong c i

open scoped Classical in
/-- The solution space is invariant under permutations of the occurrences. -/
@[expose] def models (F : Instance n k) := univ.filter fun x ↦ ∀ c ∈ F, allows c x

theorem mem_models (F : Instance n k) (x : Assignment n) :
    x ∈ models F ↔ ∀ c ∈ F, allows c x := by simp [models]

theorem allows_iff (c : RandomClause n k) (x : Assignment n) :
    allows c x ↔ (sat (drawClause c) x).Nonempty := by
  simp only [allows, wrong, Finset.Nonempty, mem_sat]
  exact exists_congr fun i ↦ by
    change (i ∈ c.1.val ∧ _) ↔ i ∈ c.1.val ∧ _
    cases x i <;> cases (drawClause c).sign i <;> simp

theorem bag_forall {A : Type} (f : Fin m → A) (P : A → Prop) :
    (∀ a ∈ bag f, P a) ↔ ∀ j, P (f j) := by simp [bag, Multiset.mem_sum]

theorem models_bag (y : FormulaDraw n k m) : models (bag y) = drawSolutions y := by
  ext x
  rw [mem_models, bag_forall, drawSolutions, mem_solutions]
  simp only [allows_iff, Satisfies, drawFormula, mem_univ, forall_true_left]

theorem bit_skip (v : Fin (n + 1)) (b : Bool) (x : Assignment n) (i : Fin n) :
    insertBit v b x (skip v i) = x i :=
  congrFun (drop_insert v b x) i

theorem allows_lift (v : Fin (n + 1)) (b : Bool) (c : RandomClause n k) (x : Assignment n) :
    allows (lift v c) (insertBit v b x) ↔ allows c x := by
  constructor
  · rintro ⟨j, hj, ht⟩
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    exact ⟨i, hi, by rwa [bit_skip, lift_wrong v c i hi] at ht⟩
  rintro ⟨i, hi, ht⟩
  exact ⟨skip v i, (lift_mem v c i).mpr hi, by rwa [bit_skip, lift_wrong v c i hi]⟩

theorem allows_join (v : Fin (n + 1)) (b : Bool) (u : Ordered n d) (x : Assignment n) :
    allows (join v u.2.1 u.2.2) (insertBit v b x) ↔ saves (pattern u) b (x ∘ order u) := by
  constructor
  · rintro ⟨j, hj, ht⟩ hb he
    rcases mem_insert.mp hj with rfl|hm
    · rw [insert_root, root_wrong] at ht
      exact ht hb.symm
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hm
    rw [bit_skip, join_wrong _ _ _ i hi] at ht
    obtain ⟨l, rfl⟩ := (order_range u i).mp hi
    exact ht (congrFun he l)
  intro h
  by_cases hb : u.2.1 = b
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (h hb)
    refine ⟨skip v (order u i), (join_mem _ _ _ _).mpr (order_mem u i), ?_⟩
    rw [bit_skip, join_wrong _ _ _ _ (order_mem u i)]
    exact hi
  exact ⟨v, join_root _ _ _, by rw [insert_root, root_wrong]; exact Ne.symm hb⟩

theorem all_add {A : Type} (S T : Multiset A) (P : A → Prop) :
    (∀ c ∈ S + T, P c) ↔ (∀ c ∈ S, P c) ∧ (∀ c ∈ T, P c) := by
  simp only [Multiset.mem_add, or_imp, forall_and]

theorem extension (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m) (z : Fin N → Ordered n d) :
    Extension (models (restore v y (Prod.snd ∘ z))) (models (bag y)) v (partners z)
      (pattern ∘ z) := by
  intro b x
  rw [mem_models, mem_models, restore, all_add, bag_forall, bag_forall,
    bag_forall]
  simp only [Function.comp_apply, allows_lift, allows_join, accepts]
  have he (j : Fin N) : rows N d Bool (project (partners z) x) j = x ∘ order (z j) := by
    funext i
    rw [rows_apply, project, partners_at]
    rfl
  simp only [he]

end

end

end Papers.arxiv_2611_05981.GraphLaw
