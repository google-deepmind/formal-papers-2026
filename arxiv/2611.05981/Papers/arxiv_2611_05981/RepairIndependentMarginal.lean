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

public import Papers.arxiv_2611_05981.RepairIndependentData

/-!
# One-source and combined marginals for the tagged experiment
-/

namespace Papers.arxiv_2611_05981.LocalRepair.Independent

public section

noncomputable section

open Finset Filter Augmentation Connectivity ConnectEvents Spread

variable {n k m j : ℕ} {z : Assignment n} {ρ : ℝ}

open SoftField Neighborhood

theorem shift_bag {C M : Type} [AddCommMonoid M] (g : Multiset C → M) (hg : g 0 = 0)
    (ha : ∀ S T, g (S + T) = g S + g T) (x : Cloud C) :
    g (bag x.2) = shift (fun c ↦ g {c}) x := by
  let F : Multiset C →+ M := ⟨⟨g, hg⟩, ha⟩
  change F (∑ i, {x.2 i}) = ∑ i, F {x.2 i}
  rw [map_sum]

open scoped Classical in
theorem marginal (h : k ≤ n) (m l : ℕ)
    (E : Multiset (RandomClause n k) → Prop)
    (g : Multiset (Tagged n k) → Multiset (RandomClause n k))
    (hg : g 0 = 0) (ha : ∀ S T, g (S + T) = g S + g T) {b : ℝ} (hb : 0 ≤ b)
    (hs : Split (fun c ↦ ↑(m + m : ℕ) * prob h c) (fun c ↦ g {c})
      (fun _ : Unit ↦ b) (fun _ ↦ 0) (fun c ↦ l * clauseWeight h c) (fun c ↦ {c})) :
    cost h m (fun S ↦ E (g S)) = risk h l E := by
  let f := fun S ↦ if E S then (1 : ℝ) else 0
  have hf : Probe f :=
    ⟨by intro S; unfold f; split <;> simp, 1, by intro S; unfold f; split <;> simp⟩
  have hp (c) := (clauseWeight_pos h c).le
  have ht := hs.cloud (fun c ↦ mul_nonneg (Nat.cast_nonneg _) (prob_pos h c))
    (hasSum_fintype _).summable (fun _ ↦ hb) (hasSum_fintype _).summable
    (fun c ↦ mul_nonneg (Nat.cast_nonneg _) (hp c)) (hasSum_fintype _).summable hf 0
  rw [zero_shift_cloud _ hb] at ht
  change poissonMass (prob h) (fun S ↦ f (g S)) (m + m) = poissonMass (clauseWeight h) f l
  rw [poisson_cloud (prob_pos h) (prob_total h) (hf.comp g),
    poisson_cloud hp (sum_clauseWeight h) hf]
  simp only [avg, shift_bag g hg ha]
  simp only [applyShifts, zero_add] at ht
  exact ht

theorem first_cost (h : k ≤ n) (m : ℕ) (E : Multiset (RandomClause n k) → Prop) :
    cost h m (fun S ↦ E (first S)) = risk h m E := by
  refine marginal h m m E first (by simp [first]) (by intro S T; simp [first])
    (Nat.cast_nonneg m) ?_
  intro f _
  simp only [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
    first, prob, Multiset.filter_singleton, Bool.false_eq_true, ite_false, ite_true,
    Multiset.empty_eq_zero, Multiset.map_zero, Multiset.map_singleton, Nat.cast_add]
  rw [add_comm, ← one_mul ((m : ℝ) * f 0), ← sum_clauseWeight h, sum_mul]
  congr 1 <;> refine sum_congr rfl fun c _ ↦ by ring

theorem plain_cost (h : k ≤ n) (m : ℕ) (E : Multiset (RandomClause n k) → Prop) :
    cost h m (fun S ↦ E (plain S)) = risk h (m + m) E := by
  refine marginal h m (m + m) E plain (by simp [plain]) (by intro S T; simp [plain])
    (le_refl 0) ?_
  intro f _
  simp only [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
    zero_mul, zero_add, plain, prob, Multiset.map_singleton, ← sum_add_distrib]
  exact sum_congr rfl fun c _ ↦ by ring

end

end

end Papers.arxiv_2611_05981.LocalRepair.Independent
