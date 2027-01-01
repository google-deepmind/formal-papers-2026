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

public import Papers.arxiv_2611_05981.NeighborhoodRate

/-!
# Peeling off the next vertex and leaving an independent remainder
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ}

/-- Enumerate precisely the surviving occurrences incident to v. -/
theorem entry_sum (μ : ℝ) (z : Assignment n) (v : Fin n) (B : Finset (Fin n))
    (g : RandomClause n k → ℝ) :
    (∑' i : Item k z v, entry μ B i * g (signed i)) =
      ∑ c, if v ∈ (drawClause c).vars then fresh μ z B c * g c else 0 := by
  let U := univ.filter fun c : RandomClause n k ↦
    Escape.active z c ∧ v ∈ (drawClause c).vars
  rw [tsum_fintype]
  calc
    _ = ∑ c ∈ U, fresh μ z B c * g c := by
      refine sum_bij (fun i _ ↦ signed i)
        (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, signed_active i, signed_parent i⟩)
        (fun _ _ _ _ h ↦ signed_inj h) ?_ ?_
      · intro c hc
        obtain ⟨i, hi⟩ := signed_surj (mem_filter.mp hc).2.1 (mem_filter.mp hc).2.2
        exact ⟨i, mem_univ _, hi⟩
      · intro i _
        simp only [entry, fresh, signed_active, true_and]
    _ = _ := by
      unfold U
      rw [sum_filter]
      exact sum_congr rfl fun c _ ↦ by
        by_cases h : Escape.active z c <;> simp [fresh, h]

theorem fresh_split (k : ℕ) (μ : ℝ) (z : Assignment n) (v : Fin n) (B : Finset (Fin n)) :
    Split (fresh (k := k) μ z B) (fun c ↦ ({c} : Multiset (RandomClause n k)))
      (entry (k := k) (z := z) (v := v) μ B) (fun i ↦ {signed i})
      (fresh μ z (insert v B)) (fun c ↦ {c}) := by
  intro g _
  rw [entry_sum μ z v B (fun c ↦ g {c}), tsum_fintype, tsum_fintype, ← sum_add_distrib]
  exact sum_congr rfl fun c _ ↦ by
    by_cases h : v ∈ (drawClause c).vars <;> simp [fresh, disjoint_insert_right, h]

/-- The multiset contributed by one ordered row. -/
@[expose] def block (x : Cloud (Item k z v)) : Multiset (RandomClause n k) :=
  bag (fun j ↦ signed (x.2 j))

theorem peel (hu : 0 ≤ μ) (z : Assignment n) (v : Fin n) (B : Finset (Fin n))
    (A : Multiset (RandomClause n k)) {f : Multiset (RandomClause n k) → ℝ} (hf : Pay f) :
    remaining μ z B A f =
      avg (weight (entry (v := v) (z := z) μ B)) fun x ↦
        remaining μ z (insert v B) (A + block x) f :=
  (fresh_split k μ z v B).cloud (fresh_nn hu z B) (hasSum_fintype _).summable
    (entry_nn hu B) (hasSum_fintype _).summable (fresh_nn hu z _) (hasSum_fintype _).summable
    hf.probe A

theorem initial_mean (hk : 2 ≤ k) (hkn : k ≤ n) (m : ℕ) (z : Assignment n)
    (v : Fin n) {f : Multiset (RandomClause n k) → ℝ} (hf : Pay f) :
    poissonMass (clauseWeight hkn) (fun A ↦ f (A.filter (Escape.active z))) m =
      remaining (forcingMean n k m) z ∅ 0 f := by
  have hw := fun c ↦ (clauseWeight_pos hkn c).le
  rw [poisson_cloud hw (sum_clauseWeight hkn) (hf.probe.comp _) m]
  rw [thin (fun c ↦ mul_nonneg (Nat.cast_nonneg _) (hw c)) (Escape.active z) hf.probe]
  have he : (fun i ↦ if Escape.active z i then m * clauseWeight hkn i else 0) =
      fresh (k := k) (forcingMean n k m) z ∅ := by
    funext i
    simp [fresh, per_forcing hk hkn m z v i]
  simp only [remaining, he, zero_add]

end

end

end Papers.arxiv_2611_05981.Neighborhood
