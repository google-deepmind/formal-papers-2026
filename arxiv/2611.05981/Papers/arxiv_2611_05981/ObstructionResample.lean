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

public import Papers.arxiv_2611_05981.ObstructionPin

/-!
# A pinning bound for a joint event under clause resampling
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

open Augmentation

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}
variable {P : FormulaDraw n k m → Assignment n → Prop} {b : ℝ}

open scoped Classical in
theorem inner_mass_le (h : k ≤ n) (K : Finset (Fin m)) (U : Finset (Fin n))
    (hf : ∀ a, P (replace K d a) x → ∀ j ∈ K, supported U x (drawClause (a j)))
    (hb : ∑ a : FormulaDraw n k m with P (replace K d a) x, drawMass h a ≤ b) :
    ∑ a, drawMass h a * term P (replace K d a) x ≤ share (pool d K) U x * b := by
  calc
    _ ≤ share (pool d K) U x * ∑ a with P (replace K d a) x, drawMass h a := by
      rw [mul_comm, sum_mul, sum_filter]
      refine sum_le_sum fun a _ ↦ ?_
      by_cases hp : P (replace K d a) x
      · rw [term, ite_eq_left hp, ite_eq_left hp]
        exact mul_le_mul_of_nonneg_left (uniform_le (hf a hp)) (drawMass_pos h a).le
      · simp [term, hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (share_nonneg ..)

open scoped Classical in
/-- Only the variables forced by marked clauses need to be pinned. The event may depend
on the entire draw, and its conditional estimate may use any fixed unmarked clauses. -/
theorem mass_bound (h : k ≤ n) (K : Finset (Fin m)) (U : Finset (Fin n))
    (hb : 0 ≤ b)
    (hf : ∀ d x, P d x → ∀ j ∈ K, supported U x (drawClause (d j)))
    (hp : ∀ d x, (∃ a, P (replace K d a) x) →
      ∑ a with P (replace K d a) x, drawMass h a ≤ b) :
    mass h P ≤ 2 ^ U.card * b := by
  rw [mass, resample_eq h K]
  have he : ∑ d : FormulaDraw n k m, drawMass h d * (2 ^ U.card * b) = 2 ^ U.card * b := by
    rw [← sum_mul, sum_drawMass, one_mul]
  refine le_trans (sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ (drawMass_pos h d).le)
    he.le
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (share_sum (pool d K) U) hb)
  rw [sum_mul]
  refine sum_le_sum fun x _ ↦ inner_mass_le h K U ?_ ?_
  · intro a ha j hj
    simpa only [replace_in hj] using hf _ _ ha j hj
  · by_cases hx : ∃ a, P (replace K d a) x
    · exact hp d x hx
    · push Not at hx
      simpa [hx] using hb

open scoped Classical in
theorem prob_le (h : k ≤ n) (K : Finset (Fin m))
    (Q : FormulaDraw n k m → Prop) (g : Fin m → RandomClause n k → Prop)
    (hg : ∀ a, Q a → ∀ i ∈ K, g i (a i)) :
    ∑ a with Q a, drawMass h a ≤ ∏ i ∈ K, ∑ c with g i c, clauseWeight h c := by
  rw [← independent_events]
  exact sum_le_sum_of_subset_of_nonneg
    (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, hg a (mem_filter.mp ha).2⟩)
    (fun _ _ _ ↦ (drawMass_pos _ _).le)

end

end

end Papers.arxiv_2611_05981.Obstruction
