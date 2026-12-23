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

public import Papers.arxiv_2611_05981.ExcessScore

/-!
# Products with marked terms depending on the random solution
-/

namespace Papers.arxiv_2611_05981.Excess

public section

noncomputable section

open Finset Real Obstruction Augmentation

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}
  {F : Formula n m} {A B S : Finset (Fin n)} {a z : ℝ} {c : Clause n} {j : ℕ}
  {f : Assignment n → RandomClause n k → ℝ} {g : RandomClause n k → ℝ} {p q : ℝ}

/-- A multiplicative test using the solution on I and only the draw elsewhere. -/
@[expose] def mixed (I : Finset (Fin m)) (f : Assignment n → RandomClause n k → ℝ)
    (g : RandomClause n k → ℝ) (d : FormulaDraw n k m) (x : Assignment n) :=
  (∏ i ∈ I, f x (d i)) * ∏ i ∈ univ \ I, g (d i)

/-- Only the marked factor can depend on x, and only when it forces inside U. -/
structure Test (h : k ≤ n) (U : Finset (Fin n)) (f : Assignment n → RandomClause n k → ℝ)
    (g : RandomClause n k → ℝ) (p q : ℝ) : Prop where
  f_nonneg : ∀ x c, 0 ≤ f x c
  g_nonneg : ∀ c, 0 ≤ g c
  pin : ∀ x c, f x c ≠ 0 → supported U x (drawClause c)
  f_bound : ∀ x, ∑ c, clauseWeight h c * f x c ≤ p
  g_bound : ∑ c, clauseWeight h c * g c ≤ q

variable {h : k ≤ n}

theorem Test.f_sum (r : Test h U f g p q) (x : Assignment n) :
    0 ≤ ∑ c, clauseWeight h c * f x c :=
  sum_nonneg fun c _ ↦ mul_nonneg (clauseWeight_pos h c).le (r.f_nonneg x c)

theorem Test.p_nonneg (r : Test h U f g p q) : 0 ≤ p :=
  (r.f_sum (fun _ ↦ false)).trans (r.f_bound _)

theorem Test.g_sum (r : Test h U f g p q) : 0 ≤ ∑ c, clauseWeight h c * g c :=
  sum_nonneg fun c _ ↦ mul_nonneg (clauseWeight_pos h c).le (r.g_nonneg c)

theorem Test.replace_le (r : Test h U f g p q) (I : Finset (Fin m))
    (d b : FormulaDraw n k m) (x : Assignment n) :
    uniform (replace I d b) x * mixed I f g (replace I d b) x ≤
      share (pool d I) U x * ((∏ i ∈ I, f x (b i)) * ∏ i ∈ univ \ I, g (d i)) := by
  have hi : ∏ i ∈ I, f x (replace I d b i) = ∏ i ∈ I, f x (b i) :=
    prod_congr rfl fun i hi ↦ by rw [replace_in hi]
  have hj : ∏ i ∈ univ \ I, g (replace I d b i) = ∏ i ∈ univ \ I, g (d i) :=
    prod_congr rfl fun i hi ↦ by rw [replace_out (mem_sdiff.mp hi).2]
  rw [mixed, hi, hj]
  by_cases hp : ∏ i ∈ I, f x (b i) = 0
  · simp [hp]
  refine mul_le_mul_of_nonneg_right (uniform_le ?_) (mul_nonneg
    (prod_nonneg fun _ _ ↦ r.f_nonneg ..) (prod_nonneg fun _ _ ↦ r.g_nonneg ..))
  exact fun j hj ↦ r.pin x _ fun he ↦ hp (prod_eq_zero hj he)

theorem Test.f_fresh (r : Test h U f g p q) (I : Finset (Fin m)) (x : Assignment n) :
    ∑ b : FormulaDraw n k m, drawMass h b * ∏ i ∈ I, f x (b i) ≤ p ^ I.card := by
  rw [independent h I (fun _ ↦ f x), prod_const]
  exact pow_le_pow_left₀ (r.f_sum x) (r.f_bound x) _

theorem Test.g_base (r : Test h U f g p q) (I : Finset (Fin m)) :
    ∑ d : FormulaDraw n k m, drawMass h d * ∏ i ∈ univ \ I, g (d i) ≤ q ^ (m - I.card) := by
  rw [independent h _ (fun _ ↦ g), prod_const, card_sdiff_of_subset (subset_univ _), card_fin]
  exact pow_le_pow_left₀ r.g_sum r.g_bound _

end

end

end Papers.arxiv_2611_05981.Excess
