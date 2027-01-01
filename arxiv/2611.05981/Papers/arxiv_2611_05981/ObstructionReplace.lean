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

public import Papers.arxiv_2611_05981.ObstructionMass
public import Papers.arxiv_2611_05981.PoissonComparison

/-!
# Resampling any fixed set of indexed clauses
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

open Augmentation

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

/-- Replace just the marked clauses with the corresponding fresh clauses. -/
@[expose] def replace (K : Finset (Fin m)) (d a : FormulaDraw n k m) : FormulaDraw n k m :=
  fun j ↦ if j ∈ K then a j else d j

theorem replace_in {a : FormulaDraw n k m} {i : Fin m} (hi : i ∈ K) :
    replace K d a i = a i := ite_eq_left hi

theorem replace_out {a : FormulaDraw n k m} {i : Fin m} (hi : i ∉ K) :
    replace K d a i = d i := ite_eq_right hi

/-- Replacement is one coordinate of a permutation of pairs of draws. -/
@[expose] def switch (K : Finset (Fin m)) :
    Equiv.Perm (FormulaDraw n k m × FormulaDraw n k m) :=
  let f := fun x : FormulaDraw n k m × FormulaDraw n k m ↦
    (replace K x.1 x.2, replace K x.2 x.1)
  have hf : Function.Involutive f := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ K <;> simp [f, replace, hi]
  ⟨f, f, hf, hf⟩

theorem resample_eq (h : k ≤ n) (K : Finset (Fin m)) (F : FormulaDraw n k m → ℝ) :
    ∑ d, drawMass h d * F d =
      ∑ d, drawMass h d * ∑ a, drawMass h a * F (replace K d a) := by
  let G (x : FormulaDraw n k m × FormulaDraw n k m) := drawMass h x.1 * (drawMass h x.2 * F x.1)
  have he := Equiv.sum_comp (switch K) G
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  change (∑ d, ∑ a, drawMass h d * (drawMass h a * F (replace K d a))) =
    ∑ d, ∑ a : FormulaDraw n k m, drawMass h d * (drawMass h a * F d) at he
  simp only [← mul_sum, ← sum_mul, sum_drawMass, one_mul] at he
  exact he.symm

/-- Product rule with unrestricted coordinates integrated out. -/
theorem independent (h : k ≤ n) (K : Finset (Fin m))
    (g : Fin m → RandomClause n k → ℝ) :
    ∑ a : FormulaDraw n k m, drawMass h a * ∏ i ∈ K, g i (a i) =
      ∏ i ∈ K, ∑ c, clauseWeight h c * g i c := by
  let f (i : Fin m) (c : RandomClause n k) :=
    clauseWeight h c * (if i ∈ K then g i c else 1)
  have hf (a : FormulaDraw n k m) :
      drawMass h a * ∏ i ∈ K, g i (a i) = ∏ i, f i (a i) := by
    simp only [f, prod_mul_distrib, prod_clauseWeight, ← prod_filter]
    simp
  rw [sum_congr rfl (fun a _ ↦ hf a), ← Fintype.prod_sum f]
  refine (prod_subset (s₁ := K) (subset_univ _) ?_).symm.trans (prod_congr rfl ?_)
  · intro i _ hi
    simp [f, hi, sum_clauseWeight]
  · intro i hi
    simp [f, hi]

open scoped Classical in
/-- The probability of simultaneous conditions at the marked occurrences. -/
theorem independent_events (h : k ≤ n) (K : Finset (Fin m))
    (P : Fin m → RandomClause n k → Prop) :
    ∑ a : FormulaDraw n k m with ∀ i ∈ K, P i (a i), drawMass h a =
      ∏ i ∈ K, ∑ c with P i c, clauseWeight h c := by
  simpa only [prod_boole, mul_ite, mul_one, mul_zero, sum_filter] using
    independent h K (fun i c ↦ if P i c then 1 else 0)

end

end

end Papers.arxiv_2611_05981.Obstruction
