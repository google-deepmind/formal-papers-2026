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

public import Papers.arxiv_2611_05981.RandomFormula
import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.Linarith

/-!
# Concentration under independent formula draws

We specialize the lower McDiarmid bound to the explicit finite sums for a random
formula. The coordinate cost is the cost of replacing one indexed clause.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset MeasureTheory ProbabilityTheory

variable {n k m : ℕ}

private theorem uniform_product_singleton {C : Type*} [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C] (d : Fin m → C) :
    (Measure.pi fun _ : Fin m => uniformOn (Set.univ : Set C)).real {d} =
      (Fintype.card (Fin m → C) : ℝ)⁻¹ := by
  simp only [measureReal_def, Measure.pi_singleton,
    uniformOn_univ, Measure.count_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, prod_const, card_fin, one_div, inv_pow, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]

/-- The fixed-count concentration estimate of Lemma 2.6 for formula draws with a
direct replacement cost `L`. In particular, changing one coordinate may insert a
clause already present at some other index. -/
theorem draw_lower_tail {L u : ℝ} (hkn : k ≤ n) (_hm : 1 ≤ m) (_hL : 0 < L)
    (hu : 0 < u) (f : FormulaDraw n k m → ℝ)
    (h : ∀ (i : Fin m) (d e : FormulaDraw n k m),
      (∀ j, j ≠ i → d j = e j) → |f d - f e| ≤ L) :
    (∑ d : FormulaDraw n k m with f d ≤ (∑ a, drawMass hkn a * f a) - u,
      drawMass hkn d) ≤ Real.exp (-2 * u ^ 2 / (m * L ^ 2)) := by
  let : MeasurableSpace (RandomClause n k) := ⊤
  let : Nonempty (RandomClause n k) := Fintype.card_pos_iff.mp (by
    rw [card_randomClause]
    exact Nat.mul_pos (Nat.choose_pos hkn) (by positivity))
  let μ := fun _ : Fin m => uniformOn (Set.univ : Set (RandomClause n k))
  have hs (d : FormulaDraw n k m) : (Measure.pi μ).real {d} = drawMass hkn d :=
    uniform_product_singleton d
  have hmean : (∫ d, f d ∂Measure.pi μ) = ∑ a, drawMass hkn a * f a := by
    rw [integral_fintype Integrable.of_finite]
    simp only [hs, smul_eq_mul]
  have hbd : HasBoundedDifferences f (fun _ => L) := hasBoundedDifferences_iff.mpr h
  have htail := HasBoundedDifferences.measureReal_sub_integral_le_neg_le
    μ (measurable_of_countable _) hbd hu.le
  rw [hmean, sum_const, card_fin, nsmul_eq_mul] at htail
  have hset : (↑(univ.filter fun d => f d ≤ (∑ a, drawMass hkn a * f a) - u) :
      Set (FormulaDraw n k m)) = {d | f d - (∑ a, drawMass hkn a * f a) ≤ -u} := by
    ext d
    simp only [mem_coe, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    constructor <;> intro <;> linarith
  rw [← hset, ← sum_measureReal_singleton] at htail
  simpa only [hs] using htail

end

end Papers.arxiv_2611_05981
