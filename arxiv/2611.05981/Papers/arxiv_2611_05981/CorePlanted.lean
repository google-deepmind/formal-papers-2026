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

public import Papers.arxiv_2611_05981.CoreBridge
import Mathlib.Tactic.FieldSimp

/-!
# Conditioning on a fixed assignment in the Poisson clause model
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open PoissonSupport Augmentation Neighborhood SoftField ProbabilityTheory
open scoped NNReal

variable {n d k m : ℕ} {x : Assignment n}

/-- Mean number of clauses forcing one given variable under a single planting. -/
@[expose] def plantRate (n k m : ℕ) : ℝ≥0 :=
  ⟨(m : ℝ) * k / (n * ((2 : ℝ) ^ k - 1)),
    div_nonneg (by positivity) (mul_nonneg (by positivity)
      (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))⟩

theorem rate_value (n k m : ℕ) :
    (plantRate n k m : ℝ) = m * k / (n * ((2 : ℝ) ^ k - 1)) := rfl

/-- A uniform clause conditioned to be satisfied by x. -/
@[expose] def plantWeight (h : k ≤ n) (x : Assignment n) (c : RandomClause n k) :=
  (if (sat (drawClause c) x).Nonempty then clauseWeight h c else 0) / (1 - ((2 : ℝ) ^ k)⁻¹)

theorem accept_pos (hk : 0 < k) : 0 < 1 - ((2 : ℝ) ^ k)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hk.ne'))

theorem plantWeight_nonneg (hk : 0 < k) (h : k ≤ n) (x : Assignment n) (c : RandomClause n k) :
    0 ≤ plantWeight h x c :=
  div_nonneg (ite_nonneg (clauseWeight_pos h c).le le_rfl) (accept_pos hk).le

theorem sum_plantWeight (hk : 0 < k) (h : k ≤ n) (x : Assignment n) :
    ∑ c, plantWeight h x c = 1 := by
  unfold plantWeight
  rw [← sum_div, div_eq_iff (accept_pos hk).ne', one_mul, ← clauseMass_one h x,
    div_eq_mul_inv, sum_mul]
  simp only [LocalRepair.Row.uniform_weight, ite_mul, one_mul, zero_mul]

theorem plant_fixed (h : k ≤ n) (m : ℕ) (x : Assignment n)
    (f : Multiset (RandomClause n k) → ℝ) :
    fixedMass (plantWeight h x) f m =
      (∑ a : FormulaDraw n k m with x ∈ drawSolutions a, drawMass h a * f (bag a)) /
        (∑ a : FormulaDraw n k m with x ∈ drawSolutions a, drawMass h a) := by
  have ht := tupleMass_one (m := m) h (fun _ ↦ x)
  simp only [tupleMass, Fintype.mem_piFinset, Fin.forall_fin_one] at ht
  rw [fixedMass, ht, sum_filter, sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [plantWeight, prod_div_distrib, prod_const, card_fin]
  split
  · next hi =>
      have hh : ∀ i, (sat (drawClause (a i)) x).Nonempty := by
        simpa only [drawSolutions, mem_solutions, Satisfies, mem_univ, forall_true_left,
          drawFormula] using hi
      simp only [hh, ite_true, prod_clauseWeight, div_mul_eq_mul_div]
  · next hi =>
      have hh : ¬∀ i, (sat (drawClause (a i)) x).Nonempty := by
        simpa only [drawSolutions, mem_solutions, Satisfies, mem_univ, forall_true_left,
          drawFormula] using hi
      obtain ⟨i, hi⟩ := not_forall.mp hh
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_div, zero_mul]

theorem filtered_rate (hk : 0 < k) (h : k ≤ n) (m : ℕ) (x : Assignment n)
    (c : RandomClause n k) :
    (if (sat (drawClause c) x).Nonempty
      then (fullMean n k (plantRate n k m) : ℝ) * clauseWeight h c else 0) =
        m * plantWeight h x c := by
  have hn := hk.trans_le h
  have hp : 0 < (2 : ℝ) ^ k - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hk.ne')
  have ha := accept_pos hk
  rw [plantWeight, fullMean, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_natCast, rate_value]
  split
  · norm_num
    field_simp
  · simp

theorem poisson_planted (h : d + 1 ≤ n) (m : ℕ) (x : Assignment n) :
    poissonMass (plantWeight h x) (hit (Bad x)) m =
      (law h (plantRate n (d + 1) m)).real {ω | ¬Sound (d + 1) (profiles ω)} := by
  classical
  let p (c : RandomClause n (d + 1)) :=
    (fullMean n (d + 1) (plantRate n (d + 1) m) : ℝ) * clauseWeight h c
  let P (c : RandomClause n (d + 1)) := (sat (drawClause c) x).Nonempty
  have hp (c) : 0 ≤ p c := mul_nonneg (by positivity) (clauseWeight_pos _ _).le
  have he (c) v (hf : Forces (drawClause c) x v) : P c := by
    unfold P
    rw [hf]
    exact singleton_nonempty _
  have ht (b : Multiset (RandomClause n (d + 1))) :
      hit (Bad x) (b.filter P) = hit (Bad x) b :=
    if_congr (bad_filter b he).to_iff rfl rfl
  have ht' : (fun i ↦ if P i then p i else 0) =
      (fun c ↦ (m : ℝ) * plantWeight h x c) :=
    funext (filtered_rate (by omega) h m x)
  have hu := thin hp P (hit_probe (Bad x))
  rw [ht'] at hu
  simp only [ht] at hu
  rw [poisson_cloud (plantWeight_nonneg (by omega) h x) (sum_plantWeight (by omega) h x)
    (hit_probe _), bad_cloud h _ x]
  exact hu.symm

end

end

end Papers.arxiv_2611_05981.CoreLaw
