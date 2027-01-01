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

public import Papers.arxiv_2611_05981.SupportLabel
public import Papers.arxiv_2611_05981.NeighborhoodPoisson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Poisson intensities of uniquely satisfied signed clauses
-/

namespace Papers.arxiv_2611_05981.PoissonSupport

public section

noncomputable section

open Real Finset MeasureTheory ProbabilityTheory SoftField
open scoped NNReal ENNReal

open LocalRepair Augmentation Neighborhood

variable {n d : ℕ} {v : Fin n} {a : ℝ≥0} {h : d + 1 ≤ n}

/-- Expected total size of an unfiltered uniform signed draw that yields
one-true clauses of mean a per variable. -/
@[expose] def fullMean (n k : ℕ) (a : ℝ≥0) : ℝ≥0 := n * (2 ^ k / (k : ℝ≥0)) * a

theorem intensity_value (h : d + 1 ≤ n) (a : ℝ≥0) (z : Assignment n) (i : Label n d) :
    intensity a univ i = (fullMean n (d + 1) a : ℝ) * clauseWeight h (signed z i) := by
  have he : (n.choose (d + 1) : ℝ) * ((d : ℝ) + 1) = n * ((n - 1).choose d : ℝ) := by
    have hc : n.choose (d + 1) * (d + 1) = n * (n - 1).choose d := by
      simpa using Nat.choose_mul (n := n) (show 1 ≤ d + 1 by omega)
    exact_mod_cast hc
  have hp := Nat.choose_pos h
  have hq : 0 < (n - 1).choose d := Nat.choose_pos (by omega)
  rw [intensity, ite_eq_left (mem_univ _), rate, card_partners, Row.uniform_weight,
    card_randomClause, fullMean]
  push_cast
  field_simp
  nlinarith only [congrArg (fun t : ℝ ↦ t * a) he]

/-- The cardinality-one test on the set of true literals. -/
@[expose] def one (z : Assignment n) (c : RandomClause n (d + 1)) : Prop :=
  (sat (drawClause c) z).card = 1

instance (z : Assignment n) (c : RandomClause n (d + 1)) : Decidable (one z c) :=
  inferInstanceAs (Decidable ((sat (drawClause c) z).card = 1))

/-- One occurrence in the bag of observed support clauses. -/
@[expose] def mark (z : Assignment n) (i : Label n d) : Multiset (RandomClause n (d + 1)) :=
  {signed z i}

theorem intensity_split (h : d + 1 ≤ n) (a : ℝ≥0) (z : Assignment n) :
    Split (intensity a univ) (mark (d := d) z) (fun _ : Unit ↦ 0) (fun _ ↦ 0)
      (fun c ↦ if one z c then (fullMean n (d + 1) a : ℝ) * clauseWeight h c else 0)
      (fun c ↦ {c}) := by
  intro f _
  simp only [tsum_fintype, Fintype.sum_unique, zero_mul, zero_add, ite_mul, ← sum_filter]
  exact (sum_congr rfl (fun i _ ↦ congrArg (· * f (mark z i))
    (intensity_value h a z i))).trans
    (signed_sum z fun c ↦ (fullMean n (d + 1) a : ℝ) * clauseWeight h c * f {c})

theorem law_thin (h : d + 1 ≤ n) (a : ℝ≥0) (z : Assignment n)
    (P : Multiset (RandomClause n (d + 1)) → Prop) :
    (law h a).real {ω | P (collect (mark z) univ (rows ω))} =
      avg (weight (fun c ↦ (fullMean n (d + 1) a : ℝ) * clauseWeight h c))
        (fun x ↦ hit P ((bag x.2).filter (one z))) := by
  have hp (c) : 0 ≤ (fullMean n (d + 1) a : ℝ) * clauseWeight h c :=
    mul_nonneg (by positivity) (clauseWeight_pos h c).le
  rw [law_collect, average, (intensity_split h a z).cloud (intensity_nonneg _ _)
    (hasSum_fintype _).summable (fun _ ↦ le_rfl) (hasSum_fintype _).summable
    (fun i ↦ ite_nonneg (hp i) le_rfl) (hasSum_fintype _).summable (hit_probe P),
    zero_shift_cloud _ le_rfl, thin hp (one z) (hit_probe P)]
  simp only [applyShifts, zero_add]
  rfl

end

end

end Papers.arxiv_2611_05981.PoissonSupport
