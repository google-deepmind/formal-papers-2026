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

public import Papers.arxiv_2611_05981.SupportIndexed

/-!
# Small complete forcing trees in the original Poisson support model
-/

namespace Papers.arxiv_2611_05981.PoissonSupport

public section

noncomputable section

open Real Finset MeasureTheory ProbabilityTheory SoftField
open scoped NNReal ENNReal

open LocalRepair Augmentation Neighborhood Filter

variable {n d : ℕ} {v : Fin n} {a : ℝ≥0} {h : d + 1 ≤ n}

theorem bad_filter {k : ℕ} (z : Assignment n) (S : Multiset (RandomClause n k))
    (P : RandomClause n k → Prop) [DecidablePred P] : bad k z (S.filter P) ≤ bad k z S := by
  by_cases ht : TreePacking z S
  · simp [bad, hit, ht, ht.mono (Multiset.filter_le P S)]
  · exact ((bad_pay k z) _).2.trans_eq (by simp [bad, hit, ht])

theorem compare_filter {k : ℕ} (z : Assignment n) (P : RandomClause n k → Prop)
    [DecidablePred P] {p : Cloud (RandomClause n k) → ℝ} (hp : Prob p) :
    avg p (fun x ↦ bad k z ((bag x.2).filter P)) ≤ avg p (fun x ↦ bad k z (bag x.2)) := by
  have hf : Pay (fun x : Cloud (RandomClause n k) ↦ bad k z ((bag x.2).filter P)) :=
    fun x ↦ bad_pay k z _
  have hg : Pay (fun x : Cloud (RandomClause n k) ↦ bad k z (bag x.2)) := fun x ↦ bad_pay k z _
  exact (hp.summable hf).tsum_le_tsum
    (fun x ↦ mul_le_mul_of_nonneg_left (bad_filter z _ P) (hp.pos x)) (hp.summable hg)

theorem support_failure (h : d + 1 ≤ n) (a : ℝ≥0) (z : Assignment n) :
    (law h a).real {ω | ¬TreePacking z (collect (mark z) univ (rows ω))} ≤
      avg (atom (fullMean n (d + 1) a)) (fixedMass (clauseWeight h) (bad (d + 1) z)) := by
  let t := fullMean n (d + 1) a
  let p (c : RandomClause n (d + 1)) := (t : ℝ) * clauseWeight h c
  have hp : Prob (weight p) := cloud_prob
    (fun c ↦ mul_nonneg (NNReal.coe_nonneg _) (clauseWeight_pos h c).le)
    (hasSum_fintype _).summable
  have he := poisson_cloud_real (fun c ↦ (clauseWeight_pos h c).le)
    (sum_clauseWeight h) (bad_pay (d + 1) z).probe t
  rw [law_thin h a z (fun S ↦ ¬TreePacking z S)]
  exact (compare_filter z (one z) hp).trans_eq he.symm

/-- Lemma 3.3. Width is d+1, so a parent has d partners in each of its
clauses. The bound is uniform over all nonnegative real intensities in
the stated interval. The subformula and forbidden set may both depend
on the complete observed formula. -/
theorem small_complete_forcing_trees :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : d + 1 ≤ n) (a : ℝ≥0),
      (a : ℝ) ≤ ForcingDrift.mean (d + 1) → ∀ z : Assignment n,
        1 - exp (-price n (d + 1)) ≤
          (law h a).real {ω | Avoids (d + 1) (formula z ω) z} := by
  have ht : Tendsto (fun d : ℕ ↦ d + 1) atTop atTop := by
    exact tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) tendsto_id
  filter_upwards [ht.eventually eventual_fractional] with d hd
  filter_upwards [hd] with n hn
  intro h a ha z
  have hf := (support_failure h a z).trans (hn h a ha z)
  have he : (law h a).real {ω | Avoids (d + 1) (formula z ω) z}ᶜ ≤ exp (-price n (d + 1)) :=
    by
      refine le_trans ?_ hf
      exact measureReal_mono fun ω hw hp ↦ hw (avoids_of_packing z ω hp)
  rw [measureReal_compl (avoids_measurable z), probReal_univ] at he
  exact sub_le_comm.mp he

end

end

end Papers.arxiv_2611_05981.PoissonSupport
