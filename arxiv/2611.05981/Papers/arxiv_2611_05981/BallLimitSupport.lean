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

public import Papers.arxiv_2611_05981.BallLimitEncode
public import Papers.arxiv_2611_05981.SupportIndexed

/-!
# Poissonizing the one-true-literal law
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

open scoped NNReal
open SoftField

variable {n d : ℕ}

theorem cloud_formula (P : Policy d) (h : d + 1 ≤ n) (L : ℝ≥0)
    {f : Instance n (d + 1) → ℝ} (hf : Probe f) :
    mixDegree L (fun j ↦ formula P h j f) =
      Neighborhood.avg (weight (fun c ↦ (L : ℝ) * (clause P h).wt c))
        (fun x ↦ f (bag x.2)) := by
  rw [← Neighborhood.poisson_cloud_real (clause P h).pos (clause P h).total hf L]
  unfold mixDegree
  refine tsum_congr fun j ↦ ?_
  rw [pois_eq L.coe_nonneg]
  rfl

/-- The all-false assignment used for marking the literals by their truth values. -/
@[expose] def off (n : ℕ) : Assignment n := fun _ ↦ false

theorem off_count (c : RandomClause n (d + 1)) :
    (sat (drawClause c) (off n)).card = count c := by
  have he : recode (off n) c = c := by
    obtain ⟨s, a⟩ := c
    simp [recode, off]
  exact he ▸ recode_count (off n) c

theorem one_rate (h : d + 1 ≤ n) (a : ℝ≥0) (c : RandomClause n (d + 1)) :
    (if PoissonSupport.one (off n) c
       then (PoissonSupport.fullMean n (d + 1) a : ℝ) * clauseWeight h c else 0) =
      (↑(n * a : ℝ≥0) : ℝ) * (clause (one d) h).wt c := by
  simp only [PoissonSupport.one, off_count, clause, one, clauseLaw, flat,
    LocalRepair.Row.uniform_weight, PoissonSupport.fullMean, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
  split <;> ring

theorem recode_indexed (x : Assignment n) (ω : PoissonSupport.Sample n d) :
    signedBag x (bag (PoissonSupport.realized (off n) ω)) =
      bag (PoissonSupport.realized x ω) := by
  rw [signedBag, map_bag]
  refine congrArg bag (funext fun j ↦ ?_)
  let i : PoissonSupport.Label n d :=
    ⟨(PoissonSupport.index ω j).1,
      (ω (PoissonSupport.index ω j).1).2 (PoissonSupport.index ω j).2.val⟩
  change recode x (PoissonSupport.signed (off n) i) = PoissonSupport.signed x i
  refine congrArg (Sigma.mk (PoissonSupport.signed (off n) i).1) ?_
  funext u
  change (if x u then !((PoissonSupport.clause (off n) i.1 i.2).sign u)
    else (PoissonSupport.clause (off n) i.1 i.2).sign u) =
    (PoissonSupport.clause x i.1 i.2).sign u
  simp only [PoissonSupport.clause, off]
  cases hx : x u <;> simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

theorem support_event (h : d + 1 ≤ n) (a : ℝ≥0) (Q : Instance n (d + 1) → Prop) :
    (PoissonSupport.law h a).real {ω | Q (bag (PoissonSupport.realized (off n) ω))} =
      mixDegree (n * (a : ℝ)) (fun j ↦ formula (one d) h j (PoissonSupport.hit Q)) := by
  simp only [PoissonSupport.bag_realized]
  have ht : (n : ℝ) * a = ↑(n * a : ℝ≥0) := by simp
  rw [ht, cloud_formula _ _ _ (PoissonSupport.hit_probe Q)]
  have hp (c) : 0 ≤ (PoissonSupport.fullMean n (d + 1) a : ℝ) * clauseWeight h c :=
    mul_nonneg (by positivity) (clauseWeight_pos h c).le
  rw [PoissonSupport.law_collect, PoissonSupport.average,
    (PoissonSupport.intensity_split h a (off n)).cloud (PoissonSupport.intensity_nonneg _ _)
      (hasSum_fintype _).summable (fun _ ↦ le_rfl) (hasSum_fintype _).summable
      (fun i ↦ ite_nonneg (hp i) le_rfl) (hasSum_fintype _).summable
      (PoissonSupport.hit_probe Q), zero_shift_cloud _ le_rfl]
  simp only [applyShifts, one_rate, zero_add]
  rfl

theorem support_signed (h : d + 1 ≤ n) (a : ℝ≥0) (x : Assignment n)
    (Q : Instance n (d + 1) → Prop) :
    (PoissonSupport.law h a).real {ω | Q (bag (PoissonSupport.realized x ω))} =
      mixDegree (n * (a : ℝ)) (fun j ↦ formula (one d) h j
        (PoissonSupport.hit (fun F ↦ Q (signedBag x F)))) := by
  simpa only [recode_indexed] using
    support_event h a (fun F ↦ Q (signedBag x F))

end

end

end Papers.arxiv_2611_05981.BallLimit
