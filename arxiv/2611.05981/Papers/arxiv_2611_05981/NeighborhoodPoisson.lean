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

public import Papers.arxiv_2611_05981.NeighborhoodMean
import Mathlib.Tactic.Ring

/-!
# From the random clause count to independent marked intensities
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

open ProbabilityTheory
open scoped NNReal

variable {C : Type} {w p : C → ℝ} {f : Multiset C → ℝ}

/-- Convert the Poisson experiment with iid draws to ordered cloud mass.
The payoff may be a sum of many root observables. -/
theorem poisson_cloud_real [Fintype C] (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hf : Probe f) (m : ℝ≥0) :
    (∑' j, (poissonMeasure m).real {j} * fixedMass w f j) =
      avg (weight (fun c ↦ (m : ℝ) * w c)) (fun x ↦ f (bag x.2)) := by
  let p (c : C) := (m : ℝ) * w c
  have hp (c) : 0 ≤ p c := mul_nonneg (NNReal.coe_nonneg _) (hw c)
  have hs := cloud_prob hp (hasSum_fintype p).summable
  have h := hf.weighted_sum hs.pos hs.total.summable (fun x ↦ bag x.2)
  have he : ∑' i, p i = (m : ℝ) := by simp [p, ← mul_sum, ht]
  unfold avg
  rw [h.tsum_sigma]
  refine tsum_congr fun j ↦ ?_
  rw [tsum_fintype, fixedMass, mul_sum, poissonMeasure_real_singleton]
  refine sum_congr rfl fun d _ ↦ ?_
  change _ = weight p ⟨j, d⟩ * f (bag d)
  rw [weight, he]
  simp only [p, prod_mul_distrib, prod_const, card_fin]
  ring

theorem poisson_cloud [Fintype C] (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hf : Probe f) (m : ℕ) :
    poissonMass w f m = avg (weight (fun c ↦ m * w c)) (fun x ↦ f (bag x.2)) := by
  simpa only [poissonMass, NNReal.coe_natCast] using poisson_cloud_real hw ht hf (m : ℝ≥0)

/-- Filtering out a set of marks leaves an independent Poisson cloud
on the surviving marks, at unchanged intensities. -/
theorem thin [Finite C] (hp : ∀ i, 0 ≤ p i) (P : C → Prop) [DecidablePred P] (hf : Probe f) :
    avg (weight p) (fun x ↦ f ((bag x.2).filter P)) =
      avg (weight (fun i ↦ if P i then p i else 0)) (fun x ↦ f (bag x.2)) := by
  let := Fintype.ofFinite C
  let a (i : C) := if P i then p i else 0
  let b (i : C) := if P i then 0 else p i
  let u (i : C) : Multiset C := if P i then {i} else 0
  have ha (i) : 0 ≤ a i := by unfold a; split <;> [exact hp _; exact le_rfl]
  have hb : 0 ≤ ∑ i, b i := sum_nonneg fun i _ ↦ by
    unfold b
    split <;> [exact le_rfl; exact hp _]
  have h : Split p u (fun _ : Unit ↦ ∑ i, b i) (fun _ ↦ 0) a (fun i ↦ {i}) := by
    intro g _
    simp only [tsum_fintype, Fintype.sum_unique, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by by_cases hi : P i <;> simp [u, a, b, hi]
  have he (x : Cloud C) : (bag x.2).filter P = shift u x := by
    let F : Multiset C →+ Multiset C := ⟨⟨Multiset.filter P, rfl⟩, Multiset.filter_add P⟩
    change F (∑ i, {x.2 i}) = ∑ i, u (x.2 i)
    rw [map_sum]
    exact sum_congr rfl fun i _ ↦ Multiset.filter_singleton P
  have ht := h.cloud hp (hasSum_fintype _).summable (fun _ ↦ hb) (hasSum_fintype _).summable
    ha (hasSum_fintype _).summable hf 0
  rw [zero_shift_cloud _ hb] at ht
  simp only [avg, he]
  simp only [applyShifts, zero_add] at ht
  exact ht

end

end

end Papers.arxiv_2611_05981.Neighborhood
