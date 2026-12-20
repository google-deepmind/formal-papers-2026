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

public import Papers.arxiv_2611_05981.TreeFlowTilt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# The marked Poisson intensity of a complete clause
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

variable {A : Type} {p : A → ℝ} {v : A → Message} {P : Params} {X : MarkedLaw}
  {S : Finset (Shape P.d)} {f : Mark → ℝ}

/-- A clause consists of d independent child trees and a literal pattern. -/
abbrev ClauseSample {d : ℕ} (S : Finset (Shape d)) (A : Type) := (Fin d → A) × ↥S

/-- Every pattern has intensity equal to the forcing rate. -/
@[expose] def intensity (P : Params) (S : Finset (Shape P.d)) (p : A → ℝ)
    (c : ClauseSample S A) := (∏ i, p (c.1 i)) * P.rate

/-- Mark of a clause with independent child histories. -/
@[expose] def contribution {d : ℕ} (S : Finset (Shape d)) (v : A → Message)
    (c : ClauseSample S A) := effect c.2.val (v ∘ c.1)

theorem intensity_nonneg (P : Params) (S : Finset (Shape P.d)) (hp : ∀ i, 0 ≤ p i)
    (c : ClauseSample S A) : 0 ≤ intensity P S p c :=
  mul_nonneg (prod_nonneg fun _ _ ↦ hp _) P.pos.le

theorem intensity_sum (P : Params) (S : Finset (Shape P.d)) (hp : HasSum p 1) :
    HasSum (intensity P S p) (S.card * P.rate) := by
  have h := tuples P.d hp
  have ht : HasSum (fun _ : ↥S ↦ P.rate) (S.card * P.rate) := by
    simpa using hasSum_fintype (fun _ : ↥S ↦ P.rate)
  have hm := h.mul ht (summable_mul_of_summable_norm h.summable.norm ht.summable.norm)
  rw [one_mul] at hm
  exact hm

theorem sum_pattern_tilt (h : Admissible S) (p : A → ℝ) (v : A → Message)
    (x : Fin P.d → A) (f : Mark → ℝ) :
    ∑ s : ↥S, tilt (intensity P S p) (contribution S v) (x, s) *
      f (data (contribution S v (x, s))) =
    (∏ j, p (x j)) * P.rate * ((S.card - (1 : ℝ)) * f 0 +
      ∑ i, if live (v ∘ x) = {i} then excess (weighted f) (data (v (x i))) else 0) := by
  simp only [tilt, intensity, contribution, mul_assoc, weighted_eval, ← mul_sum]
  have he := h.effect_sum (weighted f) (v ∘ x)
  rw [weighted_zero] at he
  rw [S.sum_subtype (p := fun s ↦ s ∈ S) (fun _ ↦ Iff.rfl)] at he
  simpa only [Function.comp_apply] using
    congrArg (fun w ↦ (∏ j, p (x j)) * (P.rate * w)) he

theorem Represents.patterns (h : Represents P p v X) (hs : Admissible S) (hf : Probe f) :
    HasSum (fun x : Fin P.d → A ↦
      ∑ s : ↥S, tilt (intensity P S p) (contribution S v) (x, s) *
        f (data (contribution S v (x, s))))
      (((S.card : ℝ) * P.rate - P.rate - 2 * (singles P X).u) * f 0 +
        P.siblings X.law * jumpValue X up f + P.siblings X.law * jumpValue X down f) := by
  let B := jumpValue X up f + jumpValue X down f - 2 * X.law.u * f 0
  have ha := (tuples P.d h.prob).mul_right (((S.card : ℝ) - 1) * f 0)
  have hb := hasSum_sum (s := univ) (fun i _ ↦ h.single (h.excess_sum hf) i)
  have hc := (ha.add hb).mul_right P.rate
  rw [one_mul, sum_const, card_fin, nsmul_eq_mul] at hc
  have he : (((S.card : ℝ) - 1) * f 0 + P.d * (B / P.S * P.siblings X.law)) * P.rate =
      ((S.card : ℝ) * P.rate - P.rate - 2 * (singles P X).u) * f 0 +
        P.siblings X.law * jumpValue X up f + P.siblings X.law * jumpValue X down f := by
    have hh := div_mul_cancel₀ B P.S_pos.ne'
    rw [singles, Law.scale_u]
    calc
      _ = ((S.card : ℝ) - 1) * f 0 * P.rate + B / P.S * P.S * P.siblings X.law := by
        unfold Params.S
        ring
      _ = _ := by rw [hh]; unfold B; ring
  rw [he] at hc
  refine hc.congr_fun fun x ↦ ?_
  rw [sum_pattern_tilt hs, ← mul_sum]
  ring

theorem Represents.tilted (h : Represents P p v X) (hs : Admissible S) (hf : Probe f) :
    HasSum (fun x ↦ tilt (intensity P S p) (contribution S v) x *
      f (data (contribution S v x)))
      (((S.card : ℝ) * P.rate - P.rate - 2 * (singles P X).u) * f 0 +
        P.siblings X.law * jumpValue X up f + P.siblings X.law * jumpValue X down f) := by
  let g (x : ClauseSample S A) :=
    tilt (intensity P S p) (contribution S v) x * f (data (contribution S v x))
  have he := h.patterns hs hf
  have hg : HasSum (fun i ↦ ∑' j, g (i, j))
      (((S.card : ℝ) * P.rate - P.rate - 2 * (singles P X).u) * f 0 +
        P.siblings X.law * jumpValue X up f + P.siblings X.law * jumpValue X down f) := by
    simp only [tsum_fintype]
    exact he
  have ht : Summable g :=
    (summable_prod_of_nonneg (f := g) (fun x ↦ mul_nonneg (tilt_nonneg
      (intensity_nonneg P S h.nonneg) _ x) (hf.nonneg _))).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, hg.summable⟩
  exact ht.hasSum_iff.mpr (ht.tsum_prod.trans hg.tsum_eq)

end

end

end Papers.arxiv_2611_05981.TreeFlow
