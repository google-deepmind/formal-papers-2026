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

public import Papers.arxiv_2611_05981.TreeFlowSole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Integrating the three possible single-child contributions
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

variable {A : Type} {p : A → ℝ} {v : A → Message} {P : Params} {X : MarkedLaw}
  {f : Mark → ℝ}

/-- The tilt on a single surviving mark. -/
@[expose] def weighted (f : Mark → ℝ) (z : Mark) := exp (-z.1) * f z

theorem weighted_zero (f : Mark → ℝ) : weighted f 0 = f 0 := by simp [weighted]

theorem weighted_eval (f : Mark → ℝ) (m : Message) :
    eval (fun z ↦ exp (-z.1)) m * f (data m) = eval (weighted f) m := by
  cases m <;> simp [eval, weighted, data]

theorem probe_up (hf : Probe f) : Probe (weighted f ∘ up) := by
  obtain ⟨C, hc⟩ := hf.bound
  refine ⟨fun z ↦ mul_nonneg (exp_pos _).le (hf.nonneg _), C, fun z ↦ ?_⟩
  exact (mul_le_of_le_one_left (hf.nonneg (up z))
    (exp_le_one_iff.mpr (neg_nonpos.mpr (a_nonneg z.1)))).trans (hc _)

theorem Represents.down_sum (h : Represents P p v X) (hf : Probe f) :
    HasSum (fun i ↦ p i * eval (weighted f ∘ down) (v i))
      (freeValue X (weighted f ∘ down) / P.S) := by
  let g (z : Mark) := if |z.1| ≤ P.T then weighted f (down z) else 0
  obtain ⟨C, hc⟩ := hf.bound
  have hc₀ := (hf.nonneg 0).trans (hc 0)
  have hg : Probe g := by
    constructor
    · intro z
      dsimp [g]
      split
      · exact mul_nonneg (exp_pos _).le (hf.nonneg _)
      · exact le_rfl
    · refine ⟨exp (a (-P.T)) * C, fun z ↦ ?_⟩
      dsimp [g]
      split
      · rename_i hz
        have he : -(down z).1 ≤ a (-P.T) := by
          simp only [down, neg_neg]
          exact a_antitone (abs_le.mp hz).1
        exact mul_le_mul (exp_monotone he) (hc _) (hf.nonneg _) (exp_pos _).le
      · positivity
  have he : freeValue X g = freeValue X (weighted f ∘ down) := by
    refine tsum_congr fun i ↦ ?_
    by_cases hi : X.law.mass i = 0
    · simp [hi]
    simp only [g, ite_eq_left (h.measured.valid.window i hi), Function.comp_apply]
  have hu := h.statistic hg
  rw [he] at hu
  refine hu.congr_fun ?_
  intro i
  cases hv : v i with
  | none => rfl
  | some z => simp only [eval, g, ite_eq_left (h.window _ _ hv), Function.comp_apply]

/-- Integrate a test of the jump and size against the child intensity. -/
@[expose] def jumpValue (X : MarkedLaw) (y : Mark → Mark) (f : Mark → ℝ) :=
  ∑' i, X.law.intensity i * f (y (point X i))

theorem up_pair (h : Measured P X) (hf : Probe f) :
    freeValue X (fun z ↦ (weighted f ∘ up) (flip z)) + freeValue X (weighted f ∘ up) =
    jumpValue X up f := by
  have hs := (probe_up hf).weighted_sum
    (p := fun i ↦ X.law.mass i * exp (-X.law.value i))
    (fun i ↦ mul_nonneg (h.valid.reg.nonneg _) (exp_pos _).le) h.valid.reg.minus (point X)
  have ht := (probe_up hf).weighted_sum
    (p := fun i ↦ X.law.mass i * exp (X.law.value i))
    (fun i ↦ mul_nonneg (h.valid.reg.nonneg _) (exp_pos _).le) h.valid.reg.plus (point X)
  rw [freeValue_flip h (weighted f ∘ up)]
  change (∑' i, X.law.mass i * exp (-X.law.value i) * (weighted f ∘ up) (point X i)) +
    (∑' i, X.law.mass i * exp (X.law.value i) * (weighted f ∘ up) (point X i)) = _
  rw [← hs.tsum_add ht]
  refine tsum_congr fun i ↦ ?_
  have he := plus_eq (X.law.value i)
  simp only [Function.comp_apply, weighted, point, up, Law.intensity]
  rw [exp_neg (a _)]
  have hw := exp_pos (a (X.law.value i))
  field_simp
  rw [add_comm (exp (-_)) _, ← he]
  ring

theorem down_value (X : MarkedLaw) (f : Mark → ℝ) :
    freeValue X (weighted f ∘ down) = jumpValue X down f := by
  refine tsum_congr fun i ↦ ?_
  simp only [Function.comp_apply, weighted, point, down, Law.intensity, neg_neg]
  rw [← minus_eq (X.law.value i), exp_neg]
  field_simp

theorem Represents.excess_sum (h : Represents P p v X) (hf : Probe f) :
    HasSum (fun i ↦ p i * eval (excess (weighted f)) (v i))
      ((jumpValue X up f + jumpValue X down f - 2 * X.law.u * f 0) / P.S) := by
  have hu := h.statistic (probe_up hf)
  have hr := h.statistic ((probe_up hf).comp flip)
  have hd := h.down_sum hf
  have hb := (h.statistic Probe.one).mul_right (2 * f 0)
  have he := (((hr.add hu).add hd).sub hb)
  rw [← add_div, up_pair h.measured hf, down_value, freeValue_one h.measured] at he
  have hx : jumpValue X up f / P.S + jumpValue X down f / P.S -
      X.law.u / P.S * (2 * f 0) =
      (jumpValue X up f + jumpValue X down f - 2 * X.law.u * f 0) / P.S := by ring
  rw [hx] at he
  refine he.congr_fun ?_
  intro i
  cases v i <;> simp [eval, excess, weighted_zero]
  ring

end

end

end Papers.arxiv_2611_05981.TreeFlow
