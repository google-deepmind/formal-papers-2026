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

public import Papers.arxiv_2611_05981.TreeFlowRepresentation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The weighted parent law from the marked clause intensities
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

/-- The law at a potential surviving child, including the probability
that all its siblings were pinned. -/
@[expose] def singles (P : Params) (X : MarkedLaw) :=
  X.law.scale (P.siblings X.law)

/-- Jump when the parent literal is true under the planting. -/
@[expose] def up (z : Mark) : Mark := (a z.1, z.2)

/-- Jump when the parent literal is false under the planting. -/
@[expose] def down (z : Mark) : Mark := (-a z.1, z.2)

/-- Read the field and size on one weighted history. -/
@[expose] def point (X : MarkedLaw) (i : X.law.Sample) : Mark :=
  (X.law.value i, X.size i)

/-- After tilting, the nonzero clause marks have equal intensities
for both signs. The neutral intensity is fixed by the original rate. -/
structure ClauseLaw {A : Type} (P : Params) (p : A → ℝ) (v : A → Message)
    (X : MarkedLaw) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  finite : Summable p
  measured : Measured P X
  tiltSum : Summable (tilt p v)
  neutral : 0 ≤ (∑' i, p i) - P.rate - 2 * (singles P X).u
  split : ∀ f : Mark → ℝ, Probe f → ∑' i, tilt p v i * f (data (v i)) =
    ((∑' i, p i) - P.rate - 2 * (singles P X).u) * f 0 +
    (∑' i, (singles P X).intensity i * f (up (point X i))) +
    ∑' i, (singles P X).intensity i * f (down (point X i))

variable {A : Type} {P : Params} {p : A → ℝ} {v : A → Message} {X : MarkedLaw}

theorem ClauseLaw.reg (h : ClauseLaw P p v X) : Regular (singles P X) :=
  h.measured.valid.reg.scale h.measured.valid.siblings.1

theorem ClauseLaw.compensation (h : ClauseLaw P p v X) :
    (∑' i, tilt p v i) - (∑' i, p i) = -P.rate + (singles P X).h := by
  have he := h.split _ Probe.one
  simp only [mul_one] at he
  have hm := h.reg.base_eq
  rw [base_u h.reg] at hm
  linarith only [he, hm]

/-- The joint signed shift has precisely the field difference and
the sum of the two volumes, before adding the parent. -/
theorem shifts_pair (X : MarkedLaw) (x y : Cloud X.law.Sample) :
    shift (up ∘ point X) x + shift (down ∘ point X) y =
    (shift X.law.jump x - shift X.law.jump y, X.children x + X.children y) := by
  ext <;> simp [shift, Prod.fst_sum, Prod.snd_sum, up, down, point, Law.jump,
    MarkedLaw.children, sub_eq_add_neg]

theorem parent_value (P : Params) (X : MarkedLaw) (f : Mark → ℝ) :
    freeValue (X.parent P) f / P.S =
    exp (-P.rate + (singles P X).h) *
      ∑' x : Cloud X.law.Sample × Cloud X.law.Sample,
        weight (singles P X).intensity x.1 * weight (singles P X).intensity x.2 *
          undo P.T f (shift (up ∘ point X) x.1 + shift (down ∘ point X) x.2) := by
  have hp := P.S_pos
  rw [freeValue, ← tsum_div_const, ← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [shifts_pair]
  let t := shift X.law.jump x.1 - shift X.law.jump x.2
  let K := weight (singles P X).intensity x.1 * weight (singles P X).intensity x.2
  change (if |t| ≤ P.T then P.S * exp (-P.rate) * exp (singles P X).h * K else 0) *
    exp t * f (t, X.family x) / P.S =
    exp (-P.rate + (singles P X).h) * (K *
      (if |t| ≤ P.T then exp t * f (t, X.family x) else 0))
  rw [exp_add]
  split
  · field_simp
  · simp

theorem ClauseLaw.parent (h : ClauseLaw P p v X) :
    Represents P (weight p) (combine P.T v) (X.parent P) := by
  refine ⟨weight_nonneg h.nonneg, weight_total h.nonneg h.finite, h.measured.parent, ?_, ?_⟩
  · intro i z he
    rw [combine] at he
    split at he
    · rename_i hi
      cases he
      exact hi.2
    · contradiction
  · intro f hf
    rw [parent_value]
    have hc := split_clouds (u := data ∘ v) (y := up ∘ point X) (z := down ∘ point X)
      (tilt_nonneg h.nonneg v) h.tiltSum h.reg.p_nonneg h.reg.p_finite
      h.reg.p_nonneg h.reg.p_finite h.neutral h.split (probe_undo hf P.T)
    refine Eq.trans ?_ (congrArg (exp (-P.rate + (singles P X).h) * ·) hc)
    rw [← h.compensation, ← tsum_mul_left]
    exact tsum_congr (tilt_weight p v P.T f)

end

end

end Papers.arxiv_2611_05981.TreeFlow
