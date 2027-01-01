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

public import Papers.arxiv_2611_05981.PoissonSupport
public import Papers.arxiv_2611_05981.SoftFieldSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The law of a finite observed row of Poisson support clauses
-/

namespace Papers.arxiv_2611_05981.PoissonSupport

public section

noncomputable section

open Real Finset MeasureTheory ProbabilityTheory SoftField
open scoped NNReal ENNReal

variable {n d : ℕ} {v : Fin n} {a : ℝ≥0} {h : d + 1 ≤ n}

/-- Discard the unread suffix of the independent stream. -/
@[expose] def observed {A : Type} (ω : ℕ × (ℕ → A)) : Cloud A :=
  ⟨ω.1, fun j ↦ ω.2 j.val⟩

/-- The finite prefix cylinder specifying the partners in this row. -/
@[expose] def restricts {A : Type} (r : Cloud A) (j : ℕ) : Set A :=
  if hj : j < r.1 then {r.2 ⟨j, hj⟩} else Set.univ

theorem observed_eq {A : Type} (r : Cloud A) :
    {ω | observed ω = r} = {r.1} ×ˢ Set.pi (↑(range r.1)) (restricts r) := by
  rcases r with ⟨l, r⟩
  ext ⟨j, f⟩
  change (Sigma.mk j (fun i : Fin j ↦ f i.val) : Cloud A) = ⟨l, r⟩ ↔
    j = l ∧ ∀ i ∈ range l, f i ∈ restricts ⟨l, r⟩ i
  constructor
  · intro he
    have hj : j = l := congrArg Sigma.fst he
    subst j
    have hf : (fun i : Fin l ↦ f i.val) = r := by simpa using he
    subst r
    exact ⟨rfl, fun i hi ↦ by simp [restricts, mem_range.mp hi]⟩
  · rintro ⟨rfl, hf⟩
    have he : (fun i : Fin j ↦ f i.val) = r := by
      funext i
      simpa [restricts, i.isLt] using hf i.val (mem_range.mpr i.isLt)
    rw [he]

theorem observed_meas (r : Cloud (Partners d v)) : MeasurableSet {ω | observed ω = r} := by
  rw [observed_eq]
  exact (measurableSet_singleton _).prod
    (MeasurableSet.pi (Set.toFinite _).countable
      (fun i _ ↦ by unfold restricts; split <;> measurability))

/-- Intensity per partner set in a single row. -/
@[expose] def rate (a : ℝ≥0) (v : Fin n) (_ : Partners d v) : ℝ :=
  a / (Fintype.card (Partners d v) : ℝ)

theorem rate_pos (a : ℝ≥0) (s : Partners d v) : 0 ≤ rate a v s := by
  unfold rate
  positivity

theorem rate_sum (h : d + 1 ≤ n) (a : ℝ≥0) (v : Fin n) :
    ∑' s : Partners d v, rate a v s = a := by
  let := partners_nonempty h v
  rw [tsum_fintype]
  simp only [rate, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem observed_weight (h : d + 1 ≤ n) (a : ℝ≥0) (r : Cloud (Partners d v)) :
    (atVariable h a v).real {ω | observed ω = r} = weight (rate a v) r := by
  let := partners_nonempty h v
  have he (j : ℕ) (hj : j ∈ range r.1) :
      (uniformOn Set.univ : Measure (Partners d v)) (restricts r j) =
        (Fintype.card (Partners d v) : ℝ≥0∞)⁻¹ := by
    simp [restricts, mem_range.mp hj, uniformOn_univ]
  rw [observed_eq, atVariable, Measure.real, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ ↦ by unfold restricts; split <;> measurability),
    prod_congr rfl he, prod_const, card_range, ENNReal.toReal_mul, ← Measure.real,
    poissonMeasure_real_singleton, weight, rate_sum h]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, rate,
    prod_const, card_fin, div_eq_mul_inv, inv_pow]
  ring

end

end

end Papers.arxiv_2611_05981.PoissonSupport
