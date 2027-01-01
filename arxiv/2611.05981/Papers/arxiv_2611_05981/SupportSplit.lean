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

public import Papers.arxiv_2611_05981.SupportCylinders

/-!
# Superposition on the currently exposed set of parent variables
-/

namespace Papers.arxiv_2611_05981.PoissonSupport

public section

noncomputable section

open Real Finset MeasureTheory ProbabilityTheory SoftField
open scoped NNReal ENNReal

variable {n d : ℕ} {v : Fin n} {a : ℝ≥0} {h : d + 1 ≤ n}
variable {M : Type} [AddCommMonoid M] {U V : Finset (Fin n)}

/-- Mark space remembering which variable owns a row. -/
abbrev Label (n d : ℕ) := (v : Fin n) × Partners d v

/-- Zero rate outside the indicated rows. -/
@[expose] def intensity (a : ℝ≥0) (U : Finset (Fin n)) (s : Label n d) : ℝ :=
  if s.1 ∈ U then rate a s.1 s.2 else 0

theorem intensity_nonneg (a : ℝ≥0) (U : Finset (Fin n)) (s : Label n d) :
    0 ≤ intensity a U s :=
  ite_nonneg (rate_pos ..) le_rfl

theorem intensity_sum (a : ℝ≥0) (U : Finset (Fin n)) (g : Label n d → ℝ) :
    ∑' i, intensity a U i * g i =
      ∑ v ∈ U, ∑ s, rate a v s * g ⟨v, s⟩ := by
  rw [tsum_fintype, Fintype.sum_sigma]
  simp only [intensity, ite_mul, zero_mul, ← ite_sum_zero]
  rw [← sum_filter]
  simp

omit [AddCommMonoid M] in
theorem intensity_insert (a : ℝ≥0) (hv : v ∉ U) (y : Label n d → M) :
    Split (intensity a (insert v U)) y (rate a v) (fun s ↦ y ⟨v, s⟩) (intensity a U) y := by
  intro g _
  rw [intensity_sum, sum_insert hv, intensity_sum, tsum_fintype]

/-- Sum the marks in the observed rows, allowing multiple identical clauses. -/
@[expose] def collect (y : Label n d → M) (U : Finset (Fin n)) (r : Rows n d) : M :=
  ∑ v ∈ U, shift (fun s ↦ y ⟨v, s⟩) (r v)

theorem collect_insert (hv : v ∉ U) (y : Label n d → M) (r : Rows n d) :
    collect y (insert v U) r = shift (fun s ↦ y ⟨v, s⟩) (r v) + collect y U r :=
  sum_insert hv

/-- The expected payoff after independent Poisson sums on U. -/
@[expose] def average (a : ℝ≥0) (U : Finset (Fin n)) (y : Label n d → M)
    (f : M → ℝ) (t : M) := applyShifts (weight (intensity a U)) (shift y) f t

theorem average_empty (a : ℝ≥0) (y : Label n d → M) {f : M → ℝ} (hf : Probe f) (t : M) :
    average a ∅ y f t = f t := by
  have he : Split (intensity a ∅) y (fun _ : Unit ↦ 0) (fun _ ↦ 0)
      (fun _ : Unit ↦ 0) (fun _ ↦ 0) := by
    intro g _
    simp [intensity]
  rw [average, he.cloud (intensity_nonneg _ _) (hasSum_fintype _).summable
    (fun _ ↦ le_rfl) (hasSum_fintype _).summable (fun _ ↦ le_rfl) (hasSum_fintype _).summable hf,
    zero_shift_cloud _ le_rfl, zero_shift_cloud _ le_rfl]

theorem average_insert (a : ℝ≥0) (hv : v ∉ U) (y : Label n d → M)
    {f : M → ℝ} (hf : Probe f) (t : M) :
    average a (insert v U) y f t =
      ∑' r, weight (rate a v) r * average a U y f (t + shift (fun s ↦ y ⟨v, s⟩) r) :=
  (intensity_insert a hv y).cloud (intensity_nonneg _ _) (hasSum_fintype _).summable
    (rate_pos a) (hasSum_fintype _).summable (intensity_nonneg _ _)
    (hasSum_fintype _).summable hf t

end

end

end Papers.arxiv_2611_05981.PoissonSupport
