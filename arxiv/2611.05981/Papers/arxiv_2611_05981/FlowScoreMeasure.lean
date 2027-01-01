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

public import Papers.arxiv_2611_05981.FlowScoreVolume
public import Papers.arxiv_2611_05981.FlowScoreRaw
public import Papers.arxiv_2611_05981.SymmetricIteration

/-!
# Recovering the Borel measure of the symmetrized marginal
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Finset TreeFlow SoftField MeasureTheory
open scoped ENNReal

variable {P : Params} {X : MarkedLaw} {A : Type} {p : A → ℝ} {v : A → Message}

/-- The f-weighted field law under the fair sign of the planted bit.
A pinned vertex contributes no mass. -/
@[expose] def marginal (P : Params) (p : A → ℝ) (v : A → Message) : Measure ℝ :=
  Measure.sum fun i ↦ ENNReal.ofReal (P.S * p i *
      eval (fun z ↦ 1 / (2 * cosh z.1)) (v i)) •
    (Measure.dirac (data (v i)).1 + Measure.dirac (-(data (v i)).1))

private theorem indicator_sum (a : ℝ) (w : Message) (s : Set ℝ) :
    (ENNReal.ofReal (a * eval (fun z ↦ 1 / (2 * cosh z.1)) w) •
      (Measure.dirac (data w).1 + Measure.dirac (-(data w).1))) s =
      ENNReal.ofReal (a * eval (symScore (fun z ↦ s.indicator (1 : ℝ → ℝ) z.1)) w) := by
  classical
  cases w with
  | none => simp [eval]
  | some z =>
    simp only [data, Option.getD_some, eval, smul_apply, smul_eq_mul,
      add_apply, Measure.dirac_apply, symScore, TreeFlow.flip]
    by_cases h₁ : z.1 ∈ s
    · by_cases h₂ : -z.1 ∈ s
      · simp only [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂, Pi.one_apply]
        rw [← two_mul, mul_one, mul_comm, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
      · simp [h₁, h₂]
    · by_cases h₂ : -z.1 ∈ s <;> simp [h₁, h₂]

theorem marginal_eq (h : Weighted P p v X) (hp : ∀ i, 0 ≤ p i) (hr : Regular X.law) :
    marginal P p v = Symmetric.atoms X.law := by
  classical
  ext s hs
  let f (z : Mark) := s.indicator (1 : ℝ → ℝ) z.1
  have hf : Probe f := by
    refine ⟨?_, ⟨1, ?_⟩⟩ <;> intro z <;> by_cases hz : z.1 ∈ s <;> simp [f, hz]
  have hh := h f hf
  have hi := hf.weighted_sum hr.nonneg hr.finite (point X)
  have he := congrArg ENNReal.ofReal hh.tsum_eq
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (mul_nonneg P.S_pos.le (hp i))
      (eval_nonneg (symScore_probe hf).nonneg _)) hh.summable,
    ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hr.nonneg j) (hf.nonneg _)) hi] at he
  rw [marginal, Measure.sum_apply _ hs, Symmetric.atoms, Measure.sum_apply _ hs]
  simp only [indicator_sum]
  refine he.trans (tsum_congr fun j ↦ ?_)
  by_cases hj : X.law.value j ∈ s <;> simp [f, point, Measure.dirac_apply, hj]

theorem atoms_scale (L : Law) {c : ℝ} (hc : 0 ≤ c) :
    Symmetric.atoms (L.scale c) = Symmetric.scale c (Symmetric.atoms L) := by
  ext s hs
  simp only [Symmetric.atoms, Law.scale, Measure.sum_apply _ hs, Symmetric.scale,
    smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc, mul_assoc, ENNReal.tsum_mul_left]

theorem atoms_clip (L : Law) (T : ℝ) :
    Symmetric.atoms (L.clip T) = (Symmetric.atoms L).restrict (Set.Icc (-T) T) := by
  rw [Symmetric.atoms, Symmetric.atoms, Measure.restrict_sum _ measurableSet_Icc]
  congr 1
  funext i
  rw [Measure.restrict_smul, restrict_dirac]
  by_cases hi : |L.value i| ≤ T
  · simp [Law.clip, hi, abs_le.mp hi]
  · simp [Law.clip, hi, show L.value i ∉ Set.Icc (-T) T from mt abs_le.mpr hi]

end

end

end Papers.arxiv_2611_05981.FlowScore
