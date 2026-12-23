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

public import Papers.arxiv_2611_05981.SymmetricSeries

/-!
# Superposition of independent Poisson clouds for finite jump measures
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

open Finset
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem conv_sum {A : Type} (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Finset A)
    (f : A → Measure ℝ) [∀ i, IsFiniteMeasure (f i)] :
    μ ∗ (∑ i ∈ s, f i) = ∑ i ∈ s, μ ∗ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, Measure.conv_add, ih]

theorem conv_smul (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) : μ ∗ (c • ν) = c • (μ ∗ ν) := by
  have : IsFiniteMeasure (c • ν) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top _ _)⟩
  rw [Measure.conv_comm, Measure.conv_smul_left, Measure.conv_comm ν μ]

theorem coeff_zero (μ : Measure ℝ) : coeff μ 0 = Measure.dirac 0 := by simp [coeff, power]

theorem coeff_succ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    (↑(n + 1) : ℝ≥0∞) • coeff μ (n + 1) = μ ∗ coeff μ n := by
  have hp : (↑(n + 1) : ℝ≥0∞) ≠ 0 := by positivity
  have hq : (↑n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [coeff, power, coeff, conv_smul _ _ (ENNReal.inv_ne_top.mpr hq), smul_smul,
    Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (.inl hp) (.inl (by finiteness)),
    ← mul_assoc, ENNReal.mul_inv_cancel hp (by finiteness), one_mul]

theorem coeff_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℕ) :
    coeff (μ + ν) n = ∑ p ∈ antidiagonal n, coeff μ p.1 ∗ coeff ν p.2 := by
  induction n with
  | zero => simp [coeff_zero]
  | succ n ih =>
    let a (p : ℕ × ℕ) := (p.1 : ℝ≥0∞) • (coeff μ p.1 ∗ coeff ν p.2)
    let b (p : ℕ × ℕ) := (p.2 : ℝ≥0∞) • (coeff μ p.1 ∗ coeff ν p.2)
    have hs : (↑(n + 1) : ℝ≥0∞) • (∑ p ∈ antidiagonal (n + 1), coeff μ p.1 ∗ coeff ν p.2) =
        (∑ p ∈ antidiagonal (n + 1), a p) + (∑ p ∈ antidiagonal (n + 1), b p) := by
      rw [smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p hp ↦ ?_
      unfold a b
      rw [← add_smul, ← Nat.cast_add, mem_antidiagonal.mp hp]
    rw [Nat.sum_antidiagonal_succ (f := a), Nat.sum_antidiagonal_succ' (f := b)] at hs
    have he : (↑(n + 1) : ℝ≥0∞) • coeff (μ + ν) (n + 1) =
        (↑(n + 1) : ℝ≥0∞) • (∑ p ∈ antidiagonal (n + 1), coeff μ p.1 ∗ coeff ν p.2) := by
      rw [coeff_succ, Measure.add_conv, ih, conv_sum, conv_sum, hs]
      simp only [a, b, Nat.cast_zero, zero_smul, zero_add]
      congr 1
      · refine sum_congr rfl fun p _ ↦ ?_
        rw [← Measure.conv_smul_left, coeff_succ, Measure.conv_assoc]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [← conv_smul _ _ (by finiteness), coeff_succ, ← Measure.conv_assoc,
        Measure.conv_comm ν (coeff μ _), Measure.conv_assoc]
    have hi := congrArg (fun m : Measure ℝ ↦ (↑(n + 1) : ℝ≥0∞)⁻¹ • m) he
    simpa only [smul_smul, ENNReal.inv_mul_cancel (by positivity : (↑(n + 1) : ℝ≥0∞) ≠ 0)
      (by finiteness), one_smul] using hi

theorem series_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    series (μ + ν) = series μ ∗ series ν := by
  have he : series μ ∗ series ν =
      Measure.sum (fun p : ℕ × ℕ ↦ coeff μ p.1 ∗ coeff ν p.2) := by
    rw [Measure.conv, series, series, Measure.prod_sum, Measure.map_sum (by fun_prop)]
    rfl
  rw [he, series]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    ← tsum_fiberwise _ (fun p : ℕ × ℕ ↦ p.1 + p.2)]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_add, sum_apply, _root_.tsum_subtype _
    (fun p : ℕ × ℕ ↦ (coeff μ p.1 ∗ coeff ν p.2) s)]
  rw [tsum_eq_sum (s := antidiagonal n) (fun p hp ↦
    Set.indicator_of_notMem (mt mem_antidiagonal.mpr hp) _)]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [Set.indicator_of_mem (show p ∈ (fun t : ℕ × ℕ ↦ t.1 + t.2) ⁻¹' {n} from
    mem_antidiagonal.mp hp)]

end

end

end Papers.arxiv_2611_05981.Symmetric
