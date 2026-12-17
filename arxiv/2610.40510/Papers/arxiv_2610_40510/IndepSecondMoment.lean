module

/-
Formalization of Lemma 4.28 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.IndepLimits
import Papers.arxiv_2610_40510.VariationalBridges
import Papers.arxiv_2610_40510.HardcoreFiniteGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 4.28, the independent-set moments

The profile estimate proves both limits in the configuration model at an
explicit density. Relating the first-moment rate to the Bethe parametrization
gives the form used in the proof of Eq. (2).
-/

public section
namespace Papers.arxiv_2610_40510

open Filter Real MeasureTheory IndepMoment
open scoped Topology Papers.arxiv_2610_40510

private lemma rate_eq_hardcore {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) :
    rate d x = (hardcorePhi d (x : ℂ)).re - x * log (hardcoreFugacity d (x : ℂ)).re := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 - 2 * x := by linarith
  rw [hardcorePhi_re d hx2, (hcFug_re_eq hx hx2).1, log_div (by positivity) (by positivity),
    log_mul hx.ne' (by positivity), log_pow, log_pow, Nat.cast_sub hd, Nat.cast_one, rate]
  unfold ColorEntropy.ent
  ring

/-- **Lemma 4.28**. There is a sequence of densities at the stated asymptotic
scale for which the independent-set count has the Bethe first-moment rate and
a subexponential second-moment ratio along the admissible orders. -/
theorem independent_set_second_moment :
  ∃ α : ℕ → ℝ,
    Tendsto (fun d : ℕ =>
      (d : ℝ) * α d - (2 * Real.log (d : ℝ) - 2 * Real.log (Real.log (d : ℝ)) + 2 -
        2 * Real.log 2)) atTop (𝓝 0) ∧
    ∀ᶠ d : ℕ in atTop,
      0 < α d ∧ α d < 1 / 2 ∧
      (∀ᶠ n : ℕ in admissibleFilter d,
        0 < ∫ g, (indepSetSizeCount g (α d) : ℝ) ∂cmMeasure d n) ∧
      Tendsto (fun n : ℕ =>
        Real.log (∫ g, (indepSetSizeCount g (α d) : ℝ) ∂cmMeasure d n) / (n : ℝ))
        (admissibleFilter d)
        (𝓝 ((hardcorePhi d (α d : ℂ)).re - α d * Real.log (hardcoreFugacity d (α d : ℂ)).re)) ∧
      Tendsto (fun n : ℕ =>
        Real.log ((∫ g, ((indepSetSizeCount g (α d) : ℝ) ^ 2) ∂cmMeasure d n) /
          (∫ g, (indepSetSizeCount g (α d) : ℝ) ∂cmMeasure d n) ^ 2) / (n : ℝ))
        (admissibleFilter d) (𝓝 0) := by
  refine ⟨density, density_limit, ?_⟩
  filter_upwards [eventually_suitable] with d h
  obtain ⟨hd, hp, hh, hs⟩ := h
  have hd1 : 1 ≤ d := by omega
  have hm := moment_limits hd1 hp hs
  rw [← rate_eq_hardcore hd1 hp hh]
  exact ⟨hp, hh, hm⟩

end Papers.arxiv_2610_40510
