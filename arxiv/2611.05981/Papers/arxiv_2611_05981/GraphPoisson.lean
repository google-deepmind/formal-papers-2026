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

public import Papers.arxiv_2611_05981.GraphDensity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Convergence of the degree probabilities under joint density limits
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter
open scoped Topology

variable {A : Type} {l : Filter A} {n m : A → ℕ} {α : ℝ}

theorem falling (hn : Tendsto n l atTop) (hm : Tendsto (fun i ↦ (m i : ℝ) / n i) l (𝓝 α))
    (j : ℕ) :
    Tendsto (fun i ↦ ((m i).descFactorial j : ℝ) / n i ^ j) l (𝓝 (α ^ j)) := by
  induction j with
  | zero => simpa using (tendsto_const_nhds (f := l) (x := (1 : ℝ)))
  | succ j ih =>
    rw [pow_succ']
    have ht := (shift_numerator hn hm j).mul ih
    simpa only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', div_mul_div_comm] using ht

theorem avoiding (hn : Tendsto n l atTop) (hm : Tendsto (fun i ↦ (m i : ℝ) / n i) l (𝓝 α))
    (k : ℕ) :
    Tendsto (fun i ↦ (1 - hit (n i) k) ^ (m i)) l (𝓝 (exp (-(k * α)))) := by
  have ht := ((tendsto_one_add_div_pow_exp (-(k : ℝ))).comp hn).rpow hm
    (.inl (exp_pos _).ne')
  rw [rpow_def_of_pos (exp_pos _), log_exp, neg_mul] at ht
  apply ht.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop (k + 1))] with i hi
  have hp : (k : ℝ) < n i := by exact_mod_cast hi
  have hn' : 0 < (n i : ℝ) := lt_of_le_of_lt (by positivity) hp
  have hg : 0 ≤ 1 - hit (n i) k := sub_nonneg.mpr ((div_le_one hn').mpr hp.le)
  simp only [Function.comp_apply, neg_div, ← sub_eq_add_neg]
  unfold hit at hg ⊢
  rw [← rpow_natCast_mul hg, mul_div_cancel₀ _ hn'.ne', rpow_natCast]

theorem choose_hit (n m k j : ℕ) :
    (m.choose j : ℝ) * hit n k ^ j =
      (m.descFactorial j : ℝ) / n ^ j * k ^ j / j.factorial := by
  have hf : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, hit, div_pow]
  apply (eq_div_iff hf.ne').mpr
  ring

theorem bin_limit (hn : Tendsto n l atTop) (hm : Tendsto (fun i ↦ (m i : ℝ) / n i) l (𝓝 α))
    (k j : ℕ) :
    Tendsto (fun i ↦ bin (m i) (hit (n i) k) j) l (𝓝 (pois (k * α) j)) := by
  have ht := ((((falling hn hm j).mul_const ((k : ℝ) ^ j)).div_const (j.factorial : ℝ))).mul
    (avoiding hn (shift_numerator hn hm j) k)
  simp only [bin, choose_hit]
  convert ht using 2
  rw [pois, mul_pow]
  ring

theorem incident_limit (d j : ℕ) (α : ℝ) :
    Tendsto (fun i : Index ↦ bin i.2 (hit (size d i.1 + 1) (d + 1)) j)
      (density α) (𝓝 (pois ((d + 1) * α) j)) := by
  have he := bin_limit ((size_limit d α).comp (density_more α 1))
    ((actual_ratio d α).comp (density_more α 1)) (d + 1) j
  simpa only [Function.comp_def, more, size, Nat.add_assoc, Nat.cast_succ] using he

end

end

end Papers.arxiv_2611_05981.GraphLaw
