module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.StrongL2NormLimit

/-! Strong L² convergence is preserved when subtracting convergent constants
on a finite-measure set, with the actual constant-function L² norm. -/
public noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace Papers.arxiv_2610_02983

theorem l2_error_sub_constant_tendsto {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {f : Ω → ℝ} {F : ℕ → Ω → ℝ} {c : ℕ → ℝ} {b : ℝ}
    (hf : MemLp f 2 ν) (hF : ∀ n, MemLp (F n) 2 ν)
    (ht : Tendsto (fun n => bochnerL2Norm ν (fun x => F n x - f x)) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 b)) :
    Tendsto (fun n => bochnerL2Norm ν (fun x => (F n x-c n)-(f x-b))) atTop (𝓝 0) := by
  have h1 : MemLp (fun _ : Ω => (1:ℝ)) 2 ν := memLp_const 1
  have hb (n : ℕ) : bochnerL2Norm ν (fun x => (F n x-c n)-(f x-b)) ≤
      bochnerL2Norm ν (fun x => F n x-f x)+|c n-b| *bochnerL2Norm ν (fun _ : Ω => (1:ℝ)) := by
    have he : (fun x => (F n x-c n)-(f x-b))=
        (F n-f)-(c n-b) • (fun _ : Ω => (1:ℝ)) := by
      funext x
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    have hh := bochnerL2Norm_sub ((hF n).sub hf) (h1.const_smul (c n-b))
    rw [bochnerL2Norm_const_smul] at hh
    exact hh
  apply squeeze_zero (fun n => bochnerL2Norm_nonneg _) hb
  simpa only [sub_self,abs_zero,zero_mul,add_zero] using
    ht.add ((hc.sub_const b).abs.mul_const (bochnerL2Norm ν (fun _ : Ω => (1:ℝ))))

end Papers.arxiv_2610_02983
