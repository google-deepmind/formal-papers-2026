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

public import Papers.arxiv_2611_05981.LocalGraph

/-!
# Passing from damped test comparisons to an unbounded change of weights
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

open Filter
open scoped Topology

variable {A : Type} [Fintype A] {α b C D : ℝ} {f : Index → ℝ} {g : Params → ℝ}

theorem average_matches (μ : CoreLaw.Dist A) {u : A → Index → ℝ} {v : A → Params → ℝ}
    (h : ∀ x, Matches α (u x) (v x)) :
    Matches α (fun i ↦ E μ fun x ↦ u x i) (fun j ↦ E μ fun x ↦ v x j) := by
  refine Matches.sum univ (a := fun x i ↦ μ.wt x * u x i)
    (b := fun x j ↦ μ.wt x * v x j) ?_
  intro x _
  have hx := h x
  unfold Matches at *
  simpa only [mul_sub, mul_zero] using hx.const_mul (μ.wt x)

theorem upper_of_matches (h : Matches α f g) (hg : ∀ j, g j ≤ b) :
    UpperLimit (jointFilter α) (fun z ↦ f z.2) b := by
  have hv := (UpperLimit.of_tendsto h).add (UpperLimit.const _ b)
  rw [zero_add] at hv
  exact hv.of_le (Eventually.of_forall fun z ↦ by linarith only [hg z.1])

theorem cutoff_comparison {f' e : Index → ℝ} {g' h : Params → ℝ} (hC : 0 ≤ C)
    (hf : Matches α f' g') (he : Matches α e h) (h₁ : ∀ i, |f i - f' i| ≤ C * e i)
    (h₂ : ∀ j, h j ≤ b) (h₃ : ∀ j, |g j - g' j| ≤ C * b) :
    UpperLimit (jointFilter α) (fun z ↦ |f z.2 - g z.1|) (C * b + C * b) := by
  unfold Matches at hf
  have hm := (((upper_of_matches he h₂).scale hC).add
    (UpperLimit.of_tendsto hf.abs)).add (UpperLimit.const _ (C * b))
  rw [abs_zero, add_zero] at hm
  exact hm.of_le (Eventually.of_forall fun z ↦ (triple_diff _ _ _ _).trans
    (add_le_add (add_le_add (h₁ z.2) le_rfl) (h₃ z.1)))

theorem remove_cutoff (h : ∀ a ∈ Set.Ioc (0 : ℝ) 1,
    UpperLimit (jointFilter α) (fun z ↦ |f z.2 - g z.1|) (C * (a * D) + C * (a * D))) :
    Matches α f g := by
  have he := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const D).const_mul C
  have ht := he.add he
  rw [zero_mul, mul_zero, add_zero] at ht
  refine tendsto_abs_zero (UpperLimit.close ht ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact h (1 / n) ⟨by positivity, div_le_one_of_le₀ hn' (by positivity)⟩

theorem average_error (μ : CoreLaw.Dist A) {u v e : A → ℝ}
    (h : ∀ x, |u x - v x| ≤ C * e x) : |E μ u - E μ v| ≤ C * E μ e := by
  rw [← E_sub, ← E_mul]
  exact (abs_E _ _).trans (E_mono fun x _ ↦ h x)

end

end

end Papers.arxiv_2611_05981.LocalLaw
