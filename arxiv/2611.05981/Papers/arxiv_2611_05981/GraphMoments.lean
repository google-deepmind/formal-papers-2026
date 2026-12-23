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

public import Papers.arxiv_2611_05981.GraphStable

/-!
# The cavity calculation for a weighted empirical moment
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter Augmentation
open scoped Topology

variable {d K t : ℕ} {D α b : ℝ} {f : ℝ → ℝ}
  {w : ∀ {n : ℕ}, 0 < n → Instance n (d + 1) → ℝ}

theorem slice_weighted (hd : 0 < d) (hD : 0 ≤ D) (hw : Stable d w)
    (hb : Tendsto (fun i ↦ random d i (w (positive d i.1))) (density α) (𝓝 b))
    (ht : Tendsto (meanVariation d K t (free hd hD K t)) (density α) (𝓝 0))
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    let X := free hd hD K t
    Tendsto (fun i ↦ slice d i N (fun F v ↦
      w (positive d (more 1 i).1) F * f (prior K (t + 1) F v))) (density α)
        (𝓝 (b * (if N < K then rootMean d X f N else rootMean d X f 0))) := by
  intro X
  let c := if N < K then rootMean d X f N else rootMean d X f 0
  obtain ⟨e, he, hi⟩ := hw.insert N
  have ht₁ := (he.comp (size_limit d α)).add
    ((((ratio_limit d N).comp (size_limit d α)).sub_const 1).abs.add
      ((ht.comp (density_fewer α 0 N)).const_mul (↑(N * d) : ℝ)))
  rw [sub_self, abs_zero, mul_zero, zero_add, zero_add] at ht₁
  refine close_tendsto ((hb.comp (density_fewer α 0 N)).mul_const c) ht₁ fun i ↦ ?_
  let hn := positive d i.1
  let h := Nat.le_of_succ_le (fits d i.1)
  let μ := formulaLaw (fits d i.1) (i.2 - N)
  let ν := uniformIdx (positive d (more 1 i).1)
  let a := fun y ↦ w hn (bag (y : FormulaDraw (size d i.1) (d + 1) (i.2 - N)))
  let u := fun y ↦ variation (uniformIdx hn) (prior K t
    (bag (y : FormulaDraw (size d i.1) (d + 1) (i.2 - N)))) X
  change |E ν _ - E μ a * c| ≤ e (size d i.1) +
    (|ratio (size d i.1) d N - 1| + ↑(N * d) * E μ u)
  rw [← E_const ν (E μ a * c), ← E_sub]
  refine (abs_E _ _).trans (E_le fun v _ ↦ ?_)
  rw [← E_scale, ← E_sub, ← E_mul, ← E_const μ |ratio (size d i.1) d N - 1|,
    ← E_add, ← E_const μ (e (size d i.1)), ← E_add]
  exact (abs_E _ _).trans (E_mono fun y _ ↦ weighted_error _ _ _ (hw.unit hn (bag y))
    (fun _ ↦ hf _) (hi hn h v y) (prior_test hn h hd hD v y K t N hf))

theorem reference_succ (hd : 0 < d) (hD : 0 ≤ D) (K t : ℕ) (f : ℝ → ℝ) :
    reference (free hd hD K (t + 1)) f =
      avg hD K (rootMean d (free hd hD K t) f) := by
  unfold reference free
  rw [tree]
  exact advance_prior _ hd hD K f

theorem weighted_limit (hd : 0 < d) (hD : 0 ≤ (d + 1) * α) (hw : Stable d w)
    (hb : Tendsto (fun i ↦ random d i (w (positive d i.1))) (density α) (𝓝 b))
    (ht : Tendsto (meanVariation d K t (free hd hD K t)) (density α) (𝓝 0))
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i ↦ random d i (fun F ↦
      w (positive d i.1) F * empirical (positive d i.1) K (t + 1) F f)) (density α)
      (𝓝 (b * reference (free hd hD K (t + 1)) f)) := by
  let H := fun i (F : Graph d i) v ↦ w (positive d i.1) F * f (prior K (t + 1) F v)
  have he (i) : random d i (fun F ↦
      w (positive d i.1) F * empirical (positive d i.1) K (t + 1) F f) = rooted d i (H i) := by
    simp only [rooted, H, E_mul, empirical]
  simp only [he, reference_succ]
  refine rooted_limit (b := 1) (fun i F v ↦ ?_)
    (slice_weighted hd hD hw hb ht hf) ?_
  · have hw' := hw.unit (positive d i.1) F
    have hf' := hf (prior K (t + 1) F v)
    exact (abs_of_nonneg (mul_nonneg hw'.1 hf'.1)).le.trans
      ((mul_le_of_le_one_left hf'.1 hw'.2).trans hf'.2)
  convert (truncated_sum hD K (rootMean d (free hd hD K t) f)).const_mul b using 1
  funext L
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end

end

end Papers.arxiv_2611_05981.GraphLaw
