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

public import Papers.arxiv_2611_05981.WeakPlanted
public import Papers.arxiv_2611_05981.WeakOrdinary

/-!
# Invariance of the ordinary update under simultaneous bit complementation
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open TreeUpdate

variable {d N : ℕ} {D : ℝ} {μ : ProbabilityMeasure Observation}

/-- Complement a bit probability. -/
@[expose] def complement (p : BitProb) : BitProb :=
  ⟨1 - (p : ℝ), sub_nonneg.mpr p.property.2, sub_le_self _ p.property.1⟩

/-- Change the names of the two root states in both marginal distributions. -/
@[expose] def reflect (x : Observation) := (complement x.1, complement x.2)

theorem complement_continuous : Continuous complement :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

theorem reflect_continuous : Continuous reflect :=
  (complement_continuous.comp continuous_fst).prodMk
    (complement_continuous.comp continuous_snd)

private def switch : (Fin N → Signs d) ≃ (Fin N → Signs d) where
  toFun s j := (!(s j).1, (s j).2)
  invFun s j := (!(s j).1, (s j).2)
  left_inv s := funext fun j ↦ by simp
  right_inv s := funext fun j ↦ by simp

private theorem switch_ratio {g : Observation → ℝ} (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin (N * d) → Observation) (s : Fin N → Signs d) :
    ratio g (x, switch s) = complement (ratio g (x, s)) := by
  have hq : ∀ j i, table g (x, s) j i ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ hg _
  apply Subtype.ext
  change (clamp (posterior (table g (x, s)) (switch s)) : ℝ) =
    1 - (clamp (posterior (table g (x, s)) s) : ℝ)
  rw [clamp_mem (Ordinary.posterior_bounds _ hq), clamp_mem (Ordinary.posterior_bounds _ hq)]
  exact (invert_root _ _).2

theorem PriorPair.symmetric_at (h : PriorPair μ) (hd : 0 < d) (N : ℕ)
    {f : Observation → ℝ} (hf : Continuous f) :
    ordinaryAt μ d N f = ordinaryAt μ d N (f ∘ reflect) := by
  have he (g : Observation → ℝ) (hg : Continuous g) :
      ordinaryAt μ d N g = mean (replicas (Fin (N * d)) μ) (fun x ↦
        E (iid (Ordinary.literals d) N) fun s ↦
          mass post (x, s) / mass pre (x, s) * g (output (x, s))) := by
    obtain ⟨_, _, hb⟩ := bounded hg
    exact mean_star μ ((h.balance hd N).weighted (output_score hg hb))
  rw [he f hf, he _ (hf.comp reflect_continuous)]
  refine congrArg _ (funext fun x ↦ ?_)
  rw [E, E, ← Equiv.sum_comp switch]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hm (g : Observation → ℝ) : mass g (x, switch s) = mass g (x, s) :=
    (invert_root (table g (x, s)) s).1
  have ho : output (x, switch s) = reflect (output (x, s)) :=
    Prod.ext (switch_ratio (g := pre) (fun y ↦ y.1.property) x s)
      (switch_ratio (g := post) (fun y ↦ y.2.property) x s)
  rw [signs_uniform, signs_uniform, hm, hm, ho]
  rfl

theorem PriorPair.symmetric (h : PriorPair μ) (hd : 0 < d) (hD : 0 ≤ D) :
    (h.next hd hD).map reflect = h.next hd hD := by
  refine measure_eq fun f _ hf ↦ ?_
  rw [mean_map _ reflect_continuous.measurable hf.continuous.measurable]
  change mean _ (f ∘ reflect) = _
  rw [h.continuous_next hd hD (hf.continuous.comp reflect_continuous),
    h.continuous_next hd hD hf.continuous]
  exact tsum_congr fun N ↦ congrArg (Ordinary.pois D N * ·) (h.symmetric_at hd N hf.continuous).symm

end

end

end Papers.arxiv_2611_05981.Weak
