/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Four.Supremum
public import Papers.HeineShephard.VolumePolynomial.ThresholdFrontier
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
# A local test for semialgebraicity

Restrict the cubic family and its lifts to parameters within the small
triangle used in the proof of Theorem 1. Its diameter tends to zero.
Projecting away the common coefficient `b` leaves the possible increases.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open MvPolynomial Filter
open scoped Topology

variable {k : ℕ} {R : ℝ} {S T : Set (Coefficients 3 (3 + k))}

private theorem affine_slice (k : ℕ) (R w b : ℝ) :
    lifted k R (R + w) b = lifted k R R 0 +
      w • (lifted k R (R + 1) 0 - lifted k R R 0) +
      b • (lifted k R R 1 - lifted k R R 0) := by
  apply coefficients_eq_of_evaluate_nonneg
  intro t _
  have ea (u v : Coefficients 3 (3 + k)) : evaluate (u + v) t = evaluate u t + evaluate v t :=
    by simp only [evaluate, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have es (u v : Coefficients 3 (3 + k)) : evaluate (u - v) t = evaluate u t - evaluate v t :=
    by simp only [evaluate, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [ea, ea, evaluate_smul, evaluate_smul, es, es]
  simp only [evaluate_lifted]
  ring

theorem continuous_lifted (k : ℕ) (R : ℝ) :
    Continuous (fun p : ℝ × ℝ => lifted k R (R + p.1) p.2) := by
  conv =>
    enter [1, p]
    rw [affine_slice]
  exact (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)

/-- Feasible points in the shrinking parameter triangle. -/
def region (k : ℕ) (R : ℝ) (S : Set (Coefficients 3 (3 + k))) : Set (Fin 2 → ℝ) :=
  {p | 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ ∃ b : ℝ, 1 - p 0 ≤ b ∧ b ≤ 1 ∧
    lifted k R (R + p 1) b ∈ S}

theorem region_semialgebraic (hS : TauCeti.IsSemialgebraic S) :
    TauCeti.IsSemialgebraic (region k R S) := by
  let a : Fin 2 ⊕ Unit := Sum.inl 0
  let w : Fin 2 ⊕ Unit := Sum.inl 1
  let b : Fin 2 ⊕ Unit := Sum.inr ()
  let P : MultiIndex 3 (3 + k) → MvPolynomial (Fin 2 ⊕ Unit) ℝ := fun i =>
    C (lifted k R R 0 i) + X w * C (lifted k R (R + 1) 0 i - lifted k R R 0 i) +
      X b * C (lifted k R R 1 i - lifted k R R 0 i)
  have he (z : Fin 2 ⊕ Unit → ℝ) :
      (fun i => eval z (P i)) = lifted k R (R + z w) (z b) := by
    funext i
    rw [affine_slice]
    simp only [P, map_add, map_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
  have hu : TauCeti.IsSemialgebraic {z : Fin 2 ⊕ Unit → ℝ |
      1 - z a ≤ z b ∧ z b ≤ 1 ∧ lifted k R (R + z w) (z b) ∈ S} := by
    have hs := (TauCeti.isSemialgebraic_eval_le (1 - X a) (X b)).inter
      ((TauCeti.isSemialgebraic_eval_le (X b) 1).inter (hS.preimage_eval P))
    simpa only [inter_def, mem_preimage, mem_ofPred_eq, map_sub, map_one, eval_X, he] using hs
  have hp := hu.setOf_exists_sumElim
  have hg := (TauCeti.isSemialgebraic_eval_nonneg (X (1 : Fin 2))).inter
    ((TauCeti.isSemialgebraic_eval_le (X 1) (X 0)).inter hp)
  convert hg using 1
  ext p
  simp only [region, mem_ofPred_eq, mem_inter_iff, eval_X, a, b, w, Sum.elim_inl, Sum.elim_inr]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨c, hc⟩ => ⟨fun _ => c, hc⟩, fun ⟨y, hy⟩ => ⟨y (), hy⟩⟩

/-- Agreement near the rectangular example gives agreement of the entire
vertical section for each sufficiently small positive loss. -/
theorem region_local
    (heq : ∀ᶠ c in 𝓝 (lifted k R R 1), c ∈ S ↔ c ∈ T) :
    ∃ δ > 0, ∀ ε : ℝ, ε < δ → ∀ w : ℝ, ![ε, w] ∈ region k R S ↔ ![ε, w] ∈ region k R T := by
  have hcont : Tendsto (fun p : ℝ × ℝ => lifted k R (R + p.1) p.2)
      (𝓝 (0, 1)) (𝓝 (lifted k R R 1)) := by
    simpa only [add_zero] using (continuous_lifted k R).tendsto (0, 1)
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually heq)
  refine ⟨δ, hδ, ?_⟩
  intro ε hε x
  simp only [region, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine and_congr_right fun hx => and_congr_right fun hx' => exists_congr fun y =>
    and_congr_right fun hy => and_congr_right fun hy' => ?_
  apply he (y := (x, y))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
