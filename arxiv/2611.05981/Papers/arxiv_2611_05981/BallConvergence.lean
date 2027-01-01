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


public import Papers.arxiv_2611_05981.BallTests
public import Papers.arxiv_2611_05981.BallTruth
public import Papers.arxiv_2611_05981.BallDraw

/-!
# Lemma 2.4 on rooted isomorphism classes of actual balls
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree Ordinary ConnectEvents

open MeasureTheory
open scoped NNReal

variable {d : ℕ} {α : ℝ}

/-- Signed truncation of the ordinary factor tree, ignoring auxiliary spins. -/
@[expose] def ordinaryMean (d : ℕ) (D : ℝ≥0) (r : ℕ) (g : Kind → ℝ) :=
  ∫ ω, g (kind (treeBall (fun _ ↦ false) id ω r)) ∂PoissonTree.ordinary d D

/-- Joint planted truncation with the actual signs and plant. -/
@[expose] def plantedMean (d : ℕ) (a : ℝ≥0) (r : ℕ) (g : Kind → ℝ) :=
  ∫ s, g (kind (signedTreeBall s.1 Subtype.val s.2 r)) ∂PoissonTree.planted d a

/-- Planted truncation marked by truth values, for a fixed plant. -/
@[expose] def truthMean (d : ℕ) (a : ℝ≥0) (r : ℕ) (g : Kind → ℝ) :=
  ∫ s, g (kind (treeBall (fun _ ↦ false) (fun m i ↦ decide (i ∈ m.val)) s.2 r))
    ∂PoissonTree.planted d a

/-- One-true truncation marked by truth values. -/
@[expose] def oneMean (d : ℕ) (a : ℝ≥0) (r : ℕ) (g : Kind → ℝ) :=
  ∫ ω, g (kind (treeBall (fun _ ↦ false) (fun j i ↦ decide (i = j)) ω r))
    ∂PoissonTree.one d a

theorem ordinary_balls (d : ℕ) (hα : 0 ≤ α) :
    BallConvergence (ordinary d) α (relabel (fun _ ↦ false) Bool.not)
      (ordinaryMean d (rate d α).toNNReal) := by
  let D := (rate d α).toNNReal
  refine ball_convergence _ hα _ _ fun r g C hg ↦ ?_
  have he := tree_integral (represents_ordinary_not d) D r
    (g := fun t ↦ g (relabel (fun _ ↦ false) Bool.not (seeTree r t))) (C := C) (fun _ ↦ hg _)
  rw [show (D : ℝ) = rate d α from Real.coe_toNNReal _ (rate_nonneg d hα)] at he
  rw [he]
  simp only [see_ordinary, drawLaw, ordinaryMean, PoissonTree.ordinary, D]
  rw [integral_fun_snd (fun ω ↦ g (kind (treeBall (fun _ ↦ false) id ω r)))]
  rw [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

theorem planted_balls (d : ℕ) (hα : 0 ≤ α) :
    BallConvergence (planted d) α asSigns (plantedMean d (plantedRate d α).toNNReal) ∧
    BallConvergence (planted d) α (relabel (fun _ ↦ false) id)
      (truthMean d (plantedRate d α).toNNReal) := by
  let a := (plantedRate d α).toNNReal
  let := PoissonTree.planted_nonempty d
  have hp : 0 < (2 : ℝ) ^ (d + 1) - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hd : (acceptedRate d a : ℝ) = rate d α := by
    change (2 ^ (d + 1) - 1) * ((plantedRate d α).toNNReal : ℝ) = _
    rw [plantedRate, Real.coe_toNNReal _ (div_nonneg (rate_nonneg d hα) hp.le),
      mul_div_cancel₀ _ hp.ne']
  constructor
  · refine ball_convergence _ hα _ _ fun r g C hg ↦ ?_
    have he := tree_integral (represents_planted d) (acceptedRate d a) r
      (g := fun t ↦ g (asSigns (seeTree r t))) (C := C) (fun _ ↦ hg _)
    rw [hd] at he
    rw [he]
    simp only [see_planted]
    rfl
  refine ball_convergence _ hα _ _ fun r g C hg ↦ ?_
  have he := tree_integral (represents_planted d) (acceptedRate d a) r
    (g := fun t ↦ g (relabel (fun _ ↦ false) id (seeTree r t))) (C := C) (fun _ ↦ hg _)
  rw [hd] at he
  rw [he]
  simp only [see_planted_truth]
  rfl

theorem one_balls (d : ℕ) (a : ℝ≥0) :
    BallConvergence (one d) a (relabel (fun _ ↦ false) id) (oneMean d a) := by
  let D := ((d : ℝ≥0) + 1) * a
  refine ball_convergence _ a.coe_nonneg _ _ fun r g C hg ↦ ?_
  have he := tree_integral (represents_one d) D r
    (g := fun t ↦ g (relabel (fun _ ↦ false) id (seeTree r t))) (C := C) (fun _ ↦ hg _)
  rw [show (D : ℝ) = rate d a by simp [D, rate]] at he
  rw [he]
  simp only [see_one_truth, drawLaw, oneMean, PoissonTree.one, D]
  rw [integral_fun_snd (fun ω ↦ g (kind (treeBall (fun _ ↦ false)
    (fun j i ↦ decide (i = j)) ω r)))]
  rw [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Joint total variation at two distinct roots and convergence in probability of the
empirical average, with both fixed and Poisson clause counts. The observations are
arbitrary bounded functions on rooted isomorphism classes. The planted model admits
both the joint signed and the fixed-assignment truth-marked descriptions. -/
theorem marked_ball_limit (d : ℕ) (hα : 0 ≤ α) (a : ℝ≥0) :
    BallConvergence (ordinary d) α (relabel (fun _ ↦ false) Bool.not)
      (ordinaryMean d (rate d α).toNNReal) ∧
    BallConvergence (planted d) α asSigns (plantedMean d (plantedRate d α).toNNReal) ∧
    BallConvergence (planted d) α (relabel (fun _ ↦ false) id)
      (truthMean d (plantedRate d α).toNNReal) ∧
    BallConvergence (one d) a (relabel (fun _ ↦ false) id) (oneMean d a) :=
  ⟨ordinary_balls d hα, (planted_balls d hα).1, (planted_balls d hα).2, one_balls d a⟩

end

end

end Papers.arxiv_2611_05981.BallLimit
