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

public import Papers.arxiv_2611_05981.TreeFlowTape

/-!
# Averaging the free-size payoff over a fixed tree
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

variable {d r : ℕ} {S : Finset (Shape d)} {θ μ : ℝ}

/-- Free-size payoff as a deterministic function of a tree and a tape. -/
@[expose] def onTape (k : ℕ) (w : Plain S r) (b : Tape w) :=
  eval reward (rootMessage S (radius k) r (attach w b))

/-- The expected free-size payoff conditional on the ordered tree. -/
@[expose] def average (k : ℕ) (θ : ℝ) (w : Plain S r) :=
  ∑ b : Tape w, tapeMass θ b * onTape k w b

theorem onTape_unit (k : ℕ) (w : Plain S r) (b : Tape w) :
    onTape k w b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold onTape
  cases rootMessage S (radius k) r (attach w b) with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some z => exact reward_unit z

theorem average_unit (ht : θ ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (w : Plain S r) :
    average k θ w ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact sum_nonneg fun _ _ ↦ mul_nonneg (tape_nonneg ht _) (onTape_unit _ _ _).1
  · exact (sum_le_sum fun b _ ↦ mul_le_of_le_one_right (tape_nonneg ht b)
      (onTape_unit k w b).2).trans_eq (tape_total θ w)

theorem root_total (S : Finset (Shape d)) (hu : 0 ≤ μ) (ht : θ ∈ Set.Icc (0 : ℝ) 1)
    (r : ℕ) : HasSum (rootMass S μ θ r) 1 :=
  weight_total (row_nonneg (fun _ ↦ mul_nonneg (bit_nonneg ht _) (mass_nonneg S hu r _)) S hu)
    (row_sum (retained_sum (mass_sum S hu r) θ) S μ).summable

theorem root_nonneg (S : Finset (Shape d)) (hu : 0 ≤ μ) (ht : θ ∈ Set.Icc (0 : ℝ) 1)
    (r : ℕ) (x : Root S r) : 0 ≤ rootMass S μ θ r x :=
  weight_nonneg (row_nonneg (fun _ ↦ mul_nonneg (bit_nonneg ht _) (mass_nonneg S hu r _)) S hu) x

theorem average_sum (S : Finset (Shape d)) (hu : 0 ≤ μ) (ht : θ ∈ Set.Icc (0 : ℝ) 1)
    (k r : ℕ) : HasSum (fun x : Plain S r ↦ mass S μ (r + 1) x * average k θ x)
      (mean S k μ θ r) := by
  let g (x : Root S r) := rootMass S μ θ r x * eval reward (rootMessage S (radius k) r x)
  have hg : Summable g := (probe_eval probe_reward).weighted_sum (root_nonneg S hu ht r)
    (root_total S hu ht r).summable _
  have ha : HasSum (fun z ↦ g (attachEquiv S r z)) (mean S k μ θ r) :=
    (attachEquiv S r).hasSum_iff.mpr hg.hasSum
  refine ha.sigma fun w ↦ ?_
  rw [average, mul_sum]
  refine (hasSum_fintype (fun b : Tape w ↦ mass S μ (r + 1) w *
    (tapeMass θ b * onTape k w b))).congr_fun ?_
  intro b
  change rootMass S μ θ r (attach w b) * onTape k w b = _
  rw [attach_mass hu, mul_assoc]

end

end

end Papers.arxiv_2611_05981.TreeFlow
