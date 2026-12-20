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

public import Papers.arxiv_2611_05981.ReconstructionDraw

/-!
# Transfer through the exact floor-density sequence
-/

namespace Papers.arxiv_2611_05981.Reconstruction

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw LocalLaw

open Filter
open scoped Topology

open Augmentation

variable {d r n : ℕ} {α b C : ℝ} {f : ℝ → ℝ → ℝ}

/-- Express the original n as the number of sites in the shifted index used by the cavity
when n is at least the clause width. The number of clauses is unchanged. -/
@[expose] def indexAt (d : ℕ) (α : ℝ) (n : ℕ) : Index := (n - (d + 1), ⌊α * n⌋₊)

theorem index_limit (d : ℕ) (hα : 0 ≤ α) : Tendsto (indexAt d α) atTop (density α) :=
  (density_fewer α (d + 1) 0).comp (floor_density hα)

theorem expectation_root (hn : d + 1 ≤ n) (α : ℝ) (r : ℕ) (f : ℝ → ℝ → ℝ) :
    expectation (d + 1) α r f n =
      rooted d (indexAt d α n) fun F v ↦ solutionTest F r v f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [expectation, dite_eq_left ⟨hn, by omega⟩, indexAt, Nat.add_sub_cancel_left]
  rfl

theorem upper (h : Regime d α) (hf : Regular (readBit f))
    (hv : ∀ᶠ j in treeFilter, (model h r j).test f ≤ b) :
    UpperLimit atTop (expectation (d + 1) α r f) b := by
  have hu := (approximation_upper (root_comparison h r f hf) hv).comp (index_limit d h.nonneg)
  exact hu.of_le ((eventually_ge_atTop (d + 1)).mono fun n hn ↦
    (expectation_root hn α r f).le)

theorem radius_upper (h : Regime d α)
    (hv : ∀ᶠ j in treeFilter, (model h r j).test shiftSize ≤ b) :
    atRadius (d + 1) α r ≤ b :=
  (upper h ⟨_, shift_control⟩ hv).limsup_le fun n ↦ (shift_unit d α r n).1

theorem radius_lower (h : Regime d α)
    (hv : ∀ᶠ j in treeFilter, b ≤ (model h r j).test shiftSize) :
    b ≤ atRadius (d + 1) α r := by
  have hu := approximation_lower (root_comparison h r shiftSize ⟨_, shift_control⟩) hv
  refine le_limsup_of_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun n ↦ (shift_unit d α r n).2)) ?_
  intro c hc
  by_contra! hcb
  obtain ⟨n, hn, h₁, h₂⟩ := ((eventually_ge_atTop (d + 1)).and
    (hc.and ((index_limit d h.nonneg).eventually (hu c hcb)))).exists
  rw [expectation_root hn] at h₁
  exact h₂.not_ge h₁

/-- Probability of an unsatisfiable formula in the original model. -/
@[expose] def unsat (k : ℕ) (α : ℝ) (n : ℕ) :=
  if h : k ≤ n then
    E (formulaLaw h ⌊α * n⌋₊) (fun y ↦ if (models (bag y)).Nonempty then (0 : ℝ) else 1)
  else 1

theorem unsat_nonneg (k : ℕ) (α : ℝ) (n : ℕ) : 0 ≤ unsat k α n := by
  unfold unsat
  split
  · refine E_nonneg fun _ _ ↦ ?_
    split <;> norm_num
  exact zero_le_one

theorem unsat_le (hn : d + 1 ≤ n) (α L : ℝ) :
    unsat (d + 1) α n ≤ random d (indexAt d α n) (shortage L) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [unsat, dite_eq_left hn, indexAt, Nat.add_sub_cancel_left, random]
  refine E_mono fun y _ ↦ ?_
  split
  · exact shortage_nonneg _ _
  next hx => exact le_of_eq (ite_eq_right (fun h ↦ hx (Abundant.nonempty h))).symm

theorem sat_limit (h : Regime d α) : Tendsto (unsat (d + 1) α) atTop (𝓝 0) := by
  have hu := UpperLimit.of_tendsto (h.many.comp (index_limit d h.nonneg))
  exact (hu.of_le ((eventually_ge_atTop (d + 1)).mono fun _ hn ↦
    unsat_le hn _ _)).zero (unsat_nonneg _ _)

end

end

end Papers.arxiv_2611_05981.Reconstruction
