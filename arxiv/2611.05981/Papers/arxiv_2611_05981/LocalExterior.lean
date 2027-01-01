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

public import Papers.arxiv_2611_05981.LocalScalar

/-!
# The uniform root, solution and exterior in the finite formula
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {n k l d : ℕ} {C : ℝ}

/-- Fraction of assignments in T with the given bit true. Zero for empty T. -/
@[expose] def frequency (T : Finset (Assignment n)) (v : Fin n) :=
  (∑ x ∈ T, if x v then (1 : ℝ) else 0) / T.card

/-- The unconditioned marginal, zero on unsatisfiable instances. -/
@[expose] def priorBit (F : Instance n k) (v : Fin n) := frequency (models F) v

/-- The assignments agreeing with the sample on the observed coordinates. -/
@[expose] def compatible (F : Instance n k) (r : ℕ) (v : Fin n) (x : Assignment n) :=
  cell (models F) (see (GraphLaw.hidden F r v)) (see (GraphLaw.hidden F r v) x)

theorem compatible_iff (F : Instance n k) (r : ℕ) (v : Fin n) (x y : Assignment n) :
    y ∈ compatible F r v x ↔ y ∈ models F ∧ ∀ i ∉ GraphLaw.hidden F r v, y i = x i :=
  mem_cell.trans (and_congr_right fun _ ↦ see_eq _ _ _)

/-- Probability of a true root given the formula and the sampled exterior. -/
@[expose] def postBit (F : Instance n k) (r : ℕ) (v : Fin n) (x : Assignment n) :=
  frequency (compatible F r v x) v

/-- Average a marginal test over uniform solutions, giving zero when there are none. -/
@[expose] def solutionTest (F : Instance n k) (r : ℕ) (v : Fin n) (f : ℝ → ℝ → ℝ) :=
  (∑ x ∈ models F, f (priorBit F v) (postBit F r v x)) / (models F).card

theorem frequency_eq {T : Finset (Assignment n)} (ht : T.Nonempty) (v : Fin n) :
    frequency T v = marg (uniformSet T) v := by rw [marg_mean, uniform_E ht, frequency]

theorem concealed_one (F : Instance n (d + 1)) (r : ℕ) (I : Fin 1 → Fin n) :
    concealed F r 0 I = GraphLaw.hidden F r (I 0) := by
  ext i
  rw [concealed, GraphLaw.mem_region]
  simp [Fin.exists_fin_one, radii]

theorem view_read (F : Instance n (d + 1)) (r : ℕ) (I : Fin 1 → Fin n) (f : ℝ → ℝ → ℝ) :
    view F r 0 I (readBit f) = solutionTest F r (I 0) f := by
  rw [view, concealed_one, trial, solutionTest]
  refine congrArg (fun a : ℝ ↦ a / (models F).card) (sum_congr rfl fun x hx ↦ ?_)
  have hh : (compatible F r (I 0) x).Nonempty := ⟨x, mem_cell.mpr ⟨hx, rfl⟩⟩
  rw [readBit, marg_restrict, marg_restrict, priorBit, postBit, frequency_eq ⟨x, hx⟩,
    frequency_eq hh]
  rfl

theorem graph_read (d r : ℕ) (f : ℝ → ℝ → ℝ) (i : Index) :
    graph d r 0 (readBit f) i = rooted d i (fun F v ↦ solutionTest F r v f) := by
  simp only [graph, view_read, rooted, random]
  refine E_congr fun x _ ↦ ?_
  exact E_draw_at (fun _ : Fin 1 ↦ uniformIdx (positive d i.1)) 0
    (fun v ↦ solutionTest (Augmentation.bag x) r v f)

theorem solution_abs (F : Instance n (d + 1)) (r : ℕ) (v : Fin n) {f : ℝ → ℝ → ℝ}
    (hf : Controls C (readBit f)) : |solutionTest F r v f| ≤ C := by
  rw [← view_read F r (fun _ ↦ v)]
  exact view_abs _ _ _ _ hf

end

end

end Papers.arxiv_2611_05981.LocalLaw
