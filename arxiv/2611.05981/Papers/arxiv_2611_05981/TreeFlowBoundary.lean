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

public import Papers.arxiv_2611_05981.TreeFlowSample
import Mathlib.Tactic.FieldSimp

/-!
# The single-level estimate, including zero intensity
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

variable {d : ℕ} {S : Finset (Shape d)} {P : Params} {μ T : ℝ}

/-- With a pinned boundary, the two surviving tilted clouds have no
jumps. Their empty histories already give the one-level payoff. -/
theorem depth_one (P : Params) (hT : 0 ≤ P.T) :
    exp (-P.rate) / 2 ≤ P.predicted 0 0 := by
  have ht : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h : Measured P (P.output 0 0) := ((P.measured 0).scale ht).parent
  let x : Cloud Unit := ⟨0, Fin.elim0⟩
  let i : (P.output 0 0).law.Sample := (x, x)
  have he := h.pay_sum.le_tsum i (fun j _ ↦
    mul_nonneg (h.valid.reg.nonneg j) (payoff_unit _ _ (h.pos j)).1)
  rw [Params.predicted]
  refine le_trans ?_ (div_le_div_of_nonneg_right he P.S_pos.le)
  have hp := P.S_pos
  simp [i, x, Params.output, Params.marked, boundary, MarkedLaw.scale, MarkedLaw.parent,
    MarkedLaw.family, MarkedLaw.children, Params.step, Params.raw, update, Law.clip,
    difference, Law.scale, Law.intensity, Law.h, frozen, weight, shift, hT, payoff,
    Params.beta]
  field_simp
  norm_num

theorem root_zero (S : Finset (Shape d)) (hT : 0 ≤ T) :
    HasSum (fun x ↦ rootMass S 0 0 0 x * eval reward (rootMessage S T 0 x)) (1 / 2) := by
  let x : Root S 0 := ⟨0, Fin.elim0⟩
  have hx : rootMass S 0 0 0 x * eval reward (rootMessage S T 0 x) = 1 / 2 := by
    have hh : (∀ i, contribution S (keep (message S T 0)) (x.2 i) ≠ none) :=
      fun i ↦ Fin.elim0 i
    rw [rootMessage, combine]
    simp only [and_iff_right hh]
    norm_num [rootMass, row, weight, x, shift, hT, reward, eval, q]
  rw [← hx]
  apply hasSum_single
  rintro ⟨n, y⟩ hn
  cases n with
  | zero =>
    exact (hn (show (⟨0, y⟩ : Root S 0) = x from
      congrArg (Sigma.mk 0) (Subsingleton.elim y _))).elim
  | succ n =>
    simp [rootMass, weight, row]

end

end

end Papers.arxiv_2611_05981.TreeFlow
