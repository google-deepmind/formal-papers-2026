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

public import Papers.arxiv_2611_05981.LooseDegree
public import Papers.arxiv_2611_05981.LooseUnion
public import Papers.arxiv_2611_05981.RepairFull

/-!
# One set of solutions for both path conclusions
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

open Connectivity LocalRepair
open Filter

variable {k n m : ℕ} {d : FormulaDraw n k m} {x : Assignment n} {a : ℝ}

/-- A deterministic satisfying path reversing any prescribed coordinate. -/
@[expose] def Reverses (k b : ℕ) (F : Formula n m) (x : Assignment n) :=
  ∀ v, ∃ w, run k b F x v = some w ∧ (w.length : ℝ) ≤ 32 * log k ^ 5 * log n ∧
    ∃ y, SatisfyingPath F univ x y w ∧ y v ≠ x v

/-- A common set of solutions for the two algorithms of Theorem 1.3(a,b). -/
@[expose] def Joint (d : FormulaDraw n k m) :=
  (drawSolutions d).Nonempty ∧ ∃ A ⊆ drawSolutions d,
    (1 - 1 / (n : ℝ)) * (drawSolutions d).card ≤ A.card ∧
      ∀ x ∈ A, Reverses k (cutoff k) (drawFormula d) x ∧
        LocalPaths (drawFormula d) k (repairScale k) x

theorem reverses (hk : Scale k) (hn : Budget n k) (hd : Low (drawFormula d) (cap n))
    (hx : x ∈ drawSolutions d) (he : ¬excluded d x) :
    Reverses k (cutoff k) (drawFormula d) x := by
  intro v
  have h : Good k (drawFormula d) x v (rounds n k) :=
    ⟨hk, fun c ↦ (mem_powersetCard.mp (d c).1.property).2, hn.size,
      fun hu ↦ he (Or.inl hu), fun hb ↦ he (Or.inr ⟨v, hb⟩)⟩
  exact h.reversal hd (mem_solutions.mp hx)

open scoped Classical in
/-- The fraction of solutions excluded by the exploration estimates. -/
@[expose] def fraction (d : FormulaDraw n k m) :=
  ((drawSolutions d).filter (excluded d)).card / ((drawSolutions d).card : ℝ)

theorem fraction_nonneg (d : FormulaDraw n k m) : 0 ≤ fraction d := by
  unfold fraction
  positivity

theorem joint_of_fraction (hk : Scale k) (hn : Budget n k)
    (ha : exp (-(repairScale k ^ 8 / 4) * n) ≤ 1 / (2 * (n : ℝ)))
    (hd : Low (drawFormula d) (cap n)) (hl : LocalTypical (repairScale k) d)
    (hf : fraction d ≤ 1 / (2 * (n : ℝ))) : Joint d := by
  classical
  let Z := drawSolutions d
  let E := Z.filter (excluded d)
  let B := Z.filter fun x ↦ ¬LocalPaths (drawFormula d) k (repairScale k) x
  have hz : 0 < (Z.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hl.1)
  have he : (E.card : ℝ) ≤ 1 / (2 * (n : ℝ)) * Z.card := (div_le_iff₀ hz).mp hf
  have hb : (B.card : ℝ) ≤ 1 / (2 * (n : ℝ)) * Z.card :=
    hl.2.trans (mul_le_mul_of_nonneg_right ha hz.le)
  refine ⟨hl.1, Z \ (E ∪ B), sdiff_subset, ?_, ?_⟩
  · have hc : Z.card ≤ (Z \ (E ∪ B)).card + (E.card + B.card) := by
      exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_union_le _ _) _)
    have hg := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at hg
    have hu : 1 / (n : ℝ) = 2 * (1 / (2 * (n : ℝ))) := by
      have := hn.pos
      field_simp
    rw [hu]
    change _ * (Z.card : ℝ) ≤ _
    linarith only [he, hb, hg]
  · intro y hy
    obtain ⟨hy, hy'⟩ := mem_sdiff.mp hy
    exact ⟨reverses hk hn hd hy (fun h ↦ hy' (mem_union_left _ (mem_filter.mpr ⟨hy, h⟩))),
      by_contra fun h ↦ hy' (mem_union_right _ (mem_filter.mpr ⟨hy, h⟩))⟩

end

end

end Papers.arxiv_2611_05981.Looseness
