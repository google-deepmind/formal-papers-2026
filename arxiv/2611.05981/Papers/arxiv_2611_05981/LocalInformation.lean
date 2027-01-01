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

public import Papers.arxiv_2611_05981.LocalExterior

/-!
# Less information gives smaller expected absolute change
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {n k : ℕ}

theorem frequency_sum (T : Finset (Assignment n)) (v : Fin n) :
    (∑ _x ∈ T, frequency T v) = ∑ x ∈ T, if x v then (1 : ℝ) else 0 := by
  by_cases ht : T.Nonempty
  · have hc : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr ht
    rw [sum_const, nsmul_eq_mul, frequency, mul_div_cancel₀ _ hc.ne']
  simp [not_nonempty_iff_eq_empty.mp ht]

theorem cell_partition {A : Type} [Fintype A] (T : Finset (Assignment n))
    (e : Assignment n → A) (g : Assignment n → ℝ) :
    (∑ x ∈ T, g x) = ∑ a, ∑ x ∈ cell T e a, g x := by
  classical
  exact (sum_fiberwise T e g).symm

theorem cell_mean (T : Finset (Assignment n)) (e : Assignment n → Assignment n) (v : Fin n) :
    (∑ x ∈ T, frequency (cell T e (e x)) v) = ∑ _x ∈ T, frequency T v := by
  rw [frequency_sum, cell_partition T e, cell_partition T e (fun x ↦ if x v then 1 else 0)]
  refine sum_congr rfl fun a _ ↦ ?_
  refine Eq.trans ?_ (frequency_sum (cell T e a) v)
  exact sum_congr rfl fun x hx ↦ by rw [(mem_cell.mp hx).2]

theorem refine_gain (T : Finset (Assignment n)) (v : Fin n) (p : ℝ)
    (e : Assignment n → Assignment n) :
    (∑ _x ∈ T, shiftSize p (frequency T v)) ≤
      ∑ x ∈ T, shiftSize p (frequency (cell T e (e x)) v) := by
  unfold shiftSize
  refine le_trans ?_ (abs_sum_le_sum_abs _ T)
  rw [sum_sub_distrib, cell_mean, ← sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, abs_mul, Nat.abs_cast]

theorem finer_cell (T : Finset (Assignment n)) {U V : Finset (Fin n)} (h : U ⊆ V)
    {x a : Assignment n} (hx : see V x = a) :
    cell (cell T (see V) a) (see U) (see U x) = cell T (see U) (see U x) := by
  ext y
  simp only [mem_cell]
  exact ⟨fun h' ↦ ⟨h'.1.1, h'.2⟩, fun h' ↦ ⟨⟨h'.1, Eq.trans
    ((see_eq _ _ _).mpr fun i hi ↦ (see_eq _ _ _).mp h'.2 i (mt (@h i) hi)) hx⟩, h'.2⟩⟩

theorem shift_antitone (F : Instance n k) (v : Fin n) {r s : ℕ} (hrs : r ≤ s) :
    solutionTest F s v shiftSize ≤ solutionTest F r v shiftSize := by
  let U := GraphLaw.hidden F r v
  let V := GraphLaw.hidden F s v
  have h : U ⊆ V := fun _ hi ↦ hidden_mono hi hrs
  unfold solutionTest
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [cell_partition (models F) (see V),
    cell_partition (models F) (see V) (fun x ↦ shiftSize (priorBit F v) (postBit F r v x))]
  refine sum_le_sum fun a _ ↦ ?_
  refine le_trans ?_ (le_trans (refine_gain (cell (models F) (see V) a) v (priorBit F v)
    (see U)) ?_)
  · refine le_of_eq (sum_congr rfl fun x hx ↦ ?_)
    change shiftSize _ (frequency (cell _ (see V) (see V x)) _) = _
    rw [(mem_cell.mp hx).2]
  refine le_of_eq (sum_congr rfl fun x hx ↦ ?_)
  rw [finer_cell _ h (mem_cell.mp hx).2]
  rfl

end

end

end Papers.arxiv_2611_05981.LocalLaw
