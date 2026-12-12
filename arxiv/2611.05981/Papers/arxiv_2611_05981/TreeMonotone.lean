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

public import Papers.arxiv_2611_05981.OriginalRegularity
import all Papers.arxiv_2611_05981.HallRepair

/-!
# Monotonicity of local tree failure in Lemma 7.6

The smaller formula is the prefix of a draw of the larger size. Every root
satisfying the tree and degree tests in the larger draw still satisfies them in
the prefix. Averaging over the independent suffix gives the probability bound.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Spread

variable {n k m l D : ℕ} {η : ℝ}

/-- An injection of clause occurrences preserving scopes transports the local
tree condition from the larger formula to the smaller one. -/
theorem LocalTreeStructure.subformula {F : Formula n m} {G : Formula n l}
    (h : LocalTreeStructure G k D η) (e : Fin m ↪ Fin l)
    (he : ∀ i, (F i).vars = (G (e i)).vars) : LocalTreeStructure F k D η := by
  classical
  unfold LocalTreeStructure at h ⊢
  refine h.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, locallyTreeStructured_subformula e he (mem_filter.mp hv).2⟩

open scoped Classical in
/-- The failure probability of Definition 7.2(i) is nondecreasing in the
clause count, so the upper count in Lemma 7.6 suffices. -/
theorem tree_failure_mono (hkn : k ≤ n) (hml : m ≤ l) :
    (∑ d : FormulaDraw n k m with ¬LocalTreeStructure (drawFormula d) k D η, drawMass hkn d) ≤
      ∑ d : FormulaDraw n k l with ¬LocalTreeStructure (drawFormula d) k D η, drawMass hkn d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hml
  let fail {j : ℕ} (d : FormulaDraw n k j) : ℝ :=
    if LocalTreeStructure (drawFormula d) k D η then 0 else 1
  have heq {j : ℕ} (d : FormulaDraw n k j) :
      (if ¬LocalTreeStructure (drawFormula d) k D η then drawMass hkn d else 0) =
        drawMass hkn d * fail d := by
    simp [fail, mul_ite]
  simp only [sum_filter, heq]
  rw [← sum_drawMass_append (m := m) (l := r) hkn fail]
  refine sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ (drawMass_pos hkn d).le
  calc
    fail d = ∑ a : FormulaDraw n k r, drawMass hkn a * fail d := by
      rw [← sum_mul, sum_drawMass, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (drawMass_pos hkn a).le
      have hsub : LocalTreeStructure (drawFormula (Fin.append d a)) k D η →
          LocalTreeStructure (drawFormula d) k D η := by
        intro h
        exact h.subformula (Fin.castAddEmb r) (by simp [drawFormula])
      unfold fail
      by_cases ha : LocalTreeStructure (drawFormula (Fin.append d a)) k D η
      · rw [ite_eq_left ha, ite_eq_left (hsub ha)]
      · rw [ite_eq_right ha]
        split
        · exact zero_le_one
        · exact le_rfl

end

end Papers.arxiv_2611_05981
