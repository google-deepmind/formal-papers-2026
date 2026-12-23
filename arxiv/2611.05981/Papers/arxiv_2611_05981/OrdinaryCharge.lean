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

public import Papers.arxiv_2611_05981.OrdinaryRegular

/-!
# Expected cost of changing one child in a clause
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {d : ℕ} {A : Type} {p q : A → ℝ} {a : ℝ}

/-- Product integrand for the change at position `i`, with other positions interpolated. -/
@[expose] def charge (p q : A → ℝ) (i j : Fin d) (x : A) :=
  if j = i then gap (1 - p x) (1 - q x)
  else hybrid (fun _ ↦ p x) (fun _ ↦ q x) i.val j ^ 2

theorem charge_nonneg (p q : A → ℝ) (i j : Fin d) (x : A) : 0 ≤ charge p q i j x :=
  ite_nonneg (gap_nonneg _ _) (sq_nonneg _)

theorem charge_product (x : Fin d → A) (hp : ∀ z, p z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ z, q z ∈ Set.Icc (0 : ℝ) 1) :
    gap (1 - risk p x) (1 - risk q x) ≤
      d * ∑ i : Fin d, ∏ j, charge p q i j (x j) := by
  refine (gap_telescope (p ∘ x) (q ∘ x) (fun _ ↦ hp _) (fun _ ↦ hq _)).trans_eq ?_
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← prod_erase_mul _ (fun j ↦ charge p q i j (x j)) (mem_univ i)]
  congr 1
  · exact prod_congr rfl fun j hj ↦ by simp [charge, ne_of_mem_erase hj, hybrid]
  simp [charge]

variable [Fintype A] {μ : CoreLaw.Dist A}

theorem Regular.charge (h : Regular μ p q a) (hd : 2 ≤ d) (i : Fin d) :
    E (iid μ d) (fun x ↦ invFactor q x * ∏ j, Ordinary.charge p q i j (x j)) ≤
      4 * (a ^ (d - 2) * E μ (fun z ↦ Ordinary.hd (p z) (q z))) := by
  obtain ⟨k, hk, hki⟩ := exists_mem_ne (s := univ) (by simpa using (show 1 < d from hd)) i
  have ha : 0 ≤ a := le_trans (by norm_num) h.lower
  have hk' (x : A) : Ordinary.charge p q i k x ≤ 1 := by
    simp only [Ordinary.charge, hki, ↓reduceIte, hybrid]
    split
    · exact pow_le_one₀ (h.left x).1 (h.left x).2
    · exact pow_le_one₀ (h.unit x).1 (h.unit x).2
  apply (omit_bound h.right h.envelope _ (charge_nonneg _ _ i) k hk').trans
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hi : i ∈ univ.erase k := mem_erase.mpr ⟨hki.symm, mem_univ _⟩
  rw [← prod_erase_mul _ _ hi]
  refine mul_le_mul ?_ ?_ (E_nonneg fun _ _ ↦ charge_nonneg _ _ _ _ _) (by positivity)
  · have hc : ((univ.erase k).erase i).card = d - 2 := by
      rw [card_erase_of_mem hi, card_erase_of_mem hk, card_univ, Fintype.card_fin]
      omega
    rw [← hc, ← prod_const]
    apply prod_le_prod₀ (fun j _ ↦ E_nonneg fun _ _ ↦ charge_nonneg _ _ _ _ _)
    intro j hj
    simpa only [Ordinary.charge, ne_of_mem_erase hj, ↓reduceIte] using h.mixed i j
  exact E_mono fun x _ ↦ by
    simp only [Ordinary.charge, ↓reduceIte, Ordinary.hd]
    exact le_add_of_nonneg_left (gap_nonneg _ _)

/-- The clause estimate uses one of the other children to bound the reciprocal. -/
theorem Regular.clause (h : Regular μ p q a) (h₂ : 2 ≤ d) :
    E (iid μ d) (fun x ↦ invFactor q x * gap (1 - risk p x) (1 - risk q x)) ≤
      4 * d ^ 2 * a ^ (d - 2) * E μ (fun z ↦ hd (p z) (q z)) := by
  let f := fun i : Fin d ↦ fun x : Fin d → A ↦
    invFactor q x * ∏ j, Ordinary.charge p q i j (x j)
  calc
    _ ≤ E (iid μ d) (fun x ↦ d * ∑ i, f i x) := by
      refine E_mono fun x _ ↦ ?_
      unfold f
      rw [← mul_sum, mul_left_comm (d : ℝ)]
      exact mul_le_mul_of_nonneg_left (charge_product x h.left h.unit)
        (inv_nonneg.mpr (sub_nonneg.mpr (risk_lt (by omega : 0 < d) x h.right).le))
    _ ≤ _ := by
      rw [E_mul, E_sum _ _ f]
      apply le_trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ ↦ h.charge h₂ i) (Nat.cast_nonneg d))
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)

end

end

end Papers.arxiv_2611_05981.Ordinary
