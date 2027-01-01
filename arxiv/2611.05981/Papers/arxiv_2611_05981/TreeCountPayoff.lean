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

public import Papers.arxiv_2611_05981.TreeCountCell

/-!
# The root flip normalized by the actual Hamming distance
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {S : Finset (Shape d)} {θ : ℝ}

/-- Root flow after a fixed realization of the retention bits. -/
@[expose] def fixedFlow (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (k L : ℕ)
    (x b : Assignment n) : ℝ :=
  ∑ y, if x o ≠ y o then
    heat F I (initial F I o L b) (rules F I o k L) x y / (hammingDist x y : ℝ) else 0

/-- Expected root flow for Algorithm 1 on a formula. -/
@[expose] def rootFlow (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (k L : ℕ)
    (θ : ℝ) (x : Assignment n) : ℝ :=
  ∑ y, if x o ≠ y o then update F I o k L θ x y / (hammingDist x y : ℝ) else 0

theorem fixedFlow_nonneg : 0 ≤ fixedFlow F I o k L x b :=
  sum_nonneg fun _ _ ↦ ite_nonneg (div_nonneg heat_nonneg (by positivity)) le_rfl

theorem rootFlow_eq (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (k L : ℕ)
    (θ : ℝ) (x : Assignment n) :
    rootFlow F I o k L θ x = ∑ b, coinMass (layer F I o 1) θ b * fixedFlow F I o k L x b := by
  simp only [fixedFlow, mul_sum]
  rw [sum_comm, rootFlow]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases h : x o ≠ y o
  · simp only [ite_eq_left h, update, sum_div, mul_div_assoc]
  simp [h]

theorem free_distance (h : y ∈ cell F I (initial F I o L b) (rules F I o k L) x) :
    hammingDist x y ≤ (near F I o (L + 1) \ revealed F I o k L x b).card := by
  rw [← card_delta, root_free]
  exact card_le_card fun i hi ↦ mem_compl.mpr fun he ↦
    mem_delta.mp hi ((mem_cell.mp h).2 i he)

theorem RootMatch.payoff {w₀ : Root S L} (h : RootMatch F I o x b w₀)
    (ha : ForestAt F I o (L + 1)) (hx : Satisfies F I x) (k : ℕ) :
    eval reward (rootMessage S (radius k) L w₀) ≤ fixedFlow F I o k L x b := by
  have hr := h.records ha hx k
  cases hm : rootMessage S (radius k) L w₀ with
  | none => exact fixedFlow_nonneg
  | some z =>
    rw [hm, Records] at hr
    obtain ⟨_, hs, hp⟩ := hr
    have he := heat_flip_root hx o k L b
    rw [hp, ite_eq_right (by simp : x o ≠ (!x o))] at he
    rw [eval, reward, ← he, sum_div, fixedFlow]
    refine sum_le_sum fun y _ ↦ ?_
    split
    · rename_i hne
      by_cases hy : y ∈ cell F I (initial F I o L b) (rules F I o k L) x
      · have hd : 0 < hammingDist x y := by
          rw [← card_delta]
          exact card_pos.mpr ⟨o, mem_delta.mpr hne⟩
        have hle := (free_distance hy).trans_eq hs
        exact div_le_div_of_nonneg_left heat_nonneg (Nat.cast_pos.mpr hd)
          (Nat.cast_le.mpr hle)
      · simp [heat, hy]
    · simp

end

end

end Papers.arxiv_2611_05981.Reveal
