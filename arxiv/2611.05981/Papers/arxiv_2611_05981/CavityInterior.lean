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

public import Papers.arxiv_2611_05981.CavityInsert
public import Papers.arxiv_2611_05981.OrdinaryTree

/-!
# Deterministic lower bounds for reference weights at bounded degree
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {n d N K t : ℕ} {a z : ℝ} {q : Fin N → Fin d → ℝ}

/-- Both bit probabilities have a common positive lower bound. -/
@[expose] def Inside (a z : ℝ) := a ≤ z ∧ a ≤ 1 - z

theorem Inside.interior (h : Inside a z) (ha : 0 < a) : z ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨ha.trans_le h.1, sub_pos.mp (ha.trans_le h.2)⟩

theorem Inside.unit (h : Inside a z) (ha : 0 < a) : z ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (h.interior ha)

theorem Inside.signed_le (h : Inside a z) (b : Bool) : signed z b ≤ 1 - a := by
  cases b <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> linarith only [h.1, h.2]

theorem weight_floor (hd : 0 < d) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hq : ∀ j i, Inside a (q j i)) (s : Fin N → Signs d) (b : Bool) :
    a ^ N ≤ weight b q s := by
  rw [show a ^ N = ∏ _j : Fin N, a by simp, weight]
  refine prod_le_prod₀ (fun _ _ ↦ ha.1.le) (fun j _ ↦ ?_)
  rw [factor]
  split
  · have hi := prod_le_at (fun i ↦ signed (q j i) ((s j).2 i))
      (fun i ↦ signed_mem ((hq j i).unit ha.1) _) ⟨0, hd⟩
    linarith only [hi.trans ((hq j _).signed_le _)]
  exact ha.2

theorem normalizer_floor (hd : 0 < d) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hq : ∀ j i, Inside a (q j i)) (s : Fin N → Signs d) :
    2 * a ^ N ≤ normalizer q s := by
  rw [two_mul]
  exact add_le_add (weight_floor hd ha hq _ _) (weight_floor hd ha hq _ _)

/-- Lower bound on both bit probabilities after `t` free steps with degree cutoff `K`. -/
@[expose] def floorAt (K : ℕ) : ℕ → ℝ
  | 0 => 1 / 2
  | t + 1 => floorAt K t ^ K / 2

theorem floorAt_mem (K t : ℕ) : floorAt K t ∈ Set.Ioc (0 : ℝ) 1 := by
  induction t with
  | zero => norm_num [floorAt]
  | succ t ih =>
    rw [floorAt]
    exact ⟨half_pos (pow_pos ih.1 _), by linarith only [pow_le_one₀ ih.1.le ih.2 (n := K)]⟩

theorem floorAt_half (K t : ℕ) : Inside (floorAt K t) (1 / 2) := by
  cases t with
  | zero => norm_num [Inside, floorAt]
  | succ t =>
    have h := floorAt_mem K t
    rw [Inside, floorAt]
    constructor <;> linarith only [pow_le_one₀ h.1.le h.2 (n := K)]

theorem inside_posterior (hd : 0 < d) (hN : N ≤ K)
    (hq : ∀ j i, Inside (floorAt K t) (q j i)) (s : Fin N → Signs d) :
    Inside (floorAt K (t + 1)) (posterior q s) := by
  have ha := floorAt_mem K t
  have he : 0 < normalizer q s :=
    (mul_pos (by norm_num) (pow_pos ha.1 _)).trans_le (normalizer_floor hd ha hq s)
  have hu (b : Bool) := (weight_mem b q s (fun j i ↦ (hq j i).unit ha.1)).2
  have hf : normalizer q s ≤ 2 := by
    rw [normalizer]
    linarith only [hu true, hu false]
  have hh (b : Bool) : floorAt K (t + 1) * normalizer q s ≤ weight b q s := by
    rw [floorAt]
    refine (mul_le_mul_of_nonneg_left hf (half_pos (pow_pos ha.1 K)).le).trans ?_
    rw [div_mul_cancel₀ _ two_ne_zero]
    exact (pow_le_pow_of_le_one ha.1.le ha.2 hN).trans (weight_floor hd ha hq s b)
  rw [Inside, posterior, ite_eq_right he.ne', le_div_iff₀ he, le_sub_comm,
    div_le_iff₀ he]
  refine ⟨hh true, ?_⟩
  have hh' := hh false
  rw [normalizer] at hh' ⊢
  linarith only [hh']

end

end

end Papers.arxiv_2611_05981.Ordinary
