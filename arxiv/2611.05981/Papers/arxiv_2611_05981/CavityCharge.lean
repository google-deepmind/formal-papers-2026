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

public import Papers.arxiv_2611_05981.CavityAvoid

/-!
# An upper bound for the mean pinned error after root insertion
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {n d N M u : ℕ} {a : ℝ} {q : Fin n → ℝ}
    {S : Finset (Assignment (n + 1))} {T : Finset (Assignment n)}
    {v : Fin (n + 1)} {I : Fin (N * d) → Fin n} {s : Fin N → Signs d}

/-- A single term of the discrepancy on the enlarged instance. -/
@[expose] def siteError (v : Fin n) (b : ℝ) (p : CoreLaw.Dist (Assignment n)) :=
  hd (marg p v) b

/-- Error charged to the cavity for fixed child labels and literal signs. -/
@[expose] def cavityCost (a : ℝ) (q : Fin n → ℝ)
    (I : Fin (N * d) → Fin n) (s : Fin N → Signs d) (p : CoreLaw.Dist (Assignment n)) :=
  8 / a ^ N * defect I p + 8 * gapRatio p q I s

theorem cavityCost_nonneg (hd : 0 < d) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hq : ∀ i, Inside a (q i)) (p : CoreLaw.Dist (Assignment n)) :
    0 ≤ cavityCost a q I s p :=
  add_nonneg (mul_nonneg (div_nonneg (by norm_num) (pow_nonneg ha.1.le _)) (tv_nonneg _ _))
    (mul_nonneg (by norm_num) (gapRatio_mem hd ha hq p _ _).1)

theorem Extension.deleted (he : Extension S T v I s) (hS : S.Nonempty) : T.Nonempty := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨dropBit v x, ((he (x v) (dropBit v x)).mp (by rw [insert_drop]; exact hx)).1⟩

theorem Extension.charge (he : Extension S T v I s) (hS : S.Nonempty)
    (hd : 0 < d) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hq : ∀ i, Inside a (q i))
    (J : Fin u → Fin n) :
    E (uniformSet S) (fun x ↦ siteError v (posterior (matrix q I) s)
      (pin (uniformSet S) (project (v.succAbove ∘ J)) x)) ≤
      E (uniformSet T) (fun x ↦ cavityCost a q I s (pin (uniformSet T) (project J) x)) := by
  have hr : ∀ j i, Inside a (matrix q I j i) := fun _ _ ↦ hq _
  have ht := he.transfer hS (he.deleted hS) J (fun j i ↦ (hr j i).unit ha.1)
  have hl := normalizer_floor hd ha hr s
  have hh := pow_pos ha.1 N
  have hf : 0 < normalizer (matrix q I) s := (mul_pos (by norm_num) hh).trans_le hl
  apply le_of_mul_le_mul_left _ hf
  refine ht.trans ?_
  rw [← E_mul, ← E_mul]
  refine E_mono fun x _ ↦ ?_
  let y := pin (uniformSet T) (project J) x
  have hi : 16 ≤ normalizer (matrix q I) s * (8 / a ^ N) := by
    rw [← mul_div_assoc, le_div_iff₀ hh]
    linarith only [hl]
  unfold Ordinary.cavityCost gapRatio
  rw [mul_add (normalizer _ _), mul_left_comm (normalizer _ _) 8, mul_div_cancel₀ _ hf.ne']
  exact le_trans (by linarith only : 8 * (2 * defect I y +
    weightGap (children y I) (matrix q I) s) ≤
    16 * defect I y + 8 * weightGap (children y I) (matrix q I) s)
    (add_le_add (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hi (tv_nonneg _ _)) le_rfl)

theorem Extension.pinned_error (he : Extension S T v I s) (hS : S.Nonempty)
    (hd : 0 < d) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hq : ∀ i, Inside a (q i))
    (hn : 0 < n) (hM : 0 < M) :
    pinned (Nat.succ_pos n) hM (uniformSet S) (siteError v (posterior (matrix q I) s)) ≤
      pinned hn hM (uniformSet T) (cavityCost a q I s) + M * (2 / (n + 1)) := by
  have hu := posterior_bounds s (r := matrix q I) (fun _ _ ↦ (hq _).unit ha.1)
  unfold pinned afterPin
  rw [← E_const (uniformIdx hM) ((M : ℝ) * _), ← E_add]
  refine E_mono fun i _ ↦ ?_
  apply le_trans (sites_skip hn v _ (b := 2) ?_)
  · exact add_le_add (E_mono fun J _ ↦ he.charge hS hd ha hq J)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) (by positivity))
  exact fun _ ↦ ⟨E_nonneg fun _ _ ↦ hd_nonneg _ _, E_le fun _ _ ↦ hd_le (marg_mem _ _) hu⟩

end

end

end Papers.arxiv_2611_05981.Ordinary
