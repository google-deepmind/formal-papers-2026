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

public import Papers.arxiv_2611_05981.BFSPair

/-!
# Cost of a two-copy matching update
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

open PairMatching

variable {n m k : ℕ} {F : Formula n m} {J : Finset (Fin m)}

/-- Even unused slots occupy at most two words each. -/
@[expose] def Compact (M : PairMatching F J) := ∀ i, (M.pairs i).card ≤ 2

theorem compact_augment {M : PairMatching F J} {j : Fin m}
    {N : PairMatching F (insert j J)} (he : M.augment j = some N) : Compact N := by
  have hd := double_eq M j
  rw [he, Option.map_some] at hd
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hd
  intro i
  rw [← hg, entries]
  exact card_image_le.trans (by simp)

theorem pairSetup_le {M : PairMatching F J} (hc : Compact M) :
    pairSetup M ≤ 56 * (m + 1) := by
  have h := sum_le_sum (s := univ) (fun i _ ↦ hc i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  unfold pairSetup
  omega

theorem pass_le (hw : ∀ j, (F j).vars.card ≤ k) {I : Finset (Copy m)}
    {f : Copy m → Fin n} (hi : Set.InjOn f ↑I) (a : Copy m) :
    (measured (neighbors F) I f (addresses m) a).2 ≤ 2 * factor k * (n + m + 1) := by
  have hb := measured_le (addresses_nodup m)
    (E := neighbors F) (fun i ↦ hw (ofLex i).1) (covered _) hi (mem_addresses a)
  rw [← Fintype.card_congr (toLex : Fin m × Bool ≃ Copy m),
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin] at hb
  rw [mul_comm 2, mul_assoc]
  exact hb.trans (Nat.mul_le_mul_left _ (by omega))

/-- Word operations per clause and variable for an attempted update. -/
@[expose] def pairFactor (k : ℕ) := 56 + 4 * factor k

theorem attempt_le (hw : ∀ j, (F j).vars.card ≤ k) {M : PairMatching F J} (hc : Compact M)
    (j : Fin m) : (attempt M j).2 ≤ pairFactor k * (n + m + 1) := by
  have hs := (pairSetup_le hc).trans (Nat.mul_le_mul_left 56
    (show m + 1 ≤ n + m + 1 by omega))
  change (double M j).2 ≤ _
  rw [pairFactor, add_mul, show 4 * factor k = 2 * factor k + 2 * factor k by omega, add_mul]
  unfold double
  split
  next hj =>
    split
    next hn =>
      have hb := pass_le hw (M.point_valid ⟨0, hn⟩).1 (toLex (j, false))
      dsimp only
      split
      · omega
      next g he =>
        rw [measured_eq (covered _) (M.point_valid _).1 (mem_addresses _)] at he
        have hi := (augmented (by simp [hj]) (M.point_valid _) he).1.1
        have ht := pass_le hw hi (toLex (j, true))
        omega
    · omega
  · omega

end

end

end Papers.arxiv_2611_05981.RepairBFS
