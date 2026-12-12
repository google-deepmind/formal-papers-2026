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

public import Papers.arxiv_2611_05981.RepairBudget
public import Papers.arxiv_2611_05981.RepairGrowProof
public import Papers.arxiv_2611_05981.RepairOrder

/-!
# Algorithm 3 with bounded tree growth and shortest augmenting paths
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

variable {b D : ℕ} {ρ η : ℝ}

/-- Integer search budget. The executable algorithm takes this value as input. -/
@[expose] noncomputable def cutoff (k : ℕ) := ⌊Real.log k ^ 6⌋₊

theorem cutoff_spec (k a : ℕ) : a ≤ cutoff k ↔ (a : ℝ) ≤ Real.log k ^ 6 :=
  Nat.le_floor_iff (by positivity)

/-- Grow candidates at the first unprocessed forcing occurrence until the size limit. -/
@[expose] def search (b : ℕ) : Search F I x := fun s j ↦ growTree s b j

theorem searches (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6) :
    Searches k (search (F := F) (I := I) (x := x) b) :=
  ⟨fun _ _ _ h ↦ growTree_spec hb h, fun _ _ h ↦ growTree_exists hb h⟩

/-- Sort once, then run the bounded repair loop on the permuted occurrences. -/
@[expose] def repair (b : ℕ) (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (W : Finset (Fin n)) : Option (Finset (Fin n) × Assignment n) :=
  let e := reindex F I x
  run (F := F ∘ e) (I := reorder e I) (x := x) (search b) W

/-- Lemma 7.4, deterministic correctness of a successful call. -/
theorem repair_correct (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6)
    (hx : Satisfies F I x) {U : Finset (Fin n)} {y : Assignment n}
    (hr : repair b F I x W = some (U, y)) : IsRepair F I x W U y := by
  unfold repair at hr
  dsimp only at hr
  rw [reorder_eq] at hr
  exact isRepair_reindex (reindex F I x) (run_correct (searches hb)
    ((satisfies_reindex (reindex F I x)).mpr hx) hr)

/-- Lemma 7.12, including the sorting and both finite searches of Algorithm 3. -/
theorem repair_good (hb : SizeBounds n k ρ) (hx : Satisfies F I x)
    (hwidth : ∀ j, (F j).vars.card = k) (hg : FormulaRegular F k D ρ η)
    (hs : SmallSets F I x k ρ) (he : ((exceptional F I x).card : ℝ) ≤ ρ ^ 4 * n)
    (hw : 2 * (W.card : ℝ) ≤ ρ ^ 2 * n) :
    ∃ U y, repair (cutoff k) F I x W = some (U, y) ∧ IsGoodRepair F I x W U y ρ := by
  let e := reindex F I x
  obtain ⟨U, y, hr, ht⟩ := run_good (searches (cutoff_spec k)) hb
    ((satisfies_reindex e).mpr hx) (fun j ↦ hwidth (e j)) (formulaRegular_reindex e hg)
    (hs.reindex e) (by rw [exceptional_reindex]; exact he) hw
  refine ⟨U, y, ?_, isGoodRepair_of_size (isRepair_reindex e ht.isRepair)
    hb.hp hb.hr ht.size⟩
  unfold repair
  dsimp only
  rw [reorder_eq]
  exact hr

end

end

end Papers.arxiv_2611_05981.LocalRepair
