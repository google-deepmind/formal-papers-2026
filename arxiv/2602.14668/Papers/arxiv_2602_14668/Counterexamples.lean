/-
Copyright (c) 2026 Gefen Frosh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gefen Frosh
-/
module

public import Papers.arxiv_2602_14668.Defs
public import PaperLib.Optimization.GameTheory.FairDivision

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# IMMX Motivating Example (Section 1.1.1) and MacKenzie–Shrestha Counterexample (Appendix G)

Formalizes:
- Section 1.1.1 (`motivating_five_item_immx_example`): five-item additive 3-agent instance with
  an allocation that is IMMX yet neither EFX nor MMS (using shared `finWeightVal` from `Defs`).
- Appendix G, Claim G.1 (`claim_mackenzie_shrestha_no_mms`): the MacKenzie–Shrestha 8-good
  construction admits no MMS allocation under any rank-compatible cardinal valuation profile.
- Appendix G, Claim G.2 (`claim_mackenzie_shrestha_has_immx`): the MacKenzie–Shrestha construction
  admits an IMMX allocation for every rank-compatible cardinal valuation profile.
- Non-vacuity witnesses (`msRankVal`, `msRankVal_isRankCompatible`,
  `witness_mackenzie_shrestha_no_mms`, `witness_mackenzie_shrestha_has_immx`) proving joint
  satisfiability of `IsMSRankCompatible` unconditionally.

*(Appendix G, Claim G.3 for Akrami et al. 2026 is proved unconditionally from the exact published
8-good valuation profile in `AkramiCounterexample.lean`.)*
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

/-! ### Section 1.1.1: Five-item IMMX motivating example -/

section MotivatingExample

private def motW0 : Fin 5 → ℝ := ![100, 101, 2, 0, 0]
private def motW12 : Fin 5 → ℝ := ![10, 4, 4, 2, 2]

private noncomputable def motVals : Fin 3 → Set (Fin 5) → ℝ :=
  fun i ↦ if i = 0 then finWeightVal motW0 else finWeightVal motW12

private def motAlloc : Fin 3 → Set (Fin 5) :=
  tripleAlloc {0} {1, 2} {3, 4}

private lemma motAlloc_isAlloc : GameTheory.IsAllocationOn (Set.univ : Set (Fin 5)) motAlloc := by
  rw [motAlloc, isAllocationOn_tripleAlloc_iff]
  refine ⟨by ext x; fin_cases x <;> decide, ?_, ?_, ?_⟩ <;>
    (rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all)

private lemma mot_eval_w0 (S : Set (Fin 5)) :
    open scoped Classical in
    motVals 0 S =
      (if (0 : Fin 5) ∈ S then 100 else 0) + (if (1 : Fin 5) ∈ S then 101 else 0) +
      (if (2 : Fin 5) ∈ S then 2 else 0) := by
  classical
  simp only [motVals, ↓reduceIte, finWeightVal_eq_sum, Fin.sum_univ_five, motW0,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_self, add_zero]

private lemma mot_eval_w12 (i : Fin 3) (hi : i ≠ 0) (S : Set (Fin 5)) :
    open scoped Classical in
    motVals i S =
      (if (0 : Fin 5) ∈ S then 10 else 0) + (if (1 : Fin 5) ∈ S then 4 else 0) +
      (if (2 : Fin 5) ∈ S then 4 else 0) + (if (3 : Fin 5) ∈ S then 2 else 0) +
      (if (4 : Fin 5) ∈ S then 2 else 0) := by
  classical
  simp only [motVals, hi, ↓reduceIte, finWeightVal_eq_sum, Fin.sum_univ_five, motW12,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma motVals_immx : IsIMMX (Set.univ : Set (Fin 5)) 3 motVals motAlloc := by
  classical
  rw [isIMMX_iff]; intro i; fin_cases i
  · simp only [Fin.zero_eta]; left
    have hle : mmsVal Set.univ 3 (motVals 0) ≤ propShare Set.univ 3 (motVals 0) :=
      mmsVal_le_propShare Set.finite_univ 3 (finWeightVal_isAdditive motW0)
    have hprop : propShare Set.univ 3 (motVals 0) = 203 / 3 := by
      rw [propShare_def, mot_eval_w0]
      simp only [Set.mem_univ, ↓reduceIte]; norm_num
    have hA0 : motVals 0 (motAlloc 0) = 100 := by
      rw [mot_eval_w0]; simp only [motAlloc, tripleAlloc_zero, Set.mem_singleton_iff,
        Fin.reduceEq, ↓reduceIte]; norm_num
    linarith
  · simp only [Fin.mk_one]; right
    rw [isEFXSatisfied_iff]; intro k hk; rw [efxDominates_iff]; intro g hg
    fin_cases k
    · simp only [Fin.zero_eta, motAlloc, tripleAlloc_zero, Set.mem_singleton_iff] at hg ⊢
      subst hg
      rw [mot_eval_w12 1 (by decide), mot_eval_w12 1 (by decide)]
      simp only [tripleAlloc_one, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_insert_iff, Fin.reduceEq, not_true_eq_false, and_false, or_false,
        or_true, ↓reduceIte]
      norm_num
    · exact (hk rfl).elim
    · simp only [Fin.reduceFinMk, motAlloc, tripleAlloc_two, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hg ⊢
      rcases hg with rfl | rfl <;>
        (rw [mot_eval_w12 1 (by decide), mot_eval_w12 1 (by decide)]
         simp only [tripleAlloc_one, Set.mem_sdiff, Set.mem_insert_iff,
           Set.mem_singleton_iff, Fin.reduceEq, not_true_eq_false, not_false_eq_true,
           and_true, and_false, or_false, or_true, ↓reduceIte]
         norm_num)
  · simp only [Fin.reduceFinMk]; right
    rw [isEFXSatisfied_iff]; intro k hk; rw [efxDominates_iff]; intro g hg
    fin_cases k
    · simp only [Fin.zero_eta, motAlloc, tripleAlloc_zero, Set.mem_singleton_iff] at hg ⊢
      subst hg
      rw [mot_eval_w12 2 (by decide), mot_eval_w12 2 (by decide)]
      simp only [tripleAlloc_two, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_insert_iff, Fin.reduceEq, not_true_eq_false, and_false, or_false,
        or_true, ↓reduceIte]
      norm_num
    · simp only [Fin.mk_one, motAlloc, tripleAlloc_one, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hg ⊢
      rcases hg with rfl | rfl <;>
        (rw [mot_eval_w12 2 (by decide), mot_eval_w12 2 (by decide)]
         simp only [tripleAlloc_two, Set.mem_sdiff, Set.mem_insert_iff,
           Set.mem_singleton_iff, Fin.reduceEq, not_true_eq_false, not_false_eq_true,
           and_true, and_false, or_false, or_true, ↓reduceIte]
         norm_num)
    · exact (hk rfl).elim

private lemma motVals_not_mms : ¬ GameTheory.IsMMS (allocs (Fin 3) Set.univ) motVals motAlloc := by
  intro hmms
  have h2 : mmsVal Set.univ 3 (motVals 2) ≤ motVals 2 (motAlloc 2) := by
    rw [mmsVal_def]; exact (GameTheory.isMMS_iff.mp hmms) 2
  have hW : GameTheory.IsAllocationOn (Set.univ : Set (Fin 5))
      (tripleAlloc {0} {1, 3} {2, 4}) := by
    rw [isAllocationOn_tripleAlloc_iff]
    refine ⟨by ext x; fin_cases x <;> decide, ?_, ?_, ?_⟩ <;>
      (rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all)
  have hm6 : (6 : ℝ) ≤ mmsVal Set.univ 3 (motVals 2) := by
    refine le_trans ?_ (bundleMin_le_mmsVal Set.finite_univ hW)
    rw [bundleMin_tripleAlloc, mot_eval_w12 2 (by decide), mot_eval_w12 2 (by decide),
      mot_eval_w12 2 (by decide)]
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff, Fin.reduceEq, or_false,
      or_true, ↓reduceIte]
    norm_num
  have hA2 : motVals 2 (motAlloc 2) = 4 := by
    rw [mot_eval_w12 2 (by decide)]
    simp only [motAlloc, tripleAlloc_two, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq,
      or_false, or_true, ↓reduceIte]
    norm_num
  linarith

/-- Section 1.1.1: There exists a 3-agent, 5-good additive instance and an allocation that is
`IMMX`, yet neither `EFX` nor `MMS`. -/
theorem motivating_five_item_immx_example :
    ∃ (v : Fin 3 → Set (Fin 5) → ℝ) (A : Fin 3 → Set (Fin 5)),
      (∀ i, GameTheory.IsAdditiveOn Set.univ (v i) ∧ GameTheory.IsNonnegOn Set.univ (v i)) ∧
      GameTheory.IsAllocationOn Set.univ A ∧
      IsIMMX Set.univ 3 v A ∧
      ¬ IsEFX v A ∧
      ¬ GameTheory.IsMMS (allocs (Fin 3) Set.univ) v A := by
  refine ⟨motVals, motAlloc, ?_, motAlloc_isAlloc, motVals_immx, ?_, motVals_not_mms⟩
  · intro i; fin_cases i
    · exact ⟨finWeightVal_isAdditive motW0,
        finWeightVal_isNonneg fun g ↦ by fin_cases g <;> simp [motW0]⟩
    · exact ⟨finWeightVal_isAdditive motW12,
        finWeightVal_isNonneg fun g ↦ by fin_cases g <;> simp [motW12]⟩
    · exact ⟨finWeightVal_isAdditive motW12,
        finWeightVal_isNonneg fun g ↦ by fin_cases g <;> simp [motW12]⟩
  · intro hefx
    have h01 :=
      (efxDominates_iff.mp ((isEFXSatisfied_iff.mp ((isEFX_iff.mp hefx) 0)) 1 (by decide)))
      2 (by simp [motAlloc])
    have hval0 : motVals 0 (motAlloc 0) = 100 := by
      rw [mot_eval_w0]; simp only [motAlloc, tripleAlloc_zero, Set.mem_singleton_iff,
        Fin.reduceEq, ↓reduceIte]; norm_num
    have hval1 : motVals 0 (motAlloc 1 \ {2}) = 101 := by
      rw [mot_eval_w0]; simp only [motAlloc, tripleAlloc_one, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_true,
        and_false, or_false, or_true, ↓reduceIte]; norm_num
    linarith

end MotivatingExample

/-! ### Appendix G: MacKenzie–Shrestha Submodular EFX Counterexample (Claims G.1 & G.2) -/

section MacKenzieShrestha

/-- Item types for the MacKenzie–Shrestha 8-good instance:
`A = {0, 3}`, `B = {1, 4}`, `C = {2, 5}`, `x = 6`, `y = 7`. -/
def msType (g : Fin 8) : Fin 5 :=
  if g = 0 ∨ g = 3 then 0
  else if g = 1 ∨ g = 4 then 1
  else if g = 2 ∨ g = 5 then 2
  else if g = 6 then 3
  else 4

/-- Table 2 (`tab:ms-pairs`): Rank `r_0` of two-item sets by item types. -/
def msPairTypeRank (t1 t2 : Fin 5) : ℕ :=
  match t1.1, t2.1 with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 4 | 0, 4 => 6
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 5 | 1, 3 => 1 | 1, 4 => 3
  | 2, 0 => 2 | 2, 1 => 5 | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 3
  | 3, 0 => 4 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1
  | 4, 0 => 6 | 4, 1 => 3 | 4, 2 => 3 | 4, 3 => 1 | 4, 4 => 1
  | _, _ => 0

/-- Whether a triple `S : Finset (Fin 8)` is exceptional (Table 3 / `tab:ms-triples`):
contains one good from `A ∪ {x}`, one from `B`, and one from `C`. -/
def msIsExceptionalTriple (S : Finset (Fin 8)) : Bool :=
  decide (S.card = 3 ∧
    (∃ a ∈ S, msType a = 0 ∨ msType a = 3) ∧
    (∃ b ∈ S, msType b = 1) ∧
    (∃ c ∈ S, msType c = 2))

/-- Maximum pair rank among distinct elements of `S`. -/
def msMaxPairRank (S : Finset (Fin 8)) : ℕ :=
  (S ×ˢ S).sup (fun p ↦ if p.1 ≠ p.2 then msPairTypeRank (msType p.1) (msType p.2) else 0)

/-- Agent 0's rank function `r_0 : Finset (Fin 8) → ℕ` (Appendix G). -/
def msRank0 (S : Finset (Fin 8)) : ℕ :=
  if S.card = 0 then 0
  else if S.card = 1 then 1
  else if ∃ T ∈ S.powerset, msIsExceptionalTriple T = true then 7
  else msMaxPairRank S

/-- Cyclic relabeling `σ = (0 1 2)(3 4 5)` on `Fin 8`. -/
def msSigma : Equiv.Perm (Fin 8) where
  toFun := fun g ↦
    match g.1 with
    | 0 => 1 | 1 => 2 | 2 => 0
    | 3 => 4 | 4 => 5 | 5 => 3
    | 6 => 6 | _ => 7
  invFun := fun g ↦
    match g.1 with
    | 0 => 2 | 1 => 0 | 2 => 1
    | 3 => 5 | 4 => 3 | 5 => 4
    | 6 => 6 | _ => 7
  left_inv := by intro g; fin_cases g <;> rfl
  right_inv := by intro g; fin_cases g <;> rfl

/-- Agent `i`'s rank function `r_i(S) = r_0(σ^i(S))`. -/
def msRank (i : Fin 3) (S : Finset (Fin 8)) : ℕ :=
  match i.1 with
  | 0 => msRank0 S
  | 1 => msRank0 (S.image msSigma)
  | _ => msRank0 (S.image (msSigma * msSigma))

/-- Cardinal valuation profile `(v_0, v_1, v_2)` compatible with the MacKenzie–Shrestha rank
ordering: `r_i(S) > r_i(T) → v_i(S) > v_i(T)`. -/
structure IsMSRankCompatible (v : Fin 3 → Set (Fin 8) → ℝ) : Prop where
  strict_mono : ∀ (i : Fin 3) (S T : Finset (Fin 8)),
    msRank i T < msRank i S → v i (T : Set (Fin 8)) < v i (S : Set (Fin 8))

/-- Concrete cardinal valuation profile realizing the MacKenzie–Shrestha rank ordering:
`msRankVal i S = (msRank i S.toFinset : ℝ)`. -/
noncomputable def msRankVal (i : Fin 3) (S : Set (Fin 8)) : ℝ :=
  open scoped Classical in
  (msRank i S.toFinset : ℝ)

/-- Non-vacuity of `IsMSRankCompatible`: `msRankVal` satisfies `IsMSRankCompatible`. -/
theorem msRankVal_isRankCompatible : IsMSRankCompatible msRankVal where
  strict_mono i S T hlt := by
    unfold msRankVal
    have hlt' : (msRank i T : ℝ) < (msRank i S : ℝ) := by exact_mod_cast hlt
    convert hlt' using 2 <;> exact congrArg (msRank i) (by ext x; simp)

private lemma msRank0_ge_six_imp (S : Finset (Fin 8)) (h : 6 ≤ msRank0 S) :
    ((7 ∈ S ∧ (0 ∈ S ∨ 3 ∈ S)) ∨
      (3 ≤ S.card ∧ (1 ∈ S ∨ 4 ∈ S) ∧ (2 ∈ S ∨ 5 ∈ S) ∧ (0 ∈ S ∨ 3 ∈ S ∨ 6 ∈ S))) := by
  unfold msRank0 at h
  split_ifs at h with h0 h1 hex
  · omega
  · omega
  · right
    rcases hex with ⟨T, hTS, hT⟩
    rw [Finset.mem_powerset] at hTS
    unfold msIsExceptionalTriple at hT
    simp only [decide_eq_true_eq] at hT
    rcases hT with ⟨hTcard, ⟨a, haT, ha⟩, ⟨b, hbT, hb⟩, ⟨c, hcT, hc⟩⟩
    refine ⟨hTcard ▸ Finset.card_le_card hTS, ?_, ?_, ?_⟩
    · have hbS := hTS hbT; fin_cases b <;> simp_all [msType]
    · have hcS := hTS hcT; fin_cases c <;> simp_all [msType]
    · have haS := hTS haT; fin_cases a <;> simp_all [msType]
  · left
    obtain ⟨p, hp, hge⟩ : ∃ p ∈ S ×ˢ S,
        6 ≤ (if p.1 ≠ p.2 then msPairTypeRank (msType p.1) (msType p.2) else 0) := by
      by_contra hall; push Not at hall
      have hle5 : msMaxPairRank S ≤ 5 :=
        Finset.sup_le fun p hp ↦ Nat.lt_succ_iff.mp (hall p hp)
      omega
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases p with ⟨u, w⟩
    fin_cases u <;> fin_cases w <;> simp_all [msType, msPairTypeRank]

private lemma msRank1_ge_six_imp (S : Finset (Fin 8)) (h : 6 ≤ msRank 1 S) :
    ((7 ∈ S ∧ (2 ∈ S ∨ 5 ∈ S)) ∨
      (3 ≤ S.card ∧ (0 ∈ S ∨ 3 ∈ S) ∧ (1 ∈ S ∨ 4 ∈ S) ∧ (2 ∈ S ∨ 5 ∈ S ∨ 6 ∈ S))) := by
  have h0 := msRank0_ge_six_imp (S.image msSigma) h
  have him : ∀ g : Fin 8, msSigma g ∈ S.image msSigma ↔ g ∈ S :=
    fun g ↦ msSigma.injective.mem_finset_image
  have hcard : (S.image msSigma).card = S.card :=
    Finset.card_image_of_injective S msSigma.injective
  have m0 : (0 : Fin 8) ∈ S.image msSigma ↔ 2 ∈ S := by rw [← him 2]; rfl
  have m1 : (1 : Fin 8) ∈ S.image msSigma ↔ 0 ∈ S := by rw [← him 0]; rfl
  have m2 : (2 : Fin 8) ∈ S.image msSigma ↔ 1 ∈ S := by rw [← him 1]; rfl
  have m3 : (3 : Fin 8) ∈ S.image msSigma ↔ 5 ∈ S := by rw [← him 5]; rfl
  have m4 : (4 : Fin 8) ∈ S.image msSigma ↔ 3 ∈ S := by rw [← him 3]; rfl
  have m5 : (5 : Fin 8) ∈ S.image msSigma ↔ 4 ∈ S := by rw [← him 4]; rfl
  have m6 : (6 : Fin 8) ∈ S.image msSigma ↔ 6 ∈ S := by rw [← him 6]; rfl
  have m7 : (7 : Fin 8) ∈ S.image msSigma ↔ 7 ∈ S := by rw [← him 7]; rfl
  simpa only [hcard, m0, m1, m2, m3, m4, m5, m6, m7] using h0

private lemma msRank2_ge_six_imp (S : Finset (Fin 8)) (h : 6 ≤ msRank 2 S) :
    ((7 ∈ S ∧ (1 ∈ S ∨ 4 ∈ S)) ∨
      (3 ≤ S.card ∧ (2 ∈ S ∨ 5 ∈ S) ∧ (0 ∈ S ∨ 3 ∈ S) ∧ (1 ∈ S ∨ 4 ∈ S ∨ 6 ∈ S))) := by
  have h0 := msRank0_ge_six_imp (S.image (msSigma * msSigma)) h
  have him : ∀ g : Fin 8, (msSigma * msSigma) g ∈ S.image (msSigma * msSigma) ↔ g ∈ S :=
    fun g ↦ (msSigma * msSigma).injective.mem_finset_image
  have hcard : (S.image (msSigma * msSigma)).card = S.card :=
    Finset.card_image_of_injective S (msSigma * msSigma).injective
  have m0 : (0 : Fin 8) ∈ S.image (msSigma * msSigma) ↔ 1 ∈ S := by rw [← him 1]; rfl
  have m1 : (1 : Fin 8) ∈ S.image (msSigma * msSigma) ↔ 2 ∈ S := by rw [← him 2]; rfl
  have m2 : (2 : Fin 8) ∈ S.image (msSigma * msSigma) ↔ 0 ∈ S := by rw [← him 0]; rfl
  have m3 : (3 : Fin 8) ∈ S.image (msSigma * msSigma) ↔ 4 ∈ S := by rw [← him 4]; rfl
  have m4 : (4 : Fin 8) ∈ S.image (msSigma * msSigma) ↔ 5 ∈ S := by rw [← him 5]; rfl
  have m5 : (5 : Fin 8) ∈ S.image (msSigma * msSigma) ↔ 3 ∈ S := by rw [← him 3]; rfl
  have m6 : (6 : Fin 8) ∈ S.image (msSigma * msSigma) ↔ 6 ∈ S := by rw [← him 6]; rfl
  have m7 : (7 : Fin 8) ∈ S.image (msSigma * msSigma) ↔ 7 ∈ S := by rw [← him 7]; rfl
  simpa only [hcard, m0, m1, m2, m3, m4, m5, m6, m7] using h0

private structure MSWitnessRanks (i : Fin 3) (A B C : Finset (Fin 8)) : Prop where
  rA : msRank i A = 6
  rB : msRank i B = 7
  rC : msRank i C = 7

private lemma ms_witness_ranks_0 : MSWitnessRanks 0 {0, 7} {1, 2, 6} {3, 4, 5} :=
  ⟨by decide, by decide, by decide⟩

private lemma ms_witness_ranks_0_alt : MSWitnessRanks 0 {3, 7} {1, 2, 6} {0, 4, 5} :=
  ⟨by decide, by decide, by decide⟩

private lemma ms_witness_ranks_1 : MSWitnessRanks 1 {2, 7} {0, 1, 6} {3, 4, 5} :=
  ⟨by decide, by decide, by decide⟩

private lemma ms_witness_ranks_2 : MSWitnessRanks 2 {1, 7} {0, 2, 6} {3, 4, 5} :=
  ⟨by decide, by decide, by decide⟩

private lemma ms_fin8_triple_alloc {A B C : Finset (Fin 8)}
    (hU : ∀ x : Fin 8, x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    GameTheory.IsAllocationOn (Set.univ : Set (Fin 8))
      (tripleAlloc (A : Set (Fin 8)) (B : Set (Fin 8)) (C : Set (Fin 8))) := by
  rw [isAllocationOn_tripleAlloc_iff]
  refine ⟨?_, Finset.disjoint_coe.mpr hAB, Finset.disjoint_coe.mpr hAC,
    Finset.disjoint_coe.mpr hBC⟩
  ext x; simp only [Set.mem_union, Finset.mem_coe, Set.mem_univ, iff_true]
  rcases hU x with h | h | h; exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]

private lemma ms_mms_imp_rank_ge_six {v : Fin 3 → Set (Fin 8) → ℝ}
    (hcomp : IsMSRankCompatible v) (i : Fin 3) (S : Finset (Fin 8))
    (hmms : mmsVal Set.univ 3 (v i) ≤ v i (S : Set (Fin 8))) : 6 ≤ msRank i S := by
  by_contra hlt; push Not at hlt
  have hbound : ∃ A B C : Finset (Fin 8),
      GameTheory.IsAllocationOn (Set.univ : Set (Fin 8))
        (tripleAlloc (A : Set _) (B : Set _) (C : Set _)) ∧ MSWitnessRanks i A B C := by
    fin_cases i
    · exact ⟨{0, 7}, {1, 2, 6}, {3, 4, 5},
        ms_fin8_triple_alloc (by decide) (by decide) (by decide) (by decide), ms_witness_ranks_0⟩
    · exact ⟨{2, 7}, {0, 1, 6}, {3, 4, 5},
        ms_fin8_triple_alloc (by decide) (by decide) (by decide) (by decide), ms_witness_ranks_1⟩
    · exact ⟨{1, 7}, {0, 2, 6}, {3, 4, 5},
        ms_fin8_triple_alloc (by decide) (by decide) (by decide) (by decide), ms_witness_ranks_2⟩
  rcases hbound with ⟨A, B, C, hW, hR⟩
  have hAB := hcomp.strict_mono i B A (by rw [hR.rA, hR.rB]; omega)
  have hAC := hcomp.strict_mono i C A (by rw [hR.rA, hR.rC]; omega)
  have hA_le_mms : v i (A : Set (Fin 8)) ≤ mmsVal Set.univ 3 (v i) :=
    (by rw [bundleMin_tripleAlloc]; exact le_min le_rfl (le_min (le_of_lt hAB) (le_of_lt hAC)) :
      v i (A : Set (Fin 8)) ≤ GameTheory.bundleMin _ (v i)).trans
        (bundleMin_le_mmsVal Set.finite_univ hW)
  have hS_lt_A := hcomp.strict_mono i A S (by rw [hR.rA]; omega)
  linarith

private lemma no_three_disjoint_hit {S0 S1 S2 : Finset (Fin 8)}
    (hd01 : Disjoint S0 S1) (hd02 : Disjoint S0 S2) (hd12 : Disjoint S1 S2) (a b : Fin 8)
    (h0 : a ∈ S0 ∨ b ∈ S0) (h1 : a ∈ S1 ∨ b ∈ S1) (h2 : a ∈ S2 ∨ b ∈ S2) : False := by
  rcases h0 with ha0 | hb0 <;> rcases h1 with ha1 | hb1 <;> rcases h2 with ha2 | hb2
  exacts [Finset.disjoint_left.mp hd01 ha0 ha1, Finset.disjoint_left.mp hd01 ha0 ha1,
    Finset.disjoint_left.mp hd02 ha0 ha2, Finset.disjoint_left.mp hd12 hb1 hb2,
    Finset.disjoint_left.mp hd12 ha1 ha2, Finset.disjoint_left.mp hd02 hb0 hb2,
    Finset.disjoint_left.mp hd01 hb0 hb1, Finset.disjoint_left.mp hd01 hb0 hb1]

/-- Claim G.1: The MacKenzie–Shrestha 8-good construction admits NO MMS allocation under any
rank-compatible cardinal valuation profile `(v_0, v_1, v_2)`. -/
theorem claim_mackenzie_shrestha_no_mms {v : Fin 3 → Set (Fin 8) → ℝ}
    (hcomp : IsMSRankCompatible v) :
    ¬ ∃ X : Fin 3 → Set (Fin 8),
      GameTheory.IsAllocationOn Set.univ X ∧
      ∀ i, mmsVal Set.univ 3 (v i) ≤ v i (X i) := by
  rintro ⟨X, hX, hmms⟩
  let S : Fin 3 → Finset (Fin 8) := fun i ↦ (hX.finite Set.finite_univ i).toFinset
  have hcoe : ∀ i, (S i : Set (Fin 8)) = X i := fun i ↦ Set.Finite.coe_toFinset _
  have h0 := msRank0_ge_six_imp (S 0) (ms_mms_imp_rank_ge_six hcomp 0 (S 0) (hcoe 0 ▸ hmms 0))
  have h1 := msRank1_ge_six_imp (S 1) (ms_mms_imp_rank_ge_six hcomp 1 (S 1) (hcoe 1 ▸ hmms 1))
  have h2 := msRank2_ge_six_imp (S 2) (ms_mms_imp_rank_ge_six hcomp 2 (S 2) (hcoe 2 ▸ hmms 2))
  have hd : ∀ a b : Fin 3, a ≠ b → Disjoint (S a) (S b) := fun a b hab ↦ by
    rw [← Finset.disjoint_coe, hcoe, hcoe]; exact hX.disjoint hab
  have hd01 := hd 0 1 (by decide); have hd02 := hd 0 2 (by decide); have hd12 := hd 1 2 (by decide)
  have hcard_sum : (S 0).card + (S 1).card + (S 2).card ≤ 8 := by
    have hle : (S 0 ∪ S 1 ∪ S 2).card ≤ (Finset.univ : Finset (Fin 8)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01, Finset.card_univ, Fintype.card_fin] at hle
  rcases h0 with ⟨h70, hA0⟩ | ⟨hc0, hB0, hC0, _⟩
  · rcases h1 with ⟨h71, _⟩ | ⟨_, hA1, _, _⟩
    · exact Finset.disjoint_left.mp hd01 h70 h71
    · rcases h2 with ⟨h72, _⟩ | ⟨_, _, hA2, _⟩
      · exact Finset.disjoint_left.mp hd02 h70 h72
      · exact no_three_disjoint_hit hd01 hd02 hd12 0 3 hA0 hA1 hA2
  · rcases h1 with ⟨h71, hC1⟩ | ⟨hc1, _, hB1, _⟩
    · rcases h2 with ⟨h72, _⟩ | ⟨_, hC2, _, _⟩
      · exact Finset.disjoint_left.mp hd12 h71 h72
      · exact no_three_disjoint_hit hd01 hd02 hd12 2 5 hC0 hC1 hC2
    · rcases h2 with ⟨h72, hB2⟩ | ⟨hc2, _, _, _⟩
      · exact no_three_disjoint_hit hd01 hd02 hd12 1 4 hB0 hB1 hB2
      · omega

private lemma ms_mms0_upper {v : Fin 3 → Set (Fin 8) → ℝ} (hcomp : IsMSRankCompatible v) :
    mmsVal Set.univ 3 (v 0) ≤ max (v 0 ({0, 7} : Set (Fin 8))) (v 0 ({3, 7} : Set (Fin 8))) := by
  obtain ⟨Z, hZ, hEq⟩ := exists_mms_partition Set.finite_univ 3 (v 0)
  rw [hEq]
  let S : Fin 3 → Finset (Fin 8) := fun j ↦ (hZ.finite Set.finite_univ j).toFinset
  have hcoe : ∀ j, (S j : Set (Fin 8)) = Z j := fun j ↦ Set.Finite.coe_toFinset _
  have hge6 : ∀ j, 6 ≤ msRank 0 (S j) := fun j ↦
    ms_mms_imp_rank_ge_six hcomp 0 (S j)
      (by rw [hcoe j, hEq]; exact GameTheory.bundleMin_le Z (v 0) j)
  have hd : ∀ a b : Fin 3, a ≠ b → Disjoint (S a) (S b) := fun a b hab ↦ by
    rw [← Finset.disjoint_coe, hcoe, hcoe]; exact hZ.disjoint hab
  have hcard_sum : (S 0).card + (S 1).card + (S 2).card = 8 := by
    have hunion : S 0 ∪ S 1 ∪ S 2 = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases Set.mem_iUnion.mp (hZ.iUnion_eq.symm ▸ Set.mem_univ x) with ⟨j, hj⟩
      fin_cases j
      · exact Or.inl (Or.inl (by rwa [← Finset.mem_coe, hcoe]))
      · exact Or.inl (Or.inr (by rwa [← Finset.mem_coe, hcoe]))
      · exact Or.inr (by rwa [← Finset.mem_coe, hcoe])
    have hc := congr_arg Finset.card hunion
    rwa [Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩),
      Finset.card_union_of_disjoint (hd 0 1 (by decide)), Finset.card_univ, Fintype.card_fin] at hc
  have pair_eq : ∀ T : Finset (Fin 8), T.card ≤ 2 → 7 ∈ T → (0 ∈ T ∨ 3 ∈ T) →
      T = {0, 7} ∨ T = {3, 7} := fun T hTc h7 h03 ↦ h03.imp
    (fun h0 ↦ (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h7)) (by simpa using hTc)).symm)
    (fun h3 ↦ (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset h3 (Finset.singleton_subset_iff.mpr h7)) (by simpa using hTc)).symm)
  have hex_j : ∃ j : Fin 3, S j = {0, 7} ∨ S j = {3, 7} := by
    rcases msRank0_ge_six_imp (S 0) (hge6 0) with ⟨h70, hA0⟩ | ⟨c0, _, _, _⟩
    · rcases msRank0_ge_six_imp (S 1) (hge6 1) with ⟨h71, _⟩ | ⟨c1, _, _, _⟩
      · exact (Finset.disjoint_left.mp (hd 0 1 (by decide)) h70 h71).elim
      · rcases msRank0_ge_six_imp (S 2) (hge6 2) with ⟨h72, _⟩ | ⟨c2, _, _, _⟩
        · exact (Finset.disjoint_left.mp (hd 0 2 (by decide)) h70 h72).elim
        · exact ⟨0, pair_eq (S 0) (by omega) h70 hA0⟩
    · rcases msRank0_ge_six_imp (S 1) (hge6 1) with ⟨h71, hA1⟩ | ⟨c1, _, _, _⟩
      · rcases msRank0_ge_six_imp (S 2) (hge6 2) with ⟨h72, _⟩ | ⟨c2, _, _, _⟩
        · exact (Finset.disjoint_left.mp (hd 1 2 (by decide)) h71 h72).elim
        · exact ⟨1, pair_eq (S 1) (by omega) h71 hA1⟩
      · rcases msRank0_ge_six_imp (S 2) (hge6 2) with ⟨h72, hA2⟩ | ⟨c2, _, _, _⟩
        · exact ⟨2, pair_eq (S 2) (by omega) h72 hA2⟩
        · omega
  rcases hex_j with ⟨j, hSj | hSj⟩
  · have hle := GameTheory.bundleMin_le Z (v 0) j
    rw [← hcoe j, hSj, Finset.coe_insert, Finset.coe_singleton] at hle
    exact hle.trans (le_max_left _ _)
  · have hle := GameTheory.bundleMin_le Z (v 0) j
    rw [← hcoe j, hSj, Finset.coe_insert, Finset.coe_singleton] at hle
    exact hle.trans (le_max_right _ _)

private lemma ms_mms0_eq {v : Fin 3 → Set (Fin 8) → ℝ} (hcomp : IsMSRankCompatible v) :
    mmsVal Set.univ 3 (v 0) = max (v 0 ({0, 7} : Set (Fin 8))) (v 0 ({3, 7} : Set (Fin 8))) := by
  apply le_antisymm (ms_mms0_upper hcomp)
  refine max_le ?_ ?_
  · have hW := ms_fin8_triple_alloc (A := {0, 7}) (B := {1, 2, 6}) (C := {3, 4, 5})
      (by decide) (by decide) (by decide) (by decide)
    simp only [Finset.coe_insert, Finset.coe_singleton] at hW
    have h01 := hcomp.strict_mono 0 {1, 2, 6} {0, 7}
      (by rw [ms_witness_ranks_0.rA, ms_witness_ranks_0.rB]; omega)
    have h02 := hcomp.strict_mono 0 {3, 4, 5} {0, 7}
      (by rw [ms_witness_ranks_0.rA, ms_witness_ranks_0.rC]; omega)
    simp only [Finset.coe_insert, Finset.coe_singleton] at h01 h02
    exact (by
        rw [bundleMin_tripleAlloc]
        exact le_min le_rfl (le_min (le_of_lt h01) (le_of_lt h02)) :
      v 0 ({0, 7} : Set (Fin 8)) ≤ GameTheory.bundleMin _ (v 0)).trans
        (bundleMin_le_mmsVal Set.finite_univ hW)
  · have hW := ms_fin8_triple_alloc (A := {3, 7}) (B := {1, 2, 6}) (C := {0, 4, 5})
      (by decide) (by decide) (by decide) (by decide)
    simp only [Finset.coe_insert, Finset.coe_singleton] at hW
    have h01 := hcomp.strict_mono 0 {1, 2, 6} {3, 7}
      (by rw [ms_witness_ranks_0_alt.rA, ms_witness_ranks_0_alt.rB]; omega)
    have h02 := hcomp.strict_mono 0 {0, 4, 5} {3, 7}
      (by rw [ms_witness_ranks_0_alt.rA, ms_witness_ranks_0_alt.rC]; omega)
    simp only [Finset.coe_insert, Finset.coe_singleton] at h01 h02
    exact (by
        rw [bundleMin_tripleAlloc]
        exact le_min le_rfl (le_min (le_of_lt h01) (le_of_lt h02)) :
      v 0 ({3, 7} : Set (Fin 8)) ≤ GameTheory.bundleMin _ (v 0)).trans
        (bundleMin_le_mmsVal Set.finite_univ hW)

private structure MSIMMXRankChecks : Prop where
  r1_main : msRank 1 ({1, 2, 4, 6} : Finset (Fin 8)) = 4
  r1_sing : ∀ g : Fin 8, msRank 1 ({g} : Finset (Fin 8)) = 1
  r2_35 : msRank 2 ({3, 5} : Finset (Fin 8)) = 5
  r2_05 : msRank 2 ({0, 5} : Finset (Fin 8)) = 5
  r2_sing : ∀ g : Fin 8, msRank 2 ({g} : Finset (Fin 8)) = 1
  r2_246 : msRank 2 ({2, 4, 6} : Finset (Fin 8)) = 4
  r2_146 : msRank 2 ({1, 4, 6} : Finset (Fin 8)) = 4
  r2_126 : msRank 2 ({1, 2, 6} : Finset (Fin 8)) = 4
  r2_124 : msRank 2 ({1, 2, 4} : Finset (Fin 8)) = 2

private lemma ms_immx_rank_checks : MSIMMXRankChecks :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

private lemma ms_immx_efx1 {v : Fin 3 → Set (Fin 8) → ℝ} (hcomp : IsMSRankCompatible v)
    {a a' : Fin 8} (haa' : (a = 0 ∧ a' = 3) ∨ (a = 3 ∧ a' = 0)) :
    IsEFXSatisfied (v 1)
      (tripleAlloc ({a, 7} : Set (Fin 8)) ({1, 2, 4, 6} : Set (Fin 8))
        ({a', 5} : Set (Fin 8))) 1 := by
  have h1_sing : ∀ x : Fin 8,
      v 1 ({x} : Set (Fin 8)) ≤ v 1 ({1, 2, 4, 6} : Set (Fin 8)) := fun x ↦ by
    have hlt := hcomp.strict_mono 1 {1, 2, 4, 6} {x}
      (by rw [ms_immx_rank_checks.r1_main, ms_immx_rank_checks.r1_sing x]; omega)
    simpa only [Finset.coe_insert, Finset.coe_singleton] using le_of_lt hlt
  rw [isEFXSatisfied_iff]; intro k hk; rw [efxDominates_iff]; intro g hg
  simp only [tripleAlloc_one]
  fin_cases k
  · simp only [Fin.zero_eta, tripleAlloc_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
    rcases haa' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hg with rfl | rfl
    · convert h1_sing 7 using 2; ext y; fin_cases y <;> decide
    · convert h1_sing 0 using 2; ext y; fin_cases y <;> decide
    · convert h1_sing 7 using 2; ext y; fin_cases y <;> decide
    · convert h1_sing 3 using 2; ext y; fin_cases y <;> decide
  · exact (hk rfl).elim
  · simp only [Fin.reduceFinMk, tripleAlloc_two, Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
    rcases haa' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hg with rfl | rfl
    · convert h1_sing 5 using 2; ext y; fin_cases y <;> decide
    · convert h1_sing 3 using 2; ext y; fin_cases y <;> decide
    · convert h1_sing 5 using 2; ext y; fin_cases y <;> decide
    · convert h1_sing 0 using 2; ext y; fin_cases y <;> decide

private lemma ms_immx_efx2 {v : Fin 3 → Set (Fin 8) → ℝ} (hcomp : IsMSRankCompatible v)
    {a a' : Fin 8} (haa' : (a = 0 ∧ a' = 3) ∨ (a = 3 ∧ a' = 0)) :
    IsEFXSatisfied (v 2)
      (tripleAlloc ({a, 7} : Set (Fin 8)) ({1, 2, 4, 6} : Set (Fin 8))
        ({a', 5} : Set (Fin 8))) 2 := by
  have hr2 : msRank 2 ({a', 5} : Finset (Fin 8)) = 5 := by
    rcases haa' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [ms_immx_rank_checks.r2_35, ms_immx_rank_checks.r2_05]
  have h2_le : ∀ T : Finset (Fin 8), msRank 2 T < 5 →
      v 2 (T : Set (Fin 8)) ≤ v 2 ({a', 5} : Set (Fin 8)) := fun T hT ↦ by
    have hlt := hcomp.strict_mono 2 {a', 5} T (by rw [hr2]; exact hT)
    simpa only [Finset.coe_insert, Finset.coe_singleton] using le_of_lt hlt
  rw [isEFXSatisfied_iff]; intro k hk; rw [efxDominates_iff]; intro g hg
  simp only [tripleAlloc_two]
  fin_cases k
  · simp only [Fin.zero_eta, tripleAlloc_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
    rcases haa' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hg with rfl | rfl
    · convert h2_le {7} (by rw [ms_immx_rank_checks.r2_sing 7]; omega) using 2
      ext y; fin_cases y <;> decide
    · convert h2_le {0} (by rw [ms_immx_rank_checks.r2_sing 0]; omega) using 2
      ext y; fin_cases y <;> decide
    · convert h2_le {7} (by rw [ms_immx_rank_checks.r2_sing 7]; omega) using 2
      ext y; fin_cases y <;> decide
    · convert h2_le {3} (by rw [ms_immx_rank_checks.r2_sing 3]; omega) using 2
      ext y; fin_cases y <;> decide
  · simp only [Fin.mk_one, tripleAlloc_one, Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl
    · convert h2_le {2, 4, 6} (by rw [ms_immx_rank_checks.r2_246]; omega) using 2
      ext y; fin_cases y <;> decide
    · convert h2_le {1, 4, 6} (by rw [ms_immx_rank_checks.r2_146]; omega) using 2
      ext y; fin_cases y <;> decide
    · convert h2_le {1, 2, 6} (by rw [ms_immx_rank_checks.r2_126]; omega) using 2
      ext y; fin_cases y <;> decide
    · convert h2_le {1, 2, 4} (by rw [ms_immx_rank_checks.r2_124]; omega) using 2
      ext y; fin_cases y <;> decide
  · exact (hk rfl).elim

/-- Claim G.2: The MacKenzie–Shrestha 8-good construction admits an IMMX allocation for every
cardinal valuation profile compatible with the rank ordering. -/
theorem claim_mackenzie_shrestha_has_immx {v : Fin 3 → Set (Fin 8) → ℝ}
    (hcomp : IsMSRankCompatible v) :
    ∃ X : Fin 3 → Set (Fin 8),
      GameTheory.IsAllocationOn Set.univ X ∧ IsIMMX Set.univ 3 v X := by
  have hmms0 := ms_mms0_eq hcomp
  have hbuild : ∀ (a a' : Fin 8), (a = 0 ∧ a' = 3 ∨ a = 3 ∧ a' = 0) →
      mmsVal Set.univ 3 (v 0) ≤ v 0 ({a, 7} : Set (Fin 8)) →
      ∃ X : Fin 3 → Set (Fin 8), GameTheory.IsAllocationOn Set.univ X ∧ IsIMMX Set.univ 3 v X := by
    intro a a' haa' h0mms
    let X := tripleAlloc ({a, 7} : Set (Fin 8)) ({1, 2, 4, 6} : Set (Fin 8)) ({a', 5} : Set (Fin 8))
    have hX : GameTheory.IsAllocationOn Set.univ X := by
      rcases haa' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa only [X, Finset.coe_insert, Finset.coe_singleton] using
          ms_fin8_triple_alloc (A := {0, 7}) (B := {1, 2, 4, 6}) (C := {3, 5})
            (by decide) (by decide) (by decide) (by decide)
      · simpa only [X, Finset.coe_insert, Finset.coe_singleton] using
          ms_fin8_triple_alloc (A := {3, 7}) (B := {1, 2, 4, 6}) (C := {0, 5})
            (by decide) (by decide) (by decide) (by decide)
    refine ⟨X, hX, ?_⟩
    rw [isIMMX_iff]; intro i; fin_cases i
    · exact Or.inl (by simpa [X] using h0mms)
    · exact Or.inr (ms_immx_efx1 hcomp haa')
    · exact Or.inr (ms_immx_efx2 hcomp haa')
  rcases le_total (v 0 ({3, 7} : Set (Fin 8))) (v 0 ({0, 7} : Set (Fin 8))) with hle | hle
  · exact hbuild 0 3 (Or.inl ⟨rfl, rfl⟩) (by rw [hmms0, max_eq_left hle])
  · exact hbuild 3 0 (Or.inr ⟨rfl, rfl⟩) (by rw [hmms0, max_eq_right hle])

/-- Unconditional non-vacuity witness for Claim G.1 (`claim_mackenzie_shrestha_no_mms`) on
`msRankVal`. -/
theorem witness_mackenzie_shrestha_no_mms :
    ¬ ∃ X : Fin 3 → Set (Fin 8),
      GameTheory.IsAllocationOn Set.univ X ∧
      ∀ i, mmsVal Set.univ 3 (msRankVal i) ≤ msRankVal i (X i) :=
  claim_mackenzie_shrestha_no_mms msRankVal_isRankCompatible

/-- Unconditional non-vacuity witness for Claim G.2 (`claim_mackenzie_shrestha_has_immx`) on
`msRankVal`. -/
theorem witness_mackenzie_shrestha_has_immx :
    ∃ X : Fin 3 → Set (Fin 8),
      GameTheory.IsAllocationOn Set.univ X ∧ IsIMMX Set.univ 3 msRankVal X :=
  claim_mackenzie_shrestha_has_immx msRankVal_isRankCompatible

end MacKenzieShrestha

end Papers.arxiv_2602_14668
