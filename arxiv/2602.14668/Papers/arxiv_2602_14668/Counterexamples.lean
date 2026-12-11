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
# IMMX Motivating Example (Section 1.1.1) and EFX Counterexample Analysis (Appendix G)

Formalizes:
- Section 1.1.1: Five-item additive 3-agent instance with an allocation that is IMMX yet neither
  EFX nor MMS (`motivating_five_item_immx_example`).
- Appendix G, Claim G.1 (`claim_mackenzie_shrestha_no_mms`): The MacKenzie–Shrestha 8-good
  construction admits no MMS allocation under any rank-compatible cardinal valuation profile.
- Appendix G, Claim G.2 (`claim_mackenzie_shrestha_has_immx`): The MacKenzie–Shrestha construction
  admits an IMMX allocation for every monotone rank-compatible cardinal valuation profile.
- Appendix G, Claim G.3 (`claim_akrami_has_immx`): The Akrami et al. 8-good instance admits an
  IMMX allocation (using the bundle and MMS values quoted in the proof of Claim G.3).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_14668

/-! ### Section 1.1.1: Five-item IMMX motivating example -/

section MotivatingExample

private noncomputable def motVal0 : Set (Fin 5) → ℝ :=
  open scoped Classical in
  fun S ↦ ∑ g ∈ Finset.univ, if g ∈ S then (![100, 101, 2, 0, 0] : Fin 5 → ℝ) g else 0

private noncomputable def motVal12 : Set (Fin 5) → ℝ :=
  open scoped Classical in
  fun S ↦ ∑ g ∈ Finset.univ, if g ∈ S then (![10, 4, 4, 2, 2] : Fin 5 → ℝ) g else 0

private noncomputable def motVals : Fin 3 → Set (Fin 5) → ℝ :=
  fun i ↦ if i = 0 then motVal0 else motVal12

private def motAlloc : Fin 3 → Set (Fin 5) :=
  tripleAlloc {0} {1, 2} {3, 4}

private lemma sum_indicator_additive {m : ℕ} (w : Fin m → ℝ) :
    open scoped Classical in
    GameTheory.IsAdditiveOn (Set.univ : Set (Fin m))
      (fun S ↦ ∑ g ∈ Finset.univ, if g ∈ S then w g else 0) := by
  rw [GameTheory.isAdditiveOn_iff]
  intro S _ hS
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext g
  simp

/-- Section 1.1.1: There exists a 3-agent, 5-good additive instance and an allocation that is
`IMMX`, yet neither `EFX` nor `MMS`. -/
theorem motivating_five_item_immx_example :
    ∃ (v : Fin 3 → Set (Fin 5) → ℝ) (A : Fin 3 → Set (Fin 5)),
      (∀ i, GameTheory.IsAdditiveOn Set.univ (v i) ∧ GameTheory.IsNonnegOn Set.univ (v i)) ∧
      GameTheory.IsAllocationOn Set.univ A ∧
      IsIMMX Set.univ 3 v A ∧
      ¬ IsEFX v A ∧
      ¬ GameTheory.IsMMS (allocs (Fin 3) Set.univ) v A := by
  refine ⟨motVals, motAlloc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨sum_indicator_additive (![100, 101, 2, 0, 0] : Fin 5 → ℝ), ?_⟩
      rw [GameTheory.isNonnegOn_iff]
      intro g _; fin_cases g <;> simp [motVals, motVal0]
    · refine ⟨sum_indicator_additive (![10, 4, 4, 2, 2] : Fin 5 → ℝ), ?_⟩
      rw [GameTheory.isNonnegOn_iff]
      intro g _; fin_cases g <;> simp [motVals, motVal12]
    · refine ⟨sum_indicator_additive (![10, 4, 4, 2, 2] : Fin 5 → ℝ), ?_⟩
      rw [GameTheory.isNonnegOn_iff]
      intro g _; fin_cases g <;> simp [motVals, motVal12]
  · rw [motAlloc, isAllocationOn_tripleAlloc_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x; fin_cases x <;> simp
    · rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all
    · rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all
    · rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all
  · rw [isIMMX_iff]
    intro i
    fin_cases i
    · -- Agent 0: receives `{0}` of value `100`, while `MMS_0 ≤ 203 / 3 < 100`.
      left
      have hle : mmsVal Set.univ 3 (motVals 0) ≤ propShare Set.univ 3 (motVals 0) :=
        mmsVal_le_propShare Set.finite_univ 3 (sum_indicator_additive _)
      have hprop : propShare Set.univ 3 (motVals 0) = 203 / 3 := by
        simp [propShare_def, motVals, motVal0, Fin.sum_univ_five]
        norm_num
      have hA0 : motVals 0 (motAlloc 0) = 100 := by
        simp [motVals, motVal0, motAlloc]
      change mmsVal Set.univ 3 (motVals 0) ≤ motVals 0 (motAlloc 0)
      linarith
    · -- Agent 1: receives `{1, 2}` (value 8), EFX-satisfied against `{0}` (0) and `{3, 4}` (2).
      right
      rw [isEFXSatisfied_iff]
      intro k hk
      rw [efxDominates_iff]
      intro g hg
      fin_cases k
      · fin_cases g <;> simp [motAlloc] at hg ⊢
        simp [motVals, motVal12, Fin.sum_univ_five]
      · exact (hk rfl).elim
      · fin_cases g <;> simp [motAlloc] at hg ⊢ <;>
          simp [motVals, motVal12, Fin.sum_univ_five] <;> norm_num
    · -- Agent 2: receives `{3, 4}` (value 4), EFX-satisfied against `{0}` (0) and `{1, 2}` (4).
      right
      rw [isEFXSatisfied_iff]
      intro k hk
      rw [efxDominates_iff]
      intro g hg
      fin_cases k
      · fin_cases g <;> simp [motAlloc] at hg ⊢
        simp [motVals, motVal12, Fin.sum_univ_five]
      · fin_cases g <;> simp [motAlloc] at hg ⊢ <;>
          simp [motVals, motVal12, Fin.sum_univ_five] <;> norm_num
      · exact (hk rfl).elim
  · -- Not EFX: agent 0 envies `{1, 2} \ {2} = {1}` (value 101 > 100).
    intro hefx
    rw [isEFX_iff] at hefx
    have h01 := (efxDominates_iff.mp ((isEFXSatisfied_iff.mp (hefx 0)) 1 (by decide))) 2
      (by simp [motAlloc])
    have hval0 : motVals 0 (motAlloc 0) = 100 := by
      simp [motVals, motVal0, motAlloc]
    have hval1 : motVals 0 (motAlloc 1 \ {2}) = 101 := by
      simp [motVals, motVal0, motAlloc]
    linarith
  · -- Not MMS: agent 2 gets 4, whereas partition `({0}, {1, 3}, {2, 4})` witnesses `MMS_2 ≥ 6`.
    intro hmms
    have h2 : mmsVal Set.univ 3 (motVals 2) ≤ motVals 2 (motAlloc 2) := by
      rw [mmsVal_def]
      exact (GameTheory.isMMS_iff.mp hmms) 2
    have hW : GameTheory.IsAllocationOn (Set.univ : Set (Fin 5))
        (tripleAlloc {0} {1, 3} {2, 4}) := by
      rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨by ext x; fin_cases x <;> simp,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
    have hm6 : (6 : ℝ) ≤ mmsVal Set.univ 3 (motVals 2) := by
      refine le_trans ?_ (bundleMin_le_mmsVal Set.finite_univ hW)
      rw [bundleMin_tripleAlloc]
      have h0 : motVals 2 {0} = 10 := by simp [motVals, motVal12]
      have h1 : motVals 2 {1, 3} = 6 := by simp [motVals, motVal12, Fin.sum_univ_five]; norm_num
      have h2' : motVals 2 {2, 4} = 6 := by simp [motVals, motVal12, Fin.sum_univ_five]; norm_num
      rw [h0, h1, h2']; norm_num
    have hA2 : motVals 2 (motAlloc 2) = 4 := by
      simp [motVals, motVal12, motAlloc, Fin.sum_univ_five]; norm_num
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
def IsMSRankCompatible (v : Fin 3 → Set (Fin 8) → ℝ) : Prop :=
  ∀ (i : Fin 3) (S T : Finset (Fin 8)),
    msRank i T < msRank i S → v i (T : Set (Fin 8)) < v i (S : Set (Fin 8))

/-- Necessary condition for `msRank 0 S ≥ 6`: either `S` contains `y` and an `A`-good, OR `S`
contains a `B`-good, a `C`-good, and an `(A ∪ {x})`-good (so `|S| ≥ 3`). -/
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
    · have hbS := hTS hbT; fin_cases b <;> simp [msType] at hb <;> simp_all
    · have hcS := hTS hcT; fin_cases c <;> simp [msType] at hc <;> simp_all
    · have haS := hTS haT; fin_cases a <;> simp [msType] at ha <;> simp_all
  · left
    -- `msMaxPairRank S ≥ 6` can only arise from a pair of types `(A, y)` or `(y, A)`.
    have hpos : 0 < msMaxPairRank S := by omega
    obtain ⟨p, hp, hge⟩ : ∃ p ∈ S ×ˢ S,
        6 ≤ (if p.1 ≠ p.2 then msPairTypeRank (msType p.1) (msType p.2) else 0) := by
      by_contra hall
      push Not at hall
      have hle5 : msMaxPairRank S ≤ 5 := by
        unfold msMaxPairRank
        rw [Finset.sup_le_iff]
        intro p hp
        exact Nat.lt_succ_iff.mp (hall p hp)
      omega
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases p with ⟨u, w⟩
    fin_cases u <;> fin_cases w <;> simp [msType, msPairTypeRank] at hge <;> simp_all

/-- Characterizing `msRank 1 S ≥ 6` via `σ`. -/
private lemma msRank1_ge_six_imp (S : Finset (Fin 8)) (h : 6 ≤ msRank 1 S) :
    ((7 ∈ S ∧ (2 ∈ S ∨ 5 ∈ S)) ∨
      (3 ≤ S.card ∧ (0 ∈ S ∨ 3 ∈ S) ∧ (1 ∈ S ∨ 4 ∈ S) ∧ (2 ∈ S ∨ 5 ∈ S ∨ 6 ∈ S))) := by
  have h0 := msRank0_ge_six_imp (S.image msSigma) h
  have him : ∀ (g : Fin 8), msSigma g ∈ S.image msSigma ↔ g ∈ S := fun g ↦
    msSigma.injective.mem_finset_image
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

/-- Characterizing `msRank 2 S ≥ 6` via `σ²`. -/
private lemma msRank2_ge_six_imp (S : Finset (Fin 8)) (h : 6 ≤ msRank 2 S) :
    ((7 ∈ S ∧ (1 ∈ S ∨ 4 ∈ S)) ∨
      (3 ≤ S.card ∧ (2 ∈ S ∨ 5 ∈ S) ∧ (0 ∈ S ∨ 3 ∈ S) ∧ (1 ∈ S ∨ 4 ∈ S ∨ 6 ∈ S))) := by
  have h0 := msRank0_ge_six_imp (S.image (msSigma * msSigma)) h
  have him : ∀ (g : Fin 8), (msSigma * msSigma) g ∈ S.image (msSigma * msSigma) ↔ g ∈ S := fun g ↦
    (msSigma * msSigma).injective.mem_finset_image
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

/-- Witness partition for agent 0 achieving ranks `(6, 7, 7)`: `{0, 7}, {1, 2, 6}, {3, 4, 5}`. -/
private lemma ms_witness_ranks_0 :
    msRank 0 ({0, 7} : Finset (Fin 8)) = 6 ∧
    msRank 0 ({1, 2, 6} : Finset (Fin 8)) = 7 ∧
    msRank 0 ({3, 4, 5} : Finset (Fin 8)) = 7 := by
  decide

private lemma ms_witness_ranks_0_alt :
    msRank 0 ({3, 7} : Finset (Fin 8)) = 6 ∧
    msRank 0 ({1, 2, 6} : Finset (Fin 8)) = 7 ∧
    msRank 0 ({0, 4, 5} : Finset (Fin 8)) = 7 := by
  decide

private lemma ms_witness_ranks_1 :
    msRank 1 ({2, 7} : Finset (Fin 8)) = 6 ∧
    msRank 1 ({0, 1, 6} : Finset (Fin 8)) = 7 ∧
    msRank 1 ({3, 4, 5} : Finset (Fin 8)) = 7 := by
  decide

private lemma ms_witness_ranks_2 :
    msRank 2 ({1, 7} : Finset (Fin 8)) = 6 ∧
    msRank 2 ({0, 2, 6} : Finset (Fin 8)) = 7 ∧
    msRank 2 ({3, 4, 5} : Finset (Fin 8)) = 7 := by
  decide

/-- Under any rank-compatible cardinal valuation `v`, any bundle achieving `mmsVal` for agent `i`
must have rank at least `6`. -/
private lemma ms_mms_imp_rank_ge_six {v : Fin 3 → Set (Fin 8) → ℝ}
    (hcomp : IsMSRankCompatible v) (i : Fin 3) (S : Finset (Fin 8))
    (hmms : mmsVal Set.univ 3 (v i) ≤ v i (S : Set (Fin 8))) :
    6 ≤ msRank i S := by
  by_contra hlt
  push Not at hlt
  have hle5 : msRank i S < 6 := hlt
  -- Construct the rank-(6, 7, 7) partition `W` for agent `i`.
  have hbound : ∃ A B C : Finset (Fin 8),
      GameTheory.IsAllocationOn (Set.univ : Set (Fin 8))
        (tripleAlloc (A : Set _) (B : Set _) (C : Set _)) ∧
      msRank i A = 6 ∧ msRank i B = 7 ∧ msRank i C = 7 := by
    fin_cases i
    · refine ⟨{0, 7}, {1, 2, 6}, {3, 4, 5}, ?_, ms_witness_ranks_0⟩
      rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨by ext x; fin_cases x <;> simp,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
    · refine ⟨{2, 7}, {0, 1, 6}, {3, 4, 5}, ?_, ms_witness_ranks_1⟩
      rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨by ext x; fin_cases x <;> simp,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
    · refine ⟨{1, 7}, {0, 2, 6}, {3, 4, 5}, ?_, ms_witness_ranks_2⟩
      rw [isAllocationOn_tripleAlloc_iff]
      refine ⟨by ext x; fin_cases x <;> simp,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
        by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
  rcases hbound with ⟨A, B, C, hW, hA6, hB7, hC7⟩
  have hAB : v i (A : Set (Fin 8)) < v i (B : Set (Fin 8)) := hcomp i B A (by omega)
  have hAC : v i (A : Set (Fin 8)) < v i (C : Set (Fin 8)) := hcomp i C A (by omega)
  have hA_le_mms : v i (A : Set (Fin 8)) ≤ mmsVal Set.univ 3 (v i) := by
    refine le_trans ?_ (bundleMin_le_mmsVal Set.finite_univ hW)
    rw [bundleMin_tripleAlloc]
    exact le_min le_rfl (le_min (le_of_lt hAB) (le_of_lt hAC))
  have hS_lt_A : v i (S : Set (Fin 8)) < v i (A : Set (Fin 8)) := hcomp i A S (by omega)
  linarith

/-- Claim G.1: The MacKenzie–Shrestha 8-good construction admits NO MMS allocation under any
rank-compatible cardinal valuation profile `(v_0, v_1, v_2)`. -/
theorem claim_mackenzie_shrestha_no_mms {v : Fin 3 → Set (Fin 8) → ℝ}
    (hcomp : IsMSRankCompatible v) :
    ¬ ∃ X : Fin 3 → Set (Fin 8),
      GameTheory.IsAllocationOn Set.univ X ∧
      ∀ i, mmsVal Set.univ 3 (v i) ≤ v i (X i) := by
  rintro ⟨X, hX, hmms⟩
  let S0 : Finset (Fin 8) := (hX.finite Set.finite_univ 0).toFinset
  let S1 : Finset (Fin 8) := (hX.finite Set.finite_univ 1).toFinset
  let S2 : Finset (Fin 8) := (hX.finite Set.finite_univ 2).toFinset
  have hcoe0 : (S0 : Set (Fin 8)) = X 0 := Set.Finite.coe_toFinset _
  have hcoe1 : (S1 : Set (Fin 8)) = X 1 := Set.Finite.coe_toFinset _
  have hcoe2 : (S2 : Set (Fin 8)) = X 2 := Set.Finite.coe_toFinset _
  have h0 := msRank0_ge_six_imp S0 (ms_mms_imp_rank_ge_six hcomp 0 S0 (hcoe0 ▸ hmms 0))
  have h1 := msRank1_ge_six_imp S1 (ms_mms_imp_rank_ge_six hcomp 1 S1 (hcoe1 ▸ hmms 1))
  have h2 := msRank2_ge_six_imp S2 (ms_mms_imp_rank_ge_six hcomp 2 S2 (hcoe2 ▸ hmms 2))
  have hd01 : Disjoint S0 S1 := by
    rw [← Finset.disjoint_coe, hcoe0, hcoe1]; exact hX.disjoint (by decide : (0 : Fin 3) ≠ 1)
  have hd02 : Disjoint S0 S2 := by
    rw [← Finset.disjoint_coe, hcoe0, hcoe2]; exact hX.disjoint (by decide : (0 : Fin 3) ≠ 2)
  have hd12 : Disjoint S1 S2 := by
    rw [← Finset.disjoint_coe, hcoe1, hcoe2]; exact hX.disjoint (by decide : (1 : Fin 3) ≠ 2)
  have hcard_sum : S0.card + S1.card + S2.card ≤ 8 := by
    have hdisj012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    have hle : (S0 ∪ S1 ∪ S2).card ≤ (Finset.univ : Finset (Fin 8)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hd01,
      Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  -- Disjointness forbids two bundles from sharing an item; 3 items of one type cannot fit in 2.
  have no3 : ∀ (a b : Fin 8),
      (a ∈ S0 ∨ b ∈ S0) → (a ∈ S1 ∨ b ∈ S1) → (a ∈ S2 ∨ b ∈ S2) → False := by
    intro a b hS0 hS1 hS2
    rcases hS0 with ha0 | hb0 <;> rcases hS1 with ha1 | hb1 <;> rcases hS2 with ha2 | hb2
    · exact Finset.disjoint_left.mp hd01 ha0 ha1
    · exact Finset.disjoint_left.mp hd01 ha0 ha1
    · exact Finset.disjoint_left.mp hd02 ha0 ha2
    · exact Finset.disjoint_left.mp hd12 hb1 hb2
    · exact Finset.disjoint_left.mp hd12 ha1 ha2
    · exact Finset.disjoint_left.mp hd02 hb0 hb2
    · exact Finset.disjoint_left.mp hd01 hb0 hb1
    · exact Finset.disjoint_left.mp hd01 hb0 hb1
  rcases h0 with ⟨h70, hA0⟩ | ⟨hc0, _, _, _⟩
  · -- Agent 0 uses the y-option (`7 ∈ S0`), so agents 1 & 2 must use exceptional options;
    -- all three then require an `A`-good (`0` or `3`).
    rcases h1 with ⟨h71, _⟩ | ⟨_, hA1, _, _⟩
    · exact Finset.disjoint_left.mp hd01 h70 h71
    · rcases h2 with ⟨h72, _⟩ | ⟨_, _, hA2, _⟩
      · exact Finset.disjoint_left.mp hd02 h70 h72
      · exact no3 0 3 hA0 hA1 hA2
  · rcases h1 with ⟨h71, hC1⟩ | ⟨hc1, _, _, _⟩
    · rcases h2 with ⟨h72, _⟩ | ⟨_, hC2, _, _⟩
      · exact Finset.disjoint_left.mp hd12 h71 h72
      · -- Wait: agent 0's exceptional option also requires a `C`-good (`2` or `5`)!
        have h0' := msRank0_ge_six_imp S0 (ms_mms_imp_rank_ge_six hcomp 0 S0 (hcoe0 ▸ hmms 0))
        rcases h0' with ⟨h70, _⟩ | ⟨_, _, hC0, _⟩
        · exact Finset.disjoint_left.mp hd01 h70 h71
        · exact no3 2 5 hC0 hC1 hC2
    · rcases h2 with ⟨h72, hB2⟩ | ⟨hc2, _, _, _⟩
      · have h0' := msRank0_ge_six_imp S0 (ms_mms_imp_rank_ge_six hcomp 0 S0 (hcoe0 ▸ hmms 0))
        have h1' := msRank1_ge_six_imp S1 (ms_mms_imp_rank_ge_six hcomp 1 S1 (hcoe1 ▸ hmms 1))
        rcases h0' with ⟨h70, _⟩ | ⟨_, hB0, _, _⟩
        · exact Finset.disjoint_left.mp hd02 h70 h72
        · rcases h1' with ⟨h71, _⟩ | ⟨_, _, hB1, _⟩
          · exact Finset.disjoint_left.mp hd12 h71 h72
          · exact no3 1 4 hB0 hB1 hB2
      · -- All three agents use exceptional options: needs ≥ 9 items, contradiction!
        omega

/-- Exact formula for agent 0's MMS value in the MacKenzie–Shrestha instance:
`MMS_0 = max (v 0 {0, 7}) (v 0 {3, 7})`. -/
private lemma ms_mms0_eq {v : Fin 3 → Set (Fin 8) → ℝ} (hcomp : IsMSRankCompatible v) :
    mmsVal Set.univ 3 (v 0) = max (v 0 ({0, 7} : Set (Fin 8))) (v 0 ({3, 7} : Set (Fin 8))) := by
  apply le_antisymm
  · obtain ⟨Z, hZ, hEq⟩ := exists_mms_partition Set.finite_univ 3 (v 0)
    rw [hEq]
    -- Each of the 3 bundles in `Z` must have rank ≥ 6 (since `bundleMin Z (v 0) = mmsVal`).
    let S : Fin 3 → Finset (Fin 8) := fun j ↦ (hZ.finite Set.finite_univ j).toFinset
    have hcoe : ∀ j, (S j : Set (Fin 8)) = Z j := fun j ↦ Set.Finite.coe_toFinset _
    have hge6 : ∀ j, 6 ≤ msRank 0 (S j) := fun j ↦
      ms_mms_imp_rank_ge_six hcomp 0 (S j)
        (by rw [hcoe j, hEq]; exact GameTheory.bundleMin_le Z (v 0) j)
    have hcard_sum : (S 0).card + (S 1).card + (S 2).card = 8 := by
      have hd01 : Disjoint (S 0) (S 1) := by
        rw [← Finset.disjoint_coe, hcoe, hcoe]; exact hZ.disjoint (by decide : (0 : Fin 3) ≠ 1)
      have hd02 : Disjoint (S 0) (S 2) := by
        rw [← Finset.disjoint_coe, hcoe, hcoe]; exact hZ.disjoint (by decide : (0 : Fin 3) ≠ 2)
      have hd12 : Disjoint (S 1) (S 2) := by
        rw [← Finset.disjoint_coe, hcoe, hcoe]; exact hZ.disjoint (by decide : (1 : Fin 3) ≠ 2)
      have hunion : S 0 ∪ S 1 ∪ S 2 = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        have hx : x ∈ ⋃ j, Z j := hZ.iUnion_eq.symm ▸ Set.mem_univ x
        rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
        fin_cases j
        · exact Or.inl (Or.inl (by rwa [← Finset.mem_coe, hcoe]))
        · exact Or.inl (Or.inr (by rwa [← Finset.mem_coe, hcoe]))
        · exact Or.inr (by rwa [← Finset.mem_coe, hcoe])
      have hdisj012 : Disjoint (S 0 ∪ S 1) (S 2) := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
      have hc := congr_arg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hd01,
        Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    -- At least one bundle `j` uses the y-option; the other two must have `card ≥ 3`, so `S j`
    -- has `card = 2`, hence `S j = {0, 7}` or `S j = {3, 7}`.
    have hex_j : ∃ j : Fin 3, S j = {0, 7} ∨ S j = {3, 7} := by
      have hc0 := msRank0_ge_six_imp (S 0) (hge6 0)
      have hc1 := msRank0_ge_six_imp (S 1) (hge6 1)
      have hc2 := msRank0_ge_six_imp (S 2) (hge6 2)
      have hd01 : Disjoint (S 0) (S 1) := by
        rw [← Finset.disjoint_coe, hcoe, hcoe]; exact hZ.disjoint (by decide : (0 : Fin 3) ≠ 1)
      have hd02 : Disjoint (S 0) (S 2) := by
        rw [← Finset.disjoint_coe, hcoe, hcoe]; exact hZ.disjoint (by decide : (0 : Fin 3) ≠ 2)
      have hd12 : Disjoint (S 1) (S 2) := by
        rw [← Finset.disjoint_coe, hcoe, hcoe]; exact hZ.disjoint (by decide : (1 : Fin 3) ≠ 2)
      have pair_eq : ∀ T : Finset (Fin 8), T.card ≤ 2 → 7 ∈ T → (0 ∈ T ∨ 3 ∈ T) →
          T = {0, 7} ∨ T = {3, 7} := by
        intro T hTc h7 h03
        rcases h03 with h0 | h3
        · left
          have hsub : ({0, 7} : Finset (Fin 8)) ⊆ T := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact h0
            · exact h7
          exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hTc)).symm
        · right
          have hsub : ({3, 7} : Finset (Fin 8)) ⊆ T := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact h3
            · exact h7
          exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hTc)).symm
      rcases hc0 with ⟨h70, hA0⟩ | ⟨c0, _, _, _⟩
      · rcases hc1 with ⟨h71, _⟩ | ⟨c1, _, _, _⟩
        · exact (Finset.disjoint_left.mp hd01 h70 h71).elim
        · rcases hc2 with ⟨h72, _⟩ | ⟨c2, _, _, _⟩
          · exact (Finset.disjoint_left.mp hd02 h70 h72).elim
          · exact ⟨0, pair_eq (S 0) (by omega) h70 hA0⟩
      · rcases hc1 with ⟨h71, hA1⟩ | ⟨c1, _, _, _⟩
        · rcases hc2 with ⟨h72, _⟩ | ⟨c2, _, _, _⟩
          · exact (Finset.disjoint_left.mp hd12 h71 h72).elim
          · exact ⟨1, pair_eq (S 1) (by omega) h71 hA1⟩
        · rcases hc2 with ⟨h72, hA2⟩ | ⟨c2, _, _, _⟩
          · exact ⟨2, pair_eq (S 2) (by omega) h72 hA2⟩
          · omega
    rcases hex_j with ⟨j, hSj | hSj⟩
    · have hle : GameTheory.bundleMin Z (v 0) ≤ v 0 (Z j) := GameTheory.bundleMin_le Z (v 0) j
      rw [← hcoe j, hSj] at hle
      have hset : (({0, 7} : Finset (Fin 8)) : Set (Fin 8)) = ({0, 7} : Set (Fin 8)) := by simp
      rw [hset] at hle
      exact hle.trans (le_max_left _ _)
    · have hle : GameTheory.bundleMin Z (v 0) ≤ v 0 (Z j) := GameTheory.bundleMin_le Z (v 0) j
      rw [← hcoe j, hSj] at hle
      have hset : (({3, 7} : Finset (Fin 8)) : Set (Fin 8)) = ({3, 7} : Set (Fin 8)) := by simp
      rw [hset] at hle
      exact hle.trans (le_max_right _ _)
  · -- Both `{0, 7}` and `{3, 7}` extend to rank-(6, 7, 7) partitions.
    refine max_le ?_ ?_
    · have hW : GameTheory.IsAllocationOn (Set.univ : Set (Fin 8))
          (tripleAlloc ({0, 7} : Set _) ({1, 2, 6} : Set _) ({3, 4, 5} : Set _)) := by
        rw [isAllocationOn_tripleAlloc_iff]
        refine ⟨by ext x; fin_cases x <;> simp,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
      have h01 := hcomp 0 ({1, 2, 6} : Finset (Fin 8)) ({0, 7} : Finset (Fin 8))
        (by rw [ms_witness_ranks_0.1, ms_witness_ranks_0.2.1]; omega)
      have h02 := hcomp 0 ({3, 4, 5} : Finset (Fin 8)) ({0, 7} : Finset (Fin 8))
        (by rw [ms_witness_ranks_0.1, ms_witness_ranks_0.2.2]; omega)
      simp only [Finset.coe_insert, Finset.coe_singleton] at h01 h02
      refine le_trans ?_ (bundleMin_le_mmsVal Set.finite_univ hW)
      rw [bundleMin_tripleAlloc]
      exact le_min le_rfl (le_min (le_of_lt h01) (le_of_lt h02))
    · have hW : GameTheory.IsAllocationOn (Set.univ : Set (Fin 8))
          (tripleAlloc ({3, 7} : Set _) ({1, 2, 6} : Set _) ({0, 4, 5} : Set _)) := by
        rw [isAllocationOn_tripleAlloc_iff]
        refine ⟨by ext x; fin_cases x <;> simp,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
      have h01 := hcomp 0 ({1, 2, 6} : Finset (Fin 8)) ({3, 7} : Finset (Fin 8))
        (by rw [ms_witness_ranks_0_alt.1, ms_witness_ranks_0_alt.2.1]; omega)
      have h02 := hcomp 0 ({0, 4, 5} : Finset (Fin 8)) ({3, 7} : Finset (Fin 8))
        (by rw [ms_witness_ranks_0_alt.1, ms_witness_ranks_0_alt.2.2]; omega)
      simp only [Finset.coe_insert, Finset.coe_singleton] at h01 h02
      refine le_trans ?_ (bundleMin_le_mmsVal Set.finite_univ hW)
      rw [bundleMin_tripleAlloc]
      exact le_min le_rfl (le_min (le_of_lt h01) (le_of_lt h02))

private lemma ms_immx_rank_checks :
    msRank 1 ({1, 2, 4, 6} : Finset (Fin 8)) = 4 ∧
    (∀ g : Fin 8, msRank 1 ({g} : Finset (Fin 8)) = 1) ∧
    msRank 2 ({3, 5} : Finset (Fin 8)) = 5 ∧
    msRank 2 ({0, 5} : Finset (Fin 8)) = 5 ∧
    (∀ g : Fin 8, msRank 2 ({g} : Finset (Fin 8)) = 1) ∧
    msRank 2 ({2, 4, 6} : Finset (Fin 8)) = 4 ∧
    msRank 2 ({1, 4, 6} : Finset (Fin 8)) = 4 ∧
    msRank 2 ({1, 2, 6} : Finset (Fin 8)) = 4 ∧
    msRank 2 ({1, 2, 4} : Finset (Fin 8)) = 2 := by
  decide

/-- Claim G.2: The MacKenzie–Shrestha 8-good construction admits an IMMX allocation for every
cardinal valuation profile compatible with the rank ordering. -/
theorem claim_mackenzie_shrestha_has_immx {v : Fin 3 → Set (Fin 8) → ℝ}
    (hcomp : IsMSRankCompatible v) :
    ∃ X : Fin 3 → Set (Fin 8),
      GameTheory.IsAllocationOn Set.univ X ∧ IsIMMX Set.univ 3 v X := by
  have hmms0 := ms_mms0_eq hcomp
  have hrc := ms_immx_rank_checks
  -- Helper proving IMMX for the allocation `({a, 7}, {1, 2, 4, 6}, {a', 5})` when
  -- `(a, a') ∈ {(0, 3), (3, 0)}` and `v 0 {a, 7} ≥ mmsVal`.
  have hbuild : ∀ (a a' : Fin 8), (a = 0 ∧ a' = 3 ∨ a = 3 ∧ a' = 0) →
      mmsVal Set.univ 3 (v 0) ≤ v 0 ({a, 7} : Set (Fin 8)) →
      ∃ X : Fin 3 → Set (Fin 8),
        GameTheory.IsAllocationOn Set.univ X ∧ IsIMMX Set.univ 3 v X := by
    intro a a' haa' h0mms
    let X := tripleAlloc ({a, 7} : Set (Fin 8)) ({1, 2, 4, 6} : Set (Fin 8)) ({a', 5} : Set (Fin 8))
    have hX : GameTheory.IsAllocationOn Set.univ X := by
      rw [isAllocationOn_tripleAlloc_iff]
      rcases haa' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by ext x; fin_cases x <;> simp,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
      · refine ⟨by ext x; fin_cases x <;> simp,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
          by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
    refine ⟨X, hX, ?_⟩
    rw [isIMMX_iff]
    intro i
    fin_cases i
    · left; simpa [X] using h0mms
    · -- Agent 1 is EFX-satisfied: `X 1 = {1, 2, 4, 6}` has rank 4, while any deletion from
      -- `X 0` or `X 2` is a singleton of rank 1.
      right
      rw [isEFXSatisfied_iff]
      intro k hk
      rw [efxDominates_iff]
      intro g hg
      have h1_sing : ∀ x : Fin 8, v 1 ({x} : Set (Fin 8)) ≤ v 1 ({1, 2, 4, 6} : Set (Fin 8)) := by
        intro x
        have hlt := hcomp 1 ({1, 2, 4, 6} : Finset (Fin 8)) ({x} : Finset (Fin 8))
          (by rw [hrc.1, hrc.2.1 x]; omega)
        simpa only [Finset.coe_insert, Finset.coe_singleton] using le_of_lt hlt
      have hX1_eq : X 1 = ({1, 2, 4, 6} : Set (Fin 8)) := by simp [X]
      change v 1 (X k \ {g}) ≤ v 1 (X 1)
      rw [hX1_eq]
      fin_cases k
      · rcases haa' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · fin_cases g <;> simp [X] at hg
          · convert h1_sing 7 using 2; ext y; fin_cases y <;> simp [X]
          · convert h1_sing 0 using 2; ext y; fin_cases y <;> simp [X]
        · fin_cases g <;> simp [X] at hg
          · convert h1_sing 7 using 2; ext y; fin_cases y <;> simp [X]
          · convert h1_sing 3 using 2; ext y; fin_cases y <;> simp [X]
      · exact (hk rfl).elim
      · rcases haa' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · fin_cases g <;> simp [X] at hg
          · convert h1_sing 5 using 2; ext y; fin_cases y <;> simp [X]
          · convert h1_sing 3 using 2; ext y; fin_cases y <;> simp [X]
        · fin_cases g <;> simp [X] at hg
          · convert h1_sing 5 using 2; ext y; fin_cases y <;> simp [X]
          · convert h1_sing 0 using 2; ext y; fin_cases y <;> simp [X]
    · -- Agent 2 is EFX-satisfied: `X 2 = {a', 5}` has rank 5, while deletions from `X 0` have
      -- rank 1 and deletions from `X 1` have rank ≤ 4.
      right
      rw [isEFXSatisfied_iff]
      intro k hk
      rw [efxDominates_iff]
      intro g hg
      have hr2_X2 : msRank 2 ({a', 5} : Finset (Fin 8)) = 5 := by
        rcases haa' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hrc.2.2.1
        · exact hrc.2.2.2.1
      have h2_le : ∀ T : Finset (Fin 8), msRank 2 T < 5 →
          v 2 (T : Set (Fin 8)) ≤ v 2 ({a', 5} : Set (Fin 8)) := by
        intro T hT
        have hlt := hcomp 2 ({a', 5} : Finset (Fin 8)) T (by rw [hr2_X2]; exact hT)
        simpa only [Finset.coe_insert, Finset.coe_singleton] using le_of_lt hlt
      have hX2_eq : X 2 = ({a', 5} : Set (Fin 8)) := by simp [X]
      change v 2 (X k \ {g}) ≤ v 2 (X 2)
      rw [hX2_eq]
      fin_cases k
      · rcases haa' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · fin_cases g <;> simp [X] at hg
          · convert h2_le {7} (by rw [hrc.2.2.2.2.1 7]; omega) using 2
            ext y; fin_cases y <;> simp [X]
          · convert h2_le {0} (by rw [hrc.2.2.2.2.1 0]; omega) using 2
            ext y; fin_cases y <;> simp [X]
        · fin_cases g <;> simp [X] at hg
          · convert h2_le {7} (by rw [hrc.2.2.2.2.1 7]; omega) using 2
            ext y; fin_cases y <;> simp [X]
          · convert h2_le {3} (by rw [hrc.2.2.2.2.1 3]; omega) using 2
            ext y; fin_cases y <;> simp [X]
      · fin_cases g <;> simp [X] at hg
        · convert h2_le {2, 4, 6} (by rw [hrc.2.2.2.2.2.1]; omega) using 2
          ext y; fin_cases y <;> simp [X]
        · convert h2_le {1, 4, 6} (by rw [hrc.2.2.2.2.2.2.1]; omega) using 2
          ext y; fin_cases y <;> simp [X]
        · convert h2_le {1, 2, 6} (by rw [hrc.2.2.2.2.2.2.2.1]; omega) using 2
          ext y; fin_cases y <;> simp [X]
        · convert h2_le {1, 2, 4} (by rw [hrc.2.2.2.2.2.2.2.2]; omega) using 2
          ext y; fin_cases y <;> simp [X]
      · exact (hk rfl).elim
  rcases le_total (v 0 ({3, 7} : Set (Fin 8))) (v 0 ({0, 7} : Set (Fin 8))) with hle | hle
  · exact hbuild 0 3 (Or.inl ⟨rfl, rfl⟩) (by rw [hmms0, max_eq_left hle])
  · exact hbuild 3 0 (Or.inr ⟨rfl, rfl⟩) (by rw [hmms0, max_eq_right hle])

end MacKenzieShrestha

/-! ### Appendix G, Claim G.3: Akrami et al. 8-good instance admits an IMMX allocation -/

section AkramiInstance

/-- Claim G.3: Any 3-agent, 8-good instance matching the bundle values and MMS values of the
Akrami et al. (2026) EFX counterexample admits the IMMX allocation
`({1, 2}, {3, 7}, {0, 4, 5, 6})`. -/
theorem claim_akrami_has_immx {v : Fin 3 → Set (Fin 8) → ℝ}
    (hmms0 : mmsVal Set.univ 3 (v 0) = 77)
    (hmms2 : mmsVal Set.univ 3 (v 2) = 73)
    (hv0 : v 0 ({1, 2} : Set (Fin 8)) = 77)
    (hv2 : v 2 ({0, 4, 5, 6} : Set (Fin 8)) = 126)
    (hv1_X1 : v 1 ({3, 7} : Set (Fin 8)) = 62)
    (hv1_1 : v 1 ({1} : Set (Fin 8)) = 2)
    (hv1_2 : v 1 ({2} : Set (Fin 8)) = 6)
    (hv1_456 : v 1 ({4, 5, 6} : Set (Fin 8)) = 32)
    (hv1_056 : v 1 ({0, 5, 6} : Set (Fin 8)) = 59)
    (hv1_046 : v 1 ({0, 4, 6} : Set (Fin 8)) = 47)
    (hv1_045 : v 1 ({0, 4, 5} : Set (Fin 8)) = 57) :
    let X := tripleAlloc ({1, 2} : Set (Fin 8)) ({3, 7} : Set (Fin 8)) ({0, 4, 5, 6} : Set (Fin 8))
    GameTheory.IsAllocationOn Set.univ X ∧ IsIMMX Set.univ 3 v X := by
  intro X
  have hX : GameTheory.IsAllocationOn Set.univ X := by
    rw [isAllocationOn_tripleAlloc_iff]
    refine ⟨by ext x; fin_cases x <;> simp,
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all,
      by rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp_all⟩
  refine ⟨hX, ?_⟩
  rw [isIMMX_iff]
  intro i
  fin_cases i
  · exact Or.inl (by simp [X, hmms0, hv0])
  · right
    rw [isEFXSatisfied_iff]
    intro k hk
    rw [efxDominates_iff]
    intro g hg
    fin_cases k
    · fin_cases g <;> simp [X] at hg
      · have hset : X 0 \ {1} = {2} := by ext y; fin_cases y <;> simp [X]
        change v 1 (X 0 \ {1}) ≤ v 1 (X 1); rw [hset, hv1_2]
        simpa [X, hv1_X1] using (by norm_num : (6 : ℝ) ≤ 62)
      · have hset : X 0 \ {2} = {1} := by ext y; fin_cases y <;> simp [X]
        change v 1 (X 0 \ {2}) ≤ v 1 (X 1); rw [hset, hv1_1]
        simpa [X, hv1_X1] using (by norm_num : (2 : ℝ) ≤ 62)
    · exact (hk rfl).elim
    · fin_cases g <;> simp [X] at hg
      · have hset : X 2 \ {0} = {4, 5, 6} := by ext y; fin_cases y <;> simp [X]
        change v 1 (X 2 \ {0}) ≤ v 1 (X 1); rw [hset, hv1_456]
        simpa [X, hv1_X1] using (by norm_num : (32 : ℝ) ≤ 62)
      · have hset : X 2 \ {4} = {0, 5, 6} := by ext y; fin_cases y <;> simp [X]
        change v 1 (X 2 \ {4}) ≤ v 1 (X 1); rw [hset, hv1_056]
        simpa [X, hv1_X1] using (by norm_num : (59 : ℝ) ≤ 62)
      · have hset : X 2 \ {5} = {0, 4, 6} := by ext y; fin_cases y <;> simp [X]
        change v 1 (X 2 \ {5}) ≤ v 1 (X 1); rw [hset, hv1_046]
        simpa [X, hv1_X1] using (by norm_num : (47 : ℝ) ≤ 62)
      · have hset : X 2 \ {6} = {0, 4, 5} := by ext y; fin_cases y <;> simp [X]
        change v 1 (X 2 \ {6}) ≤ v 1 (X 1); rw [hset, hv1_045]
        simpa [X, hv1_X1] using (by norm_num : (57 : ℝ) ≤ 62)
  · exact Or.inl (by simp [X, hmms2, hv2]; norm_num)

end AkramiInstance

end Papers.arxiv_2602_14668
