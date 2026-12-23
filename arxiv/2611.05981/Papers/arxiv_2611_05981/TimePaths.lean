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

public import Papers.arxiv_2611_05981.TimeCopy

/-!
# Length and lexicographic selection of matching paths
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open PairMatching RepairAugment

variable {Γ : World} {n m : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {J : ∀ i, Finset (Fin (m i))} {M : ∀ i, PairMatching (F i) (J i)}
  {I : ∀ i, Finset (Copy (m i))} {f : ∀ i, Copy (m i) → Fin (n i)}
  {a : ∀ i, Copy (m i)} {j : ∀ i, Fin (m i)} {U : ∀ i, Finset (Fin (n i))}
variable {T : ∀ i, Finset (Copy (m i) × List (Fin (n i) ×ₗ Copy (m i)))}
  {C : ∀ i, Finset (List (Fin (n i) ×ₗ Copy (m i)))}
  {p : ∀ i, List (Fin (n i) ×ₗ Copy (m i))} {r : Γ → ℕ}

theorem Fast.copyNeighbors (hF : Fast Γ F) (ha : Fast Γ a) :
    Fast Γ (fun i ↦ neighbors (F i) (a i)) :=
  (hF.lookup ha.unlex.fst).vars

theorem Fast.paths (hF : Fast Γ F) (hf : Fast Γ f) (hU : Fast Γ U)
    (hT : Fast Γ T) (ha : Fast Γ a) :
    Fast Γ (fun i ↦ RepairAugment.candidates (neighbors (F i)) (f i) (U i) (T i) (a i)) := by
  unfold RepairAugment.candidates
  have hs := hF.copyNeighbors ha
  refine Fast.union ((hs.diff hU).image _ ?_) ?_
  · intro Δ ρ v hv _
    exact (hv.pair (ha.along ρ)).lex.singleton
  · have hh := hT.filterSet (fun i e ↦ f i e.1 ∈ neighbors (F i) (a i)) fun ρ _ he _ ↦
      ((hf.along ρ).copyLookup he.fst).mem (hs.along ρ)
    refine hh.image _ ?_
    intro Δ ρ e he _
    exact (((hf.along ρ).copyLookup he.fst).pair (ha.along ρ)).lex.cons he.snd

theorem Fast.choosePath (hC : Fast Γ C) :
    Fast Γ (fun i ↦ selectPath (C i)) := by
  have hs := hC.image (fun _ ↦ pathKey) fun _ _ hp _ ↦ (hp.length.pair hp).lex
  unfold selectPath
  exact hs.nonempty.dite _ _ (fun ρ h ↦ ((hs.along ρ).min' h).unlex.snd.some)
    (fun _ _ ↦ Fast.none _ _)

/-- Equality dictionary used in the materialized table of alternating paths. -/
@[expose] def rowEq (A B : Type) [LinearOrder A] [LinearOrder B] :
    DecidableEq (A × List (B ×ₗ A)) := inferInstance

/-- Specialization of the table's equality dictionary to two copies per clause. -/
local instance {n m : ℕ} : DecidableEq (Copy m × List (Fin n ×ₗ Copy m)) :=
  rowEq (Copy m) (Fin n)

theorem Fast.nextTable (hF : Fast Γ F) (hI : Fast Γ I) (hf : Fast Γ f)
    (hU : Fast Γ U) (hT : Fast Γ T) :
    Fast Γ (fun i ↦ RepairAugment.nextTable (neighbors (F i)) (I i) (f i) (U i) (T i)) := by
  unfold RepairAugment.nextTable
  refine hI.biUnion _ ?_
  intro Δ ρ a ha _
  have hs := (hF.along ρ).paths (hf.along ρ) (hU.along ρ) (hT.along ρ) ha
  exact hs.choosePath.optionSet.image _ fun σ _ hp _ ↦ (ha.along σ).pair hp

theorem Small.edges (hn : Small Γ n) (hm : Small Γ m)
    (hl : Small Γ (fun i ↦ (p i).length)) : Fits Γ p := by
  refine Fits.list hl ?_
  intro Δ ρ e _
  exact ((hn.along ρ).fin (fun i ↦ (ofLex (e i)).1)).pair
    ((hm.along ρ).copy (fun i ↦ (ofLex (e i)).2))

theorem Small.suffixTable (hn : Small Γ n) (hm : Small Γ m)
    (hI : Small Γ (fun i ↦ (I i).card)) (hr : Small Γ r) :
    Fits Γ (fun i ↦ RepairAugment.suffixTable (neighbors (F i)) (I i) (f i) (U i) (r i)) := by
  refine Fits.set (hI.mono fun _ ↦ suffixTable_card_le) ?_
  intro Δ ρ e he
  refine ((hm.along ρ).copy (fun i ↦ (e i).1)).pair ?_
  apply Small.edges (hn.along ρ) (hm.along ρ)
  exact (hr.along ρ).mono fun i ↦ suffixTable_length_le (he i)

end

end

end Papers.arxiv_2611_05981.Time
