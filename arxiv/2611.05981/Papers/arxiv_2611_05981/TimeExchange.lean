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

public import Papers.arxiv_2611_05981.TimePaths

/-!
# The complete dynamic program and exchange of matched representatives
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

theorem Fast.suffixTable (hn : Fast Γ n) (hF : Fast Γ F) (hI : Fast Γ I)
    (hf : Fast Γ f) (hU : Fast Γ U) (hr : Fast Γ r) :
    Fast Γ (fun i ↦ RepairAugment.suffixTable (neighbors (F i)) (I i) (f i) (U i) (r i)) := by
  refine hr.loop (fun i ↦ RepairAugment.suffixTable (neighbors (F i)) (I i) (f i) (U i))
    (Fast.emptySet _ _) ?_ ?_
  · intro Δ ρ d hd
    exact (hn.small.along ρ).suffixTable (hF.dim.small.along ρ)
      (hI.card.small.along ρ) ((hr.small.along ρ).mono hd)
  · intro Δ ρ d _ _ hv
    exact (hF.along ρ).nextTable (hI.along ρ) (hf.along ρ) (hU.along ρ) hv

theorem Fast.firstPath (hn : Fast Γ n) (hF : Fast Γ F) (hI : Fast Γ I)
    (hf : Fast Γ f) (ha : Fast Γ a) :
    Fast Γ (fun i ↦ RepairAugment.firstPath (neighbors (F i)) (I i) (f i) (a i)) := by
  have hU := hI.image f fun ρ _ hu _ ↦ (hf.along ρ).copyLookup hu
  have hT := hn.suffixTable hF hI hf hU hI.card
  exact (hF.paths hf hU hT ha).choosePath

theorem Small.matching (hn : Small Γ n) (hm : Small Γ m)
    (f : ∀ i, Copy (m i) → Fin (n i)) : Fits Γ f := by
  change Fits Γ (fun i ↦ Time.copyRows (f i))
  refine Fits.array hm ?_
  intro Δ ρ j
  exact ((hn.along ρ).fin (fun i ↦ f (ρ i) (toLex (j i, false)))).pair
    ((hn.along ρ).fin (fun i ↦ f (ρ i) (toLex (j i, true))))

theorem Fast.exchange (hn : Fast Γ n) (hf : Fast Γ f) (hp : Fast Γ p) :
    Fast Γ (fun i ↦ RepairAugment.exchange (f i) (p i)) := by
  have hm := hf.copyRows.dim
  refine hp.scan (fun i ↦ RepairAugment.exchange (f i)) hf ?_ ?_
  · intro Δ ρ s _
    exact (hn.small.along ρ).matching (hm.small.along ρ) _
  · intro Δ ρ e s _ he hu
    refine (hm.along ρ).copyArray _ ?_
    intro Θ σ a ha
    have h := ha.eq (he.unlex.snd.along σ)
    exact (h.ite (he.unlex.fst.along σ) ((hu.along σ).copyLookup ha)).congr fun i ↦ by
      simp only [RepairAugment.exchange, Function.update_apply]

theorem Fast.addCopy (hn : Fast Γ n) (hF : Fast Γ F) (hI : Fast Γ I)
    (hf : Fast Γ f) (ha : Fast Γ a) :
    Fast Γ (fun i ↦ RepairAugment.augment (neighbors (F i)) (I i) (f i) (a i)) := by
  unfold RepairAugment.augment
  exact (hn.firstPath hF hI hf ha).mapOption _ fun ρ _ hp _ ↦
    (hn.along ρ).exchange (hf.along ρ) hp

end

end

end Papers.arxiv_2611_05981.Time
