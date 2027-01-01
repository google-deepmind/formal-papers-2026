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

public import Papers.arxiv_2611_05981.TimeConnect
public import Papers.arxiv_2611_05981.BitsString

/-!
# Decoding ranked fair-bit keys and positions of signs
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open FairBits

variable {Γ : World} {n k r : Γ → ℕ}
  {q : ∀ i, Keys (n i) (r i)} {v : ∀ i, Fin (n i)}
  {s : ∀ i, Scope (n i) (k i)} {x : ∀ i, Block (k i)}

theorem Fast.priority (hq : Fast Γ q) (hv : Fast Γ v) :
    Fast Γ (fun i ↦ FairBits.priority (q i) (v i)) :=
  ((hq.lookup hv).ofFn.pair hv).lex

theorem Fast.rank (hq : Fast Γ q) (hv : Fast Γ v) :
    Fast Γ (fun i ↦ FairBits.rank (q i) (v i)) := by
  have hh := hq.dim.univFin.filterSet
    (fun i a ↦ FairBits.priority (q i) a < FairBits.priority (q i) (v i)) fun ρ a ha _ ↦
      ((hq.along ρ).priority ha).lt ((hq.priority hv).along ρ)
  exact hh.card

theorem Fast.pick (hq : Fast Γ q) (hc : Fast Γ k) (hk : ∀ i, k i ≤ n i) :
    Fast Γ (fun i ↦ FairBits.pick (hk i) (q i)) := by
  exact hq.dim.univFin.filterSet (fun i a ↦ (FairBits.rank (q i) a).val < k i)
    fun ρ a ha _ ↦ ((hq.along ρ).rank ha).index.lt (hc.along ρ)

theorem Fast.chooseOne (hq : Fast Γ q) (hn : ∀ i, 0 < n i) :
    Fast Γ (fun i ↦ FairBits.chooseOne (hn i) (q i)) := by
  unfold FairBits.chooseOne
  exact (hq.pick (Fast.nat Γ 1) hn).val.min' _

theorem Fast.idxOf {l : ∀ i, List (Fin (n i))} (hl : Fast Γ l) (hv : Fast Γ v) :
    Fast Γ (fun i ↦ (l i).idxOf (v i)) := by
  refine hl.scan (fun i w ↦ w.idxOf (v i)) (Fast.nat Γ 0) ?_ ?_
  · intro Δ ρ w hw
    exact ((hl.fits.length.along ρ).mono fun i ↦
      List.idxOf_le_length.trans (hw i).length_le).nat
  · intro Δ ρ a w _ ha hw
    exact ((ha.eq (hv.along ρ)).ite (Fast.nat Δ 0) hw.succ).congr fun i ↦ by
      simp only [List.idxOf_cons, beq_iff_eq]

theorem Fast.position (hs : Fast Γ s) (hv : Fast Γ v) (h : ∀ i, v i ∈ (s i).val) :
    Fast Γ (fun i ↦ (positions (s i)).symm ⟨v i, h i⟩) := by
  apply (hs.val.sorted.idxOf hv).byCode
  intro i
  change code _ = code ((positions (s i)).symm ⟨v i, h i⟩).val
  exact congrArg code (orderIsoOfFin_symm_apply (s i).val
    (mem_powersetCard.mp (s i).property).2 ⟨v i, h i⟩).symm

theorem Fast.signEquiv (hs : Fast Γ s) (hx : Fast Γ x) (hn : Fast Γ n) :
    Fast Γ (fun i ↦ FairBits.signEquiv (n i) (k i) (s i, x i)) := by
  have hb : Fast Γ (fun i (v : Fin (n i)) ↦
      if h : v ∈ (s i).val then x i ((positions (s i)).symm ⟨v, h⟩) else false) := by
    refine hn.array _ ?_
    intro Δ ρ v hv
    refine (hv.mem (hs.val.along ρ)).dite _ _ ?_ (fun _ _ ↦ Fast.bit _ false)
    intro Λ σ h
    exact (hx.along (ρ.comp σ)).lookup
      ((hs.along (ρ.comp σ)).position (hv.along σ) h)
  exact hs.val.pair hb

end

end

end Papers.arxiv_2611_05981.Time
