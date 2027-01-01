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

public import Papers.arxiv_2611_05981.TimeExchange

/-!
# Both alternating-path calls in Algorithm 3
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

/-- Matchings are stored as their complete array of pairs. -/
instance {n m : ℕ} {F : Formula n m} {J : Finset (Fin m)} : Store (PairMatching F J) :=
  ⟨fun M ↦ code M.pairs⟩

theorem Small.rows (hn : Small Γ n) (hm : Small Γ m)
    (M : ∀ i, PairMatching (F i) (J i)) : Fits Γ M := by
  change Fits Γ (fun i ↦ (M i).pairs)
  exact Fits.array hm fun ρ _ ↦ (hn.along ρ).setFin _

theorem Fast.pairs (hM : Fast Γ M) : Fast Γ (fun i ↦ (M i).pairs) := hM

theorem Fast.occupied (hM : Fast Γ M) (hJ : Fast Γ J) :
    Fast Γ (fun i ↦ (M i).variables) := by
  unfold PairMatching.variables
  exact hJ.biUnion _ fun ρ _ hj _ ↦ (hM.pairs.along ρ).lookup hj

theorem Fast.point {v : ∀ i, Fin (n i)} (hM : Fast Γ M) (hv : Fast Γ v) :
    Fast Γ (fun i ↦ (M i).point (v i)) := by
  refine hM.pairs.dim.copyArray _ ?_
  intro Δ ρ a ha
  have hs := (hM.pairs.along ρ).lookup ha.unlex.fst
  simp only [point_eq]
  refine hs.nonempty.dite _ _ ?_ (fun σ _ ↦ hv.along (ρ.comp σ))
  intro Θ σ h
  exact (ha.unlex.snd.isTrue.along σ).ite ((hs.along σ).max' h) ((hs.along σ).min' h)

theorem code_option_pairs {n m : ℕ} {F : Formula n m} {J : Finset (Fin m)}
    (o : Option (PairMatching F J)) : code (o.map PairMatching.pairs) = code o := by
  cases o <;> rfl

theorem Fast.pairAugment (hn : Fast Γ n) (hF : Fast Γ F) (hJ : Fast Γ J)
    (hM : Fast Γ M) (hj : Fast Γ j) :
    Fast Γ (fun i ↦ (M i).augment (j i)) := by
  suffices h : Fast Γ (fun i ↦ ((M i).augment (j i)).map PairMatching.pairs) from
    h.byCode fun _ ↦ code_option_pairs _
  simp only [augment_pairs]
  have hI := hF.dim.copies hJ
  have hl := (hj.pair (Fast.bit Γ false)).lex
  have hr := (hj.pair (Fast.bit Γ true)).lex
  refine (hj.mem hJ).not.ite (Fast.mapOption ?_ _ ?_) (Fast.none _ _)
  · refine ((Fast.nat Γ 0).lt hn).dite _ _ ?_ (fun _ _ ↦ Fast.none _ _)
    intro Δ ρ h
    have hf := (hM.along ρ).point (Fast.zeroFin h)
    have hu := (hn.along ρ).addCopy (hF.along ρ) (hI.along ρ) hf (hl.along ρ)
    refine hu.bindOption _ ?_
    intro Θ σ g hg _
    exact (hn.along (ρ.comp σ)).addCopy (hF.along (ρ.comp σ))
      ((hl.insert hI).along (ρ.comp σ)) hg (hr.along (ρ.comp σ))
  · intro Δ ρ g hg _
    refine (hF.dim.along ρ).array _ ?_
    intro Θ σ a ha
    exact (Fast.univBool Θ).image _ fun τ _ hb _ ↦
      (hg.along (σ.comp τ)).copyLookup ((ha.along τ).pair hb).lex

end

end

end Papers.arxiv_2611_05981.Time
