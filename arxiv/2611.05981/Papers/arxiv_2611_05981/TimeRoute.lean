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

public import Papers.arxiv_2611_05981.TimeGreedy
public import Papers.arxiv_2611_05981.TimeLists

/-!
# Uniform cost of greedy routing on every input
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open BooleanFunction

variable {Γ : World} {n k m : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {I : ∀ i, Finset (Fin (m i))} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, Clause (n i)} {v : ∀ i, Fin (n i)}
variable {y t : ∀ i, Assignment (n i)} {b : Γ → ℕ} {w : ∀ i, List (Fin (n i))}

theorem Fast.routeChoices (hF : Fast Γ F) (hI : Fast Γ I) (hz : Fast Γ z) (ht : Fast Γ t) :
    Fast Γ (fun i ↦ candidates (F i) (I i) (z i) (t i)) := by
  have h := (hz.deltaSet ht).filterSet (fun i a ↦ ¬∃ j ∈ I i, Forces (F i j) (z i) a)
    fun ρ a ha _ ↦ ((hI.along ρ).bex _ fun σ _ hj _ ↦
      ((hF.along (ρ.comp σ)).lookup hj).forces (hz.along (ρ.comp σ)) (ha.along σ)).not
  exact h.congr fun _ ↦ by ext; rw [mem_candidates_raw, mem_filter, mem_delta]

variable {o : ∀ i, Option (Assignment (n i) × List (Fin (n i)))}

theorem Fast.routeStep (hF : Fast Γ F) (hI : Fast Γ I) (ht : Fast Γ t) (ho : Fast Γ o) :
    Fast Γ (fun i ↦ Time.routeStep (F i) (I i) (t i) (o i)) := by
  unfold Time.routeStep
  refine ho.bindOption _ ?_
  intro Δ ρ a ha _
  have hc := (hF.along ρ).routeChoices (hI.along ρ) ha.fst (ht.along ρ)
  refine hc.nonempty.dite _ _ ?_ (fun _ _ ↦ Fast.none _ _)
  intro Θ σ h
  have hv := (hc.along σ).min' h
  exact ((hv.flip (ha.fst.along σ)).pair ((ha.snd.along σ).append hv.singleton)).some

theorem Fast.endRoute (ht : Fast Γ t) (ho : Fast Γ o) :
    Fast Γ (fun i ↦ Time.endRoute (t i) (o i)) := by
  unfold Time.endRoute
  exact ho.bindOption _ fun ρ _ ha _ ↦
    (ha.fst.eq (ht.along ρ)).ite ha.snd.some (Fast.none _ _)

theorem Fast.greedy (hF : Fast Γ F) (hI : Fast Γ I) (ht : Fast Γ t) (hb : Fast Γ b)
    (hz : Fast Γ z) : Fast Γ (fun i ↦ greedyRoute (F i) (I i) (t i) (b i) (z i)) := by
  let a (i : Γ) := Option.some (z i, ([] : List (Fin (n i))))
  let g (i : Γ) := Time.routeStep (F i) (I i) (t i)
  have hi : Fast Γ (fun i ↦ (g i)^[b i] (a i)) := by
    refine hb.loop (fun i d ↦ (g i)^[d] (a i)) (hz.pair (Fast.nil _ _)).some ?_ ?_
    · intro Δ ρ j hj
      refine Fits.option ?_
      intro Θ σ u hu
      have hn := hz.dim.small.along (ρ.comp σ)
      refine (hn.assignment (fun i ↦ (u i).1)).pair (hn.indices ?_)
      exact (hb.small.along (ρ.comp σ)).mono fun i ↦
        (route_length _ (u i) (hu i)).trans (hj _)
    · intro Δ ρ j _ _ hu
      exact ((hF.along ρ).routeStep (hI.along ρ) (ht.along ρ) hu).congr
        fun _ ↦ (Function.iterate_succ_apply' ..).symm
  exact (ht.endRoute hi).congr fun i ↦ by simp [g, a, route_eq]

theorem Fast.findPath (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) (hy : Fast Γ y)
    (ht : Fast Γ t) :
    Fast Γ (fun i ↦ Papers.arxiv_2611_05981.findPath (F i) (I i) (x i) (y i) (t i)) := by
  have ha := hF.greedy hI ht (hx.distance ht) hx
  have hb := hF.greedy hI ht (hy.distance ht) hy
  unfold Papers.arxiv_2611_05981.findPath
  refine ha.bindOption _ ?_
  intro Δ ρ l hl _
  exact (hb.along ρ).bindOption _ fun σ _ hr _ ↦
    ((hl.along σ).append hr.reverse).some

end

end

end Papers.arxiv_2611_05981.Time
