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

public import Papers.arxiv_2611_05981.LocalCycle
public import Papers.arxiv_2611_05981.TimeLoop

/-!
# Uniform programs for an arbitrary number of attachments
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

variable {Γ Δ : World} {n m q : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {x : ∀ i, Assignment (n i)} {v u : ∀ i, Fin (n i)} {c : ∀ i, Fin (m i)}
  {d e : ∀ i, Plan (n i) (m i)} {U W : ∀ i, Finset (Fin (n i))}
  {o : ∀ i, Option (Plan (n i) (m i))} {b : ℕ}

theorem Indexed.bounds (h : Indexed Γ F x) (hs : Time.Small Γ q)
    (he : ∀ i, Ready (F i) (x i) (v i) b (q i) (d i)) : Fits Γ d := by
  have hb := (Time.Small.const Γ 1).add (hs.mul (.const _ (max 1 b)))
  have hl : Fits Γ (fun i ↦ (d i).flips) := by
    refine Fits.list (hb.mono ?_) fun ρ a _ ↦ fits_key (h.vars.along ρ) a
    intro i
    rw [← List.toFinset_card_of_nodup (he i).script.nodup]
    exact (he i).size
  have hj : Fits Γ (fun i ↦ (d i).jobs) := by
    refine fits_keys h.clauses (hb.mono fun i ↦ ?_)
    exact (Nat.le_succ _).trans ((he i).script.size.le.trans (he i).size)
  exact hl.pair hj

theorem Indexed.step (h : Indexed Γ F x) (b : ℕ) (ho : Fast Γ o) :
    Fast Γ (fun i ↦ tick (F i) (x i) b (o i)) := by
  refine ho.casesOption ?_ ?_
  · intro Δ ρ hn
    exact (Fast.none Δ (fun i ↦ Plan (n (ρ i)) (m (ρ i)))).congr fun i ↦ by simp [tick, hn]
  · intro Δ ρ a ha he
    refine ((h.along ρ).pending ha).casesOption ?_ ?_
    · intro Θ σ hn
      exact (ha.along σ).some.congr fun i ↦ by simp only [he, tick, hn]
    · intro Θ σ z hz hp
      exact (((h.along ρ).along σ).extend b (ha.along σ) hz.snd).congr fun i ↦ by
        simp only [he, tick, hp]

theorem Indexed.returnPath (h : Indexed Γ F x) (ho : Fast Γ o) :
    Fast Γ (fun i ↦ finish (F i) (x i) (o i)) := by
  refine ho.casesOption ?_ ?_
  · intro Δ ρ hn
    exact (Fast.none Δ (fun i ↦ List (Fin (n (ρ i))))).congr fun i ↦ by simp [finish, hn]
  · intro Δ ρ a ha he
    refine ((h.along ρ).pending ha).casesOption ?_ ?_
    · intro Θ σ hn
      exact ((fields ha).fst.along σ).some.congr fun i ↦ by simp [he, finish, hn]
    · intro Θ σ z _ hp
      exact (Fast.none Θ (fun i ↦ List (Fin (n (ρ (σ i)))))).congr fun i ↦ by
        simp [he, finish, hp]

theorem Indexed.program (h : Indexed Γ F x) (b : ℕ) (hv : Fast Γ v) (hq : Fast Γ q) :
    Fast Γ (fun i ↦ (explore (F i) (x i) (build (F i)) b (q i) (base (m i) (v i))).map
      Plan.flips) := by
  let a (i : Γ) := some (base (m i) (v i))
  have ht : Fast Γ (fun i ↦ (tick (F i) (x i) b)^[q i] (a i)) := by
    refine hq.loop (fun i j ↦ (tick (F i) (x i) b)^[j] (a i)) (start m hv).some ?_ ?_
    · intro Δ ρ j hj
      refine Fits.option ?_
      intro Θ σ e he
      have hs := (hq.small.along ρ).mono hj
      exact ((h.along ρ).along σ).bounds (hs.along σ)
        (v := fun i ↦ v (ρ (σ i))) (b := b) fun i ↦ ready_iterate (he i)
    · intro Δ ρ j _ _ hs
      exact ((h.along ρ).step b hs).congr fun _ ↦ (Function.iterate_succ_apply' ..).symm
  exact (h.returnPath ht).congr fun _ ↦ iterate_eq ..

end

end

end Papers.arxiv_2611_05981.LocalTime
