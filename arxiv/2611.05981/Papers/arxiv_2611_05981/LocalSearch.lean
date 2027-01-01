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

public import Papers.arxiv_2611_05981.LocalPlan

/-!
# Unrolling the bounded branch search at fixed width
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

variable {Γ Δ : World} {n m q : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {x : ∀ i, Assignment (n i)} {v u : ∀ i, Fin (n i)} {c : ∀ i, Fin (m i)}
  {d e : ∀ i, Plan (n i) (m i)} {U W : ∀ i, Finset (Fin (n i))}

theorem Indexed.grow (h : Indexed Γ F x) (b : ℕ) (hd : Fast Γ d) :
    Fast Γ (fun i ↦ Looseness.grow (F i) (x i) (build (F i)) b (d i)) := by
  induction b generalizing Γ with
  | zero =>
    refine (h.pending hd).casesOption ?_ ?_
    · intro Δ ρ he
      exact (hd.along ρ).singleton.congr fun i ↦ (grow_done (he i) _).symm
    · intro Δ ρ z _ he
      exact (Fast.nil Δ (fun i ↦ Plan (n (ρ i)) (m (ρ i)))).congr fun i ↦ by
        simp [Looseness.grow, he]
  | succ b ih =>
    refine (h.pending hd).casesOption ?_ ?_
    · intro Δ ρ he
      exact (hd.along ρ).singleton.congr fun i ↦ (grow_done (he i) _).symm
    · intro Δ ρ z hz he
      have ht := (h.along ρ).clause hz.snd
      have hu := (ht.fst.diff (planVars (hd.along ρ))).sorted
      have ha := hu.flatMap (fun i u ↦ Looseness.grow (F (ρ i)) (x (ρ i)) (build (F (ρ i))) b
        ((d (ρ i)).push u (z i).2)) fun σ _ hw _ ↦ ih ((h.along ρ).along σ)
          (push ((hd.along ρ).along σ) hw (hz.snd.along σ))
      exact ha.congr fun i ↦ by simp only [Looseness.grow, he]

theorem Indexed.full (h : Indexed Γ F x) (b : ℕ) (hu : Fast Γ U) (hc : Fast Γ c) :
    Fast Γ (fun i ↦ Looseness.full (F i) (x i) (build (F i)) b (U i) (c i)) := by
  have he := (h.children hc).flatMap (fun i u ↦ Looseness.grow (F i) (x i) (build (F i))
    (b - 1) (base (m i) u)) fun ρ _ hv _ ↦
      (h.along ρ).grow (b - 1) (start (fun i ↦ m (ρ i)) hv)
  exact he.find? _ fun ρ _ hd _ ↦ (h.along ρ).check (hu.along ρ) (planVars hd)

theorem Indexed.leaf (h : Indexed Γ F x) (hu : Fast Γ U) (hc : Fast Γ c) :
    Fast Γ (fun i ↦ Looseness.leaf (F i) (x i) (build (F i)) (U i) (c i)) :=
  (h.children hc).find? _ fun ρ _ hv _ ↦ (h.along ρ).check (hu.along ρ) hv.single

theorem Indexed.extend (h : Indexed Γ F x) (b : ℕ) (hd : Fast Γ d) (hc : Fast Γ c) :
    Fast Γ (fun i ↦ Looseness.extend (F i) (x i) (build (F i)) b (d i) (c i)) := by
  refine (h.full b (planVars hd) hc).casesOption ?_ ?_
  · intro Δ ρ hn
    have ht := (h.leaf (planVars hd) hc).along ρ
    have he := ht.mapOption (fun i u ↦ (d (ρ i)).push u (c (ρ i))) fun σ _ hu _ ↦
      push ((hd.along ρ).along σ) hu ((hc.along ρ).along σ)
    exact he.congr fun i ↦ by simp only [Looseness.extend, hn]
  · intro Δ ρ e he hs
    exact (graft (hd.along ρ) (hc.along ρ) he).some.congr fun i ↦ by
      simp only [Looseness.extend, hs]

end

end

end Papers.arxiv_2611_05981.LocalTime
