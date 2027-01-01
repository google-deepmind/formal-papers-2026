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

public import Papers.arxiv_2611_05981.LocalLookup

/-!
# Machine instructions on plans and pending occurrences
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

/-- Two list registers, one preserving flip order and one sorted by occurrence. -/
scoped instance {n m : ℕ} : Store (Plan n m) := ⟨fun d ↦ code (d.flips, d.jobs)⟩

variable {Γ Δ : World} {n m q : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {x : ∀ i, Assignment (n i)} {v u : ∀ i, Fin (n i)} {c : ∀ i, Fin (m i)}
  {d e : ∀ i, Plan (n i) (m i)} {U W : ∀ i, Finset (Fin (n i))}

theorem fields (hd : Fast Γ d) :
    Fast Γ (fun i ↦ ((d i).flips, (d i).jobs)) := hd

theorem planVars (hd : Fast Γ d) : Fast Γ (fun i ↦ (d i).vars) :=
  (fields hd).fst.asSet

theorem start (m : Γ → ℕ) (hv : Fast Γ v) : Fast Γ (fun i ↦ base (m i) (v i)) :=
  hv.singleton.pair (Fast.emptySet Γ (fun i ↦ Fin (m i)))

theorem push (hd : Fast Γ d) (hu : Fast Γ u) (hc : Fast Γ c) :
    Fast Γ (fun i ↦ (d i).push (u i) (c i)) :=
  (hu.cons (fields hd).fst).pair (hc.insert (fields hd).snd)

theorem graft (hd : Fast Γ d) (hc : Fast Γ c) (he : Fast Γ e) :
    Fast Γ (fun i ↦ (d i).graft (c i) (e i)) :=
  ((fields he).fst.append (fields hd).fst).pair
    (hc.insert ((fields he).snd.union (fields hd).snd))

theorem Indexed.todo (h : Indexed Γ F x) (hd : Fast Γ d) :
    Fast Γ (fun i ↦ Looseness.todo (F i) (x i) (build (F i)) (d i)) := by
  unfold Looseness.todo
  refine (planVars hd).biUnion _ ?_
  intro Δ ρ p hp _
  have hi := ((h.along ρ).var hp).asSet.diff ((fields hd).snd.along ρ)
  refine (hi.filterSet (fun i c ↦ Forces (F (ρ i) c) (x (ρ i)) (p i)) ?_).image _ ?_
  · intro Θ σ c hc _
    exact ((h.along ρ).along σ).forces hc (hp.along σ)
  · intro Θ σ c hc _
    exact ((hp.along σ).pair hc).lex

theorem Indexed.pending (h : Indexed Γ F x) (hd : Fast Γ d) :
    Fast Γ (fun i ↦ Looseness.pending (F i) (x i) (build (F i)) (d i)) := by
  have he := h.todo hd
  refine he.nonempty.branch ?_ ?_
  · intro Δ ρ hp
    exact ((he.along ρ).min' hp).unlex.some.congr fun i ↦ by
      simp only [Looseness.pending, hp, ↓reduceDIte]
  · intro Δ ρ hp
    exact (Fast.none Δ (fun i ↦ Fin (n (ρ i)) × Fin (m (ρ i)))).congr fun i ↦ by
      simp only [Looseness.pending, hp, ↓reduceDIte]

end

end

end Papers.arxiv_2611_05981.LocalTime
