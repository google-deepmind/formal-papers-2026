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

public import Papers.arxiv_2611_05981.GraphLoss

/-!
# Upper expectations for two successive asymptotic limits
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter
open scoped Topology

variable {A : Type} {l : Filter A} {f : A → ℝ} {a b α : ℝ} {d K t M : ℕ}

theorem UpperLimit.lower [l.NeBot] (h : UpperLimit l f a) (hp : ∀ i, b ≤ f i) :
    b ≤ a := by
  by_contra! hh
  obtain ⟨i, hi⟩ := (h b hh).exists
  exact hi.not_ge (hp i)

theorem limsup_mem [l.NeBot] (h : ∀ i, f i ∈ Set.Icc a b) : limsup f l ∈ Set.Icc a b :=
  ⟨(UpperLimit.bounded fun i ↦ (h i).2).lower (fun i ↦ (h i).1),
    (UpperLimit.of_le_of_tendsto tendsto_const_nhds
      fun i ↦ (h i).2).limsup_le (fun i ↦ (h i).1)⟩

theorem UpperLimit.unshift {g : Index → ℝ} {j : ℕ}
    (h : UpperLimit (density α) (fun i ↦ g (more j i)) b) : UpperLimit (density α) g b := by
  intro c hc
  rw [← map_more α j, eventually_map]
  exact h c hc

theorem rooted_upper (K : ℕ) {u : ∀ i, Graph d i → Vertex d i → ℝ} {g : ℕ → ℝ}
    (hf : ∀ i F v, |u i F v| ≤ b)
    (hg : ∀ j ∈ range K, UpperLimit (density α) (fun i ↦ slice d i j (u (more 1 i))) (g j)) :
    UpperLimit (density α) (fun i ↦ rooted d i (u i))
      (tail ((d + 1) * α) K * b +
        ∑ j ∈ range K, pois ((d + 1) * α) j * g j) := by
  refine UpperLimit.unshift (j := 1) ?_
  simp only [rooted_eq]
  exact combine_upper d K (f := fun i j ↦ slice d i j (u (more 1 i)))
    (fun i j ↦ (le_abs_self _).trans (slice_bound _ (hf (more 1 i)))) hg

/-- Upper expectation at fixed maximum number M of pins. -/
@[expose] def upperGraph (d K t : ℕ) (α : ℝ) (M : ℕ) :=
  limsup (pinnedGraph d K t (Nat.succ_pos M)) (density α)

/-- The asymptotic pinned discrepancy with free references cut off at degree K. -/
@[expose] def upperPinned (d K t : ℕ) (α : ℝ) :=
  limsup (upperGraph d K t α) atTop

theorem upperGraph_mem (hd : 0 < d) (hα : 0 ≤ α) (K t M : ℕ) :
    upperGraph d K t α M ∈ Set.Icc (0 : ℝ) 2 := by
  have := density_live hα
  exact limsup_mem (pinnedGraph_mem hd K t (Nat.succ_pos M))

theorem upperPinned_mem (hd : 0 < d) (hα : 0 ≤ α) (K t : ℕ) :
    upperPinned d K t α ∈ Set.Icc (0 : ℝ) 2 :=
  limsup_mem (upperGraph_mem hd hα K t)

theorem to_upperGraph (hd : 0 < d) (α : ℝ) (K t M : ℕ) :
    UpperLimit (density α) (pinnedGraph d K t (Nat.succ_pos M)) (upperGraph d K t α M) :=
  UpperLimit.bounded fun i ↦ (pinnedGraph_mem hd _ _ _ i).2

theorem to_upperPinned (hd : 0 < d) (hα : 0 ≤ α) (K t : ℕ) :
    UpperLimit atTop (upperGraph d K t α) (upperPinned d K t α) :=
  UpperLimit.bounded fun M ↦ (upperGraph_mem hd hα K t M).2

/-- Graph average of the cavity inequality, retaining the entire degree tail separately. -/
theorem upperGraph_succ (hd : 2 ≤ d) (hα : 0 ≤ α)
    (hW : Window d ((d + 1) * α)) {L u : ℝ} (hL : 0 < L) (he : Enough d α L)
    (hu : u ∈ Set.Icc (0 : ℝ) (1 / 6)) (hU : u ≤ 1 / (64 * L ^ 2)) (K t M : ℕ) :
    upperGraph d K (t + 1) α M ≤ tail ((d + 1) * α) K * 2 +
      ∑ j ∈ range K, pois ((d + 1) * α) j *
        (8 * coeff d u j * upperGraph d K t α M + fixedLoss d j (M + 1) (floorAt K t)) := by
  have := density_live hα
  have h₁ : 0 < d := by omega
  refine UpperLimit.limsup_le ?_ (fun i ↦ (pinnedGraph_mem h₁ K (t + 1) (Nat.succ_pos M) i).1)
  refine rooted_upper K
    (u := fun i ↦ pinnedSite (positive d i.1) (Nat.succ_pos M) K (t + 1)) ?_ ?_
  · intro i F v
    have hh := pinnedSite_mem h₁ (positive d i.1) (Nat.succ_pos M) K (t + 1) F v
    exact (abs_of_nonneg hh.1).le.trans hh.2
  intro j hj
  exact slice_cavity hd _ (mem_range.mp hj) hW hL he hu hU (to_upperGraph h₁ α K t M)

end

end

end Papers.arxiv_2611_05981.GraphLaw
