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

public import Papers.arxiv_2611_05981.PolySetOps

/-!
# Extrema, finite ranges and size bounds for subsets
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {s t : ∀ i, Finset (A i)} {x : ∀ i, A i} {l : ∀ i, List (A i)}
variable {n : Γ → ℕ}

theorem Fast.univFin (hn : Fast Γ n) :
    Fast Γ (fun i ↦ (univ : Finset (Fin (n i)))) :=
  hn.finRange.asSet.congr fun _ ↦ by ext; simp

theorem Fast.univBool (Γ : World) : Fast Γ (fun _ ↦ (univ : Finset Bool)) := by
  apply ((Fast.bit Γ false).insert (Fast.bit Γ true).single).congr
  intro i
  ext b
  cases b <;> simp

theorem Small.setFin (hn : Small Γ n) (t : ∀ i, Finset (Fin (n i))) : Fits Γ t := by
  apply Fits.set
  · exact hn.mono fun i ↦ by simpa using card_le_univ (t i)
  · intro Δ ρ a _
    exact (hn.along ρ).fin a

theorem Fast.ofSingle (h : Fast Γ (fun i ↦ ({x i} : Finset (A i)))) : Fast Γ x := by
  apply h.raw.head.congr
  intro i
  rw [code_val, code_multiset]
  simp only [singleton_val, Multiset.map_singleton, Multiset.sort_singleton]
  rfl

theorem Fast.optionSet {o : ∀ i, Option (A i)} (h : Fast Γ o) :
    Fast Γ (fun i ↦ (o i).toFinset) := by
  refine h.casesOption ?_ ?_
  · intro Δ ρ he
    exact (Fast.emptySet Δ (fun i ↦ A (ρ i))).congr fun i ↦ by simp [he]
  · intro Δ ρ a ha he
    exact ha.single.congr fun i ↦ by simp [he]

variable [∀ i, LinearOrder (A i)] [∀ i, Ordered (A i)]

theorem Fast.min' (hs : Fast Γ s) (h : ∀ i, (s i).Nonempty) :
    Fast Γ (fun i ↦ (s i).min' (h i)) := by
  classical
  have hc := hs.filterSet (fun i a ↦ ∀ b ∈ s i, a ≤ b) fun ρ a ha _ ↦
    (hs.along ρ).ball _ fun σ b hb _ ↦ (ha.along σ).le hb
  apply Fast.ofSingle
  exact hc.congr fun i ↦ by
    ext a
    rw [mem_filter, mem_singleton, eq_comm (a := a), min'_eq_iff]

theorem Fast.max' (hs : Fast Γ s) (h : ∀ i, (s i).Nonempty) :
    Fast Γ (fun i ↦ (s i).max' (h i)) := by
  classical
  have hc := hs.filterSet (fun i a ↦ ∀ b ∈ s i, b ≤ a) fun ρ a ha _ ↦
    (hs.along ρ).ball _ fun σ b hb _ ↦ hb.le (ha.along σ)
  apply Fast.ofSingle
  exact hc.congr fun i ↦ by
    ext a
    rw [mem_filter, mem_singleton, eq_comm (a := a), max'_eq_iff]

theorem Fast.least (hs : Fast Γ s) :
    Fast Γ (fun i ↦ if h : (s i).Nonempty then Option.some ((s i).min' h) else Option.none) := by
  refine hs.nonempty.branch ?_ ?_
  · intro Δ ρ h
    exact ((hs.along ρ).min' h).some.congr fun i ↦ by simp [h]
  · intro Δ ρ h
    exact (Fast.none Δ (fun i ↦ A (ρ i))).congr fun i ↦ by simp [h]

end

end

end Papers.arxiv_2611_05981.Time
