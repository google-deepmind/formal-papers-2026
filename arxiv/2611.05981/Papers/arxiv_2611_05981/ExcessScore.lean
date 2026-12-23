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

public import Papers.arxiv_2611_05981.ObstructionRoots

/-!
# Counting incidences beyond the first in a restricted formula
-/

namespace Papers.arxiv_2611_05981.Excess

public section

noncomputable section

open Finset Real Obstruction Augmentation

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}
  {F : Formula n m} {A B S : Finset (Fin n)} {a z : ℝ} {c : Clause n} {j : ℕ}

/-- The contribution of one scope to the number of incidences beyond the first. -/
@[expose] def surplus (U S : Finset (Fin n)) : ℕ := (S ∩ U).card - 1

/-- The total over an arbitrary set of occurrences. -/
@[expose] def tally (F : Formula n m) (I : Finset (Fin m)) (U : Finset (Fin n)) :=
  ∑ i ∈ I, surplus U (F i).vars

/-- The total of the restricted formula, before subtracting the size of a tree. -/
@[expose] def total (F : Formula n m) (U : Finset (Fin n)) := tally F univ U

/-- The contributions from clauses whose unique true literal belongs to U. -/
@[expose] def forced (F : Formula n m) (x : Assignment n) (U : Finset (Fin n)) :=
  tally F (forcing F x U) U

/-- A witness to excessive incidence. The lower bound on forced incidences is
implied by a connected system of forcing trees with all parents in U. -/
structure Dense (b : ℕ) (U : Finset (Fin n)) (F : Formula n m) (x : Assignment n) : Prop where
  pos : 0 < U.card
  connected : U.card - 1 ≤ forced F x U
  high : U.card - 1 + b ≤ total F U

theorem mem_forcing {i : Fin m} : i ∈ forcing F x U ↔ supported U x (F i) := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

theorem forcing_mono (h : U ⊆ A) : forcing F x U ⊆ forcing F x A := by
  intro i hi
  obtain ⟨u, hu, hf⟩ := mem_forcing.mp hi
  exact mem_forcing.mpr ⟨u, h hu, hf⟩

theorem surplus_mono (h : U ⊆ A) : surplus U S ≤ surplus A S :=
  Nat.sub_le_sub_right (card_le_card (inter_subset_inter (Subset.refl _) h)) _

theorem tally_mono (h : U ⊆ A) (g : I ⊆ J) : tally F I U ≤ tally F J A :=
  le_trans (sum_le_sum_of_subset g) (sum_le_sum fun _ _ ↦ surplus_mono h)

theorem total_mono (h : U ⊆ A) : total F U ≤ total F A :=
  tally_mono h (Subset.refl _)

theorem forced_mono (h : U ⊆ A) : forced F x U ≤ forced F x A :=
  tally_mono h (forcing_mono h)

theorem tally_split (F : Formula n m) (I : Finset (Fin m)) (U : Finset (Fin n)) :
    tally F I U + tally F Iᶜ U = total F U := sum_add_sum_compl I _

theorem forced_le (F : Formula n m) (x : Assignment n) (U : Finset (Fin n)) :
    forced F x U ≤ total F U := tally_mono (Subset.refl _) (subset_univ _)

end

end

end Papers.arxiv_2611_05981.Excess
