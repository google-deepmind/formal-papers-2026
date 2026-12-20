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

public import Papers.arxiv_2611_05981.CoreMarks
import Mathlib.Tactic.Linarith

/-!
# Conditioning on the retained rows
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open Augmentation

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}

variable {j : Fin n → ℕ}

/-- The number of surviving labels at each vertex, with zero for
vertices outside the retained set. -/
structure Counts (U H : Finset (Fin n)) (j : Fin n → ℕ) : Prop where
  live : ∀ i, 0 < j i ↔ i ∈ U
  single : ∀ i, j i = 1 ↔ i ∈ H

theorem Counts.sub (h : Counts U H j) : H ⊆ U := by
  intro i hi
  rw [← h.live i, (h.single i).mpr hi]
  decide

/-- The observed table at a vertex comes from a retained list. -/
@[expose] def Realized (d : ℕ) (U : Finset (Fin n)) (j : Fin n → ℕ) (i : Fin n)
    (y : Row n) :=
  ∃ z : Fin (j i) → Mark d U i, y = profile (bag fun t ↦ liftMark (z t))

theorem Realized.degree_eq {y : Row n} (h : Realized d U j v y) :
    y.degree (U.erase v) = cap (j v) := by
  obtain ⟨z, rfl⟩ := h
  exact fixed_degree _

theorem Realized.empty {y : Row n} (h : Realized d U j v y) (he : j v = 0)
    (V : Finset (Fin n)) : y.degree V = 0 := by
  obtain ⟨z, rfl⟩ := h
  have hx : (bag fun t ↦ liftMark (z t)) = 0 := by
    rw [← Multiset.card_eq_zero]
    simp [bag, he]
  simp [hx, profile, inside, cap_zero]

theorem Counts.cell (h : Counts U H j) (ht : ∀ i, Realized d U j i (r i)) :
    Cell (actual n) U H r := by
  refine (CoreLaw.cell h.sub).mpr ⟨fun V hv i hi ↦ ?_, ?_⟩
  · by_contra hn
    have he := (ht i).empty (Nat.eq_zero_of_not_pos (mt (h.live i).mp hn)) (V.erase i)
    exact (hv i (mem_sdiff.mpr ⟨hi, hn⟩)).ne he.symm
  · intro i hi
    simp only [actual, category, (ht i).degree_eq, cap_one, h.single, iff_self, and_true]
    exact Fin.pos_iff_ne_zero.mpr (mt (cap_zero _).mp ((h.live i).mpr hi).ne')

theorem realized_pr (hd : d ≤ U.card - 1) (j : Fin n → ℕ) (v : Fin n) :
    (fixed hd j v).pr (Realized d U j v) = 1 := by
  rw [fixed_pr]
  exact (Dist.congr _ (Q := fun _ ↦ True) fun z ↦ iff_true_intro ⟨z, rfl⟩).trans (Dist.all _)

theorem Counts.certain (h : Counts U H j) (hd : d ≤ U.card - 1) :
    (draw (fixed hd j)).pr (Cell (actual n) U H) = 1 := by
  have ht := tests (fixed hd j) univ (Realized d U j)
  simp only [realized_pr, prod_const_one, mem_univ, forall_const] at ht
  exact le_antisymm (Dist.le_one _ _) (ht.ge.trans
    ((draw (fixed hd j)).mono fun _ he ↦ h.cell he))

theorem Dist.restrict {A : Type} [Fintype A] {p : Dist A} {Q : A → Prop}
    (h : p.pr Q = 1) (P : A → Prop) : p.pr P = p.pr (fun x ↦ P x ∧ Q x) := by
  have ht := p.split (fun _ ↦ True) Q
  simp only [Dist.all, true_and, h] at ht
  have he := p.mono (P := fun x ↦ P x ∧ ¬Q x) (Q := fun x ↦ ¬Q x) fun _ ha ↦ ha.2
  exact le_antisymm (by rw [p.split P Q]; linarith only [ht, he])
    (p.mono fun _ ha ↦ ha.1)

end

end

end Papers.arxiv_2611_05981.CoreLaw
