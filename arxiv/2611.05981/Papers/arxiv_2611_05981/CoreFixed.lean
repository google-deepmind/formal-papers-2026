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

public import Papers.arxiv_2611_05981.CoreMeeting

/-!
# Uniform partner lists of a specified length
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

section

variable {A B : Type} [Fintype A] [Fintype B]

open scoped Classical in
/-- Distribution of a deterministic observation. -/
@[expose] def Dist.map (p : Dist A) (f : A → B) : Dist B where
  wt b := p.pr (fun a ↦ f a = b)
  pos _ := Dist.nonneg _ _
  total := by simpa only [Dist.all, true_and] using (p.partition (fun _ ↦ True) f).symm

theorem Dist.map_pr (p : Dist A) (f : A → B) (P : B → Prop) :
    (p.map f).pr P = p.pr (fun a ↦ P (f a)) := by
  classical
  rw [p.partition _ f]
  rw [pr, sum_filter]
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases hb : P b
  · rw [ite_eq_left hb]
    exact p.congr fun a ↦ ⟨fun h ↦ ⟨h.symm ▸ hb, h⟩, And.right⟩
  · rw [ite_eq_right hb]
    exact (p.zero (P := fun a ↦ P (f a) ∧ f a = b) fun _ h ↦ hb (h.2 ▸ h.1)).symm

/-- Uniform distribution on a finite nonempty type. -/
@[expose] def equal (A : Type) [Fintype A] [Nonempty A] : Dist A where
  wt _ := (Fintype.card A : ℝ)⁻¹
  pos _ := by positivity
  total := by simp [Fintype.card_ne_zero]

open scoped Classical in
theorem equal_pr (A : Type) [Fintype A] [Nonempty A] (P : A → Prop) :
    (equal A).pr P = ((univ.filter P).card : ℝ) / Fintype.card A := by
  simp [Dist.pr, equal, div_eq_mul_inv]

end

open PoissonSupport Augmentation

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}

/-- One uniformly chosen partner row of the surviving formula. -/
abbrev Mark (d : ℕ) (U : Finset (Fin n)) (v : Fin n) :=
  ↥(powersetCard d (U.erase v))

theorem marks (hd : d ≤ U.card - 1) (v : Fin n) : Nonempty (Mark d U v) := by
  have hh : d ≤ (U.erase v).card := by
    by_cases hv : v ∈ U
    · rwa [card_erase_of_mem hv]
    · rw [erase_eq_of_notMem hv]
      omega
  rw [← Fintype.card_pos_iff, Fintype.card_coe, card_powersetCard]
  exact Nat.choose_pos hh

/-- Forget that all partners belong to the surviving variables. -/
@[expose] def liftMark (e : Mark d U v) : Partners d v :=
  ⟨e.val, mem_powersetCard.mpr ⟨(mem_powersetCard.mp e.property).1.trans
    (erase_subset_erase _ (subset_univ _)), (mem_powersetCard.mp e.property).2⟩⟩

/-- Independent marks, with one position per surviving occurrence. -/
@[expose] def fixed (hd : d ≤ U.card - 1) (j : Fin n → ℕ) (v : Fin n) :=
  let := marks hd v
  (draw (fun _ : Fin (j v) ↦ equal (Mark d U v))).map
    (fun z ↦ profile (bag fun i ↦ liftMark (z i)))

theorem fixed_pr (hd : d ≤ U.card - 1) (j : Fin n → ℕ) (v : Fin n) (P : Row n → Prop) :
    let := marks hd v
    (fixed hd j v).pr P = (draw (fun _ : Fin (j v) ↦ equal (Mark d U v))).pr
      (fun z ↦ P (profile (bag fun i ↦ liftMark (z i)))) := Dist.map_pr _ _ _

theorem fixed_degree {j : ℕ} (z : Fin j → Mark d U v) :
    (profile (bag fun i ↦ liftMark (z i))).degree (U.erase v) = cap j := by
  have he : inside (U.erase v) (bag fun i ↦ liftMark (z i)) = bag fun i ↦ liftMark (z i) := by
    apply Multiset.filter_eq_self.mpr
    exact (bag_all _ _).mpr fun i ↦ (mem_powersetCard.mp (z i).property).1
  simp only [profile, he]
  simp [bag, Multiset.card_sum]

end

end

end Papers.arxiv_2611_05981.CoreLaw
