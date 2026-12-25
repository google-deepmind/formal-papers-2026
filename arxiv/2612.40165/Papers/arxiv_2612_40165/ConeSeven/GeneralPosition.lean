/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.ProjectedCube

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# General position by successive row perturbations

At each stage the old forms have at most six common zeros on a nonzero
vector. For each six of them choose one nonzero vector in their common
kernel. Requiring the new form to avoid zero there is an open dense
condition on one row. The exceptional case of zero anchor vector is
already covered by the triangular recurrence.
-/

open Set Filter Topology Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN.GeneralPosition

variable {r : ℕ} {P : Params r} {k : ℕ}

/-- The six anchors and the chain coordinates through index `k`. -/
def old (r k : ℕ) : Finset (Index r) :=
  (Finset.univ.filter fun i : Chain r => i.val ≤ k).disjSum Finset.univ

@[simp] theorem mem_old_left (i : Chain r) :
    Sum.inl i ∈ old r k ↔ i.val ≤ k := by simp [old]

@[simp] theorem mem_old_right (j : Fin 6) : Sum.inr j ∈ old r k := by simp [old]

theorem old_zero (r : ℕ) : (old r 0).card = 7 := by
  have he : (Finset.univ.filter fun i : Chain r => i.val ≤ 0) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero, Finset.mem_singleton]
    exact ⟨fun h => Fin.ext h, by rintro rfl; rfl⟩
  rw [old, he]
  simp

theorem old_all (r : ℕ) : old r r = Finset.univ := by
  ext i
  cases i with
  | inl i => simp [Nat.le_of_lt_succ i.isLt]
  | inr j => simp

theorem old_succ (i : Fin r) : old r (i.val + 1) = insert (.inl i.succ) (old r i.val) := by
  ext j
  cases j with
  | inl j =>
    simp [Fin.ext_iff]
    omega
  | inr j => simp

/-- The anchor vectors and the first chain coordinate form a basis. -/
theorem old_spans (P : Params r) (s : Word r) {x : Y}
    (h : ∀ i ∈ old r k, value P s x i = 0) : x = 0 := by
  ext i
  cases i using Fin.cases with
  | zero => exact h (.inl 0) (by simp)
  | succ j => exact h (.inr j) (by simp)

/-- No nonzero support direction vanishes on seven of the forms so far. -/
def Regular (P : Params r) (k : ℕ) : Prop :=
  ∀ s x, x ≠ 0 → (old r k ∩ zeroCoords (value P s x)).card < 7

theorem regular_zero (P : Params r) : Regular P 0 := by
  intro s x hx
  rw [← old_zero r]
  apply Finset.card_lt_card
  refine ⟨Finset.inter_subset_left, fun h => hx (old_spans (k := 0) P s fun i hi => ?_)⟩
  exact (mem_zeroCoords _ _).mp (Finset.mem_inter.mp (h hi)).2

/-- Adding a form which is nonzero somewhere on each sixfold kernel
preserves the sevenfold independence property. -/
theorem regular_step {i : Fin r} (h : Regular P i.val)
    (ht : ∀ s (S : Finset (Index r)), S ⊆ old r i.val → S.card = 6 →
      ∃ y, (∀ j ∈ S, value P s y j = 0) ∧ value P s y (.inl i.succ) ≠ 0) :
    Regular P (i.val + 1) := by
  intro s x hx
  let S := old r i.val ∩ zeroCoords (value P s x)
  have hc : S.card < 7 := h s x hx
  have hs : S ⊆ old r i.val := Finset.inter_subset_left
  have hz (a) (ha : a ∈ S) : value P s x a = 0 :=
    (mem_zeroCoords _ _).mp (Finset.mem_inter.mp ha).2
  rw [old_succ]
  by_cases hn : value P s x (.inl i.succ) = 0
  · rw [Finset.insert_inter_of_mem ((mem_zeroCoords _ _).mpr hn)]
    change (insert (.inl i.succ) S).card < 7
    have hu := Finset.card_insert_le (.inl i.succ) S
    by_contra hb
    obtain ⟨y, hy, hv⟩ := ht s S hs (by omega)
    apply hx
    apply old_spans (k := i.val) P s
    intro a ha
    by_contra hax
    let w := value P s y a • x - value P s x a • y
    have hw : w ≠ 0 := by
      intro hw0
      have he : value P s w (.inl i.succ) = 0 := hw0 ▸ (form P s (.inl i.succ)).map_zero
      rw [show w = _ from rfl, value_sub, value_smul, value_smul, hn, mul_zero, zero_sub] at he
      exact (neg_ne_zero.mpr (mul_ne_zero hax hv)) he
    have ht' : insert a S ⊆ old r i.val ∩ zeroCoords (value P s w) := by
      intro j hj
      rw [Finset.mem_inter, mem_zeroCoords, show w = _ from rfl, value_sub, value_smul, value_smul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨ha, sub_eq_zero.mpr (mul_comm _ _)⟩
      exact ⟨hs hj, by rw [hz j hj, hy j hj, mul_zero, mul_zero, sub_zero]⟩
    have hcard := (Finset.card_le_card ht').trans_lt (h s w hw)
    rw [Finset.card_insert_of_notMem (fun had => hax (hz a had))] at hcard
    omega
  · rw [Finset.insert_inter_of_notMem (mt (mem_zeroCoords _ _).mp hn)]
    exact hc

/-- Any six forms have a common nonzero vector in dimension seven. -/
theorem common_kernel (P : Params r) (s : Word r) (S : Finset (Index r))
    (hS : S.card = 6) : ∃ y : Y, y ≠ 0 ∧ ∀ j ∈ S, value P s y j = 0 := by
  let L : Y →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun j => form P s j.val
  have hn : L.ker ≠ ⊥ := by
    intro h
    have hi := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp [Y, hS] at hi
  obtain ⟨y, hy, hy'⟩ := (Submodule.ne_bot_iff L.ker).mp hn
  exact ⟨y, hy', fun j hj => congrFun (LinearMap.mem_ker.mp hy) ⟨j, hj⟩⟩

end Cubical.ConeSeven.AKN.GeneralPosition

end
end Papers.arxiv_2612_40165
