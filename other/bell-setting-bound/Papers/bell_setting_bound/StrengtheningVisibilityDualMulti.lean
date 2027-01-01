module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "How Many Measurement Settings Can Quantum Nonlocality Require?",
Hexagon 2612.03323v1 (2026), https://hexagonmath.org/2612.03323v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/bell-setting-bound/tree/ab18fec137d1681a56a7152df98a306f79330061
-/

public import Papers.bell_setting_bound.StrengtheningVisibilityDualTwo

/-!
# StrengtheningVisibilityDualMulti

Part of the Lean 4 formalization of `other/bell-setting-bound` (Hexagon `2612.03323v1`).
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-! #### Part 4B: Dual Bell Optimality for ALL `X ≥ 3, A ≥ 2` -/

section DualMulti

variable {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]

/-- Deleted bottleneck setting `y₀ = L₀` for `X ≥ 3, A ≥ 2`. -/
noncomputable def y0DualMulti (hX : 3 ≤ X) (hA : 2 ≤ A) : Fin (settingBound X A) :=
  equivMulti hX hA (Sum.inl ⟨0, by omega⟩)

/-- Anchor setting `C₀ = {0} ∈ S = univ.erase L₀` for `X ≥ 3, A ≥ 2`. -/
noncomputable def yStarDualMulti (hX : 3 ≤ X) (hA : 2 ≤ A) :
    Finset.univ.erase (y0DualMulti hX hA) :=
  ⟨equivMulti hX hA (Sum.inr (zeroUncovered hX hA)), by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    cases (equivMulti hX hA).injective h⟩

/-- Unique string `α† = (0, ..., 0, 1) ∈ L₀ ∩ Ω₀`. -/
def alphaDagger (hX : 3 ≤ X) (hA : 2 ≤ A) : Fin X → Fin A :=
  linePoint hX hA ⟨0, by omega⟩ ⟨0, by omega⟩

lemma alphaDagger_apply (hX : 3 ≤ X) (hA : 2 ≤ A) (j : Fin X) :
    alphaDagger hX hA j = if j.val = X - 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by
  unfold alphaDagger linePoint
  have hp0 : predFin hX ⟨0, by omega⟩ = ⟨X - 1, by omega⟩ := Fin.ext (predFin_val_zero hX)
  rw [hp0]
  by_cases hj0 : j = ⟨0, by omega⟩
  · subst hj0
    have hne : (0 : ℕ) ≠ X - 1 := by omega
    simp [hne]
  · simp only [hj0, ↓reduceIte]
    by_cases hjL : j = ⟨X - 1, by omega⟩
    · subst hjL; simp
    · have hne : j.val ≠ X - 1 := fun hv => hjL (Fin.ext hv)
      simp [hjL, hne]

/-- Target adjacent uncovered singleton `C' ⊆ Ω₀` merged with `α†` in Theorem 13 (Part 2). -/
def dualMultiTargetVec (_hX : 3 ≤ X) (hA : 2 ≤ A) : Fin X → Fin A :=
  if h3 : X = 3 then
    if hA3 : 3 ≤ A then
      fun j =>
        if j.val = 1 then ⟨2, by omega⟩
        else if j.val = 2 then ⟨1, by omega⟩
        else ⟨0, by omega⟩
    else fun _ => ⟨0, by omega⟩
  else
    fun j => if j.val = 1 ∨ j.val = X - 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩

omit [NeZero X] in
lemma dualMultiTargetVec_uncovered (hX : 3 ≤ X) (hA : 2 ≤ A) :
    ∀ i : Fin X, ¬ inLine hX hA i (dualMultiTargetVec hX hA) := by
  intro i hi
  unfold dualMultiTargetVec at hi
  split_ifs at hi with h3 hA3
  · -- `X = 3, A ≥ 3`: `(0, 2, 1)`
    rcases hi with ⟨hpred, hrest⟩
    by_cases hi0 : i.val = 0
    · have hj1 : (⟨1, by omega⟩ : Fin X) ≠ i := fun h => by
        have hv : 1 = i.val := congrArg Fin.val h; omega
      have hj1p : (⟨1, by omega⟩ : Fin X) ≠ predFin hX i := by
        have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]
        intro h
        have hv : 1 = (predFin hX ⟨0, by omega⟩).val := congrArg Fin.val h
        rw [predFin_val_zero hX] at hv
        omega
      have h0 := hrest ⟨1, by omega⟩ hj1 hj1p
      have hv := congrArg Fin.val h0
      simp at hv
    · by_cases hi1 : i.val = 1
      · have hp : (predFin hX i).val = 0 := by rw [predFin_val_pos hX (i := i) (by omega)]; omega
        have hv := congrArg Fin.val hpred
        simp [hp] at hv
      · have hi2 : i.val = 2 := by omega
        have hp : (predFin hX i).val = 1 := by rw [predFin_val_pos hX (i := i) (by omega)]; omega
        have hv := congrArg Fin.val hpred
        simp [hp] at hv
  · -- `X = 3, A = 2`: `(0, 0, 0)`
    have hv := congrArg Fin.val hi.1
    simp at hv
  · -- `X ≥ 4`: `(0, 1, 0, ..., 0, 1)`
    have hX4 : 4 ≤ X := by omega
    rcases hi with ⟨hpred, hrest⟩
    by_cases hi0 : i.val = 0
    · have hj1 : (⟨1, by omega⟩ : Fin X) ≠ i := fun h => by
        have hv : 1 = i.val := congrArg Fin.val h; omega
      have hj1p : (⟨1, by omega⟩ : Fin X) ≠ predFin hX i := by
        have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]; intro h
        have hv : 1 = (predFin hX ⟨0, by omega⟩).val := congrArg Fin.val h
        rw [predFin_val_zero hX] at hv; omega
      have h0 := hrest ⟨1, by omega⟩ hj1 hj1p
      have hv := congrArg Fin.val h0
      simp at hv
    · by_cases hi1 : i.val = 1
      · have hp : (predFin hX i).val = 0 := by rw [predFin_val_pos hX (i := i) (by omega)]; omega
        have hne : (predFin hX i).val ≠ 1 ∧ (predFin hX i).val ≠ X - 1 := by omega
        have hv := congrArg Fin.val hpred
        simp [hne.1, hne.2] at hv
      · by_cases hi2 : i.val = 2
        · have hjL : (⟨X - 1, by omega⟩ : Fin X) ≠ i := fun h => by
            have hv : X - 1 = i.val := congrArg Fin.val h; omega
          have hjLp : (⟨X - 1, by omega⟩ : Fin X) ≠ predFin hX i := by
            intro h
            have hv : X - 1 = (predFin hX i).val := congrArg Fin.val h
            rw [predFin_val_pos hX (i := i) (by omega)] at hv; omega
          have h0 := hrest ⟨X - 1, by omega⟩ hjL hjLp
          have hv := congrArg Fin.val h0
          simp at hv
        · have hp : (predFin hX i).val = i.val - 1 := predFin_val_pos hX (i := i) (by omega)
          have hne : (predFin hX i).val ≠ 1 ∧ (predFin hX i).val ≠ X - 1 := by omega
          have hv := congrArg Fin.val hpred
          simp [hne.1, hne.2] at hv

/-- Auxiliary definition `dualMultiTarget` in `StrengtheningVisibilityDualMulti`. -/
def dualMultiTarget (hX : 3 ≤ X) (hA : 2 ≤ A) : UncoveredSing X A hX hA :=
  ⟨dualMultiTargetVec hX hA, dualMultiTargetVec_uncovered hX hA⟩

/-- Coordinatewise membership predicate defining the merged dual cell `C' ∪ {α†}`. -/
def inTarget (_hX : 3 ≤ X) (_hA : 2 ≤ A) (j : Fin X) (a : Fin A) : Prop :=
  if X = 3 then
    if 3 ≤ A then
      if j.val = 1 then a.val = 0 ∨ a.val = 2
      else if j.val = 2 then a.val = 1
      else a.val = 0
    else
      if j.val = 2 then True else a.val = 0
  else
    if j.val = 1 then a.val = 0 ∨ a.val = 1
    else if j.val = X - 1 then a.val = 1
    else a.val = 0

instance (hX : 3 ≤ X) (hA : 2 ≤ A) (j : Fin X) (a : Fin A) :
    Decidable (inTarget hX hA j a) := by
  unfold inTarget; infer_instance

omit [NeZero X] in
lemma dualMultiTarget_mem_inTarget (hX : 3 ≤ X) (hA : 2 ≤ A) (j : Fin X) :
    inTarget hX hA j ((dualMultiTarget hX hA).val j) := by
  unfold dualMultiTarget dualMultiTargetVec inTarget
  by_cases h3 : X = 3
  · by_cases hA3 : 3 ≤ A
    · simp only [h3, hA3, ↓reduceIte, dite_true]
      by_cases hj1 : j.val = 1
      · simp only [hj1, ↓reduceIte]; right; trivial
      · by_cases hj2 : j.val = 2
        · simp only [hj2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        · simp only [hj1, hj2, ↓reduceIte]
    · simp only [h3, hA3, ↓reduceIte, dite_true, dite_false]
      by_cases hj2 : j.val = 2
      · simp only [hj2, ↓reduceIte]
      · simp only [hj2, ↓reduceIte]
  · simp only [h3, ↓reduceIte, dite_false]
    by_cases hj1 : j.val = 1
    · simp only [hj1, true_or, ↓reduceIte]; right; trivial
    · by_cases hjL : j.val = X - 1
      · have hX1 : X - 1 ≠ 1 := by omega
        simp only [hjL, hX1, or_true, ↓reduceIte]
      · simp only [hj1, hjL, or_self, ↓reduceIte]

lemma inTarget_forall_iff (hX : 3 ≤ X) (hA : 2 ≤ A) (α : Fin X → Fin A) :
    (∀ j : Fin X, inTarget hX hA j (α j)) ↔
      α = (dualMultiTarget hX hA).val ∨ α = alphaDagger hX hA := by
  constructor
  · intro hall
    unfold inTarget at hall
    by_cases h3 : X = 3
    · by_cases hA3 : 3 ≤ A
      · simp only [h3, hA3, ↓reduceIte] at hall
        have h1 := hall ⟨1, by omega⟩
        simp only [↓reduceIte] at h1
        rcases h1 with h10 | h12
        · right
          funext j; apply Fin.ext
          rw [alphaDagger_apply]
          have hj := hall j
          by_cases hj1 : j.val = 1
          · have hne : j.val ≠ X - 1 := by omega
            simp only [hne, ↓reduceIte]
            have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hjeq]; exact h10
          · by_cases hj2 : j.val = 2
            · have heqL : j.val = X - 1 := by omega
              simp only [hj2, ↓reduceIte] at hj
              simp only [heqL, ↓reduceIte]; exact hj
            · have hne : j.val ≠ X - 1 := by omega
              simp only [hj1, hj2, ↓reduceIte] at hj
              simp only [hne, ↓reduceIte]; exact hj
        · left
          funext j; apply Fin.ext
          simp only [dualMultiTarget, dualMultiTargetVec, h3, hA3, dite_true]
          have hj := hall j
          by_cases hj1 : j.val = 1
          · simp only [hj1, ↓reduceIte]
            have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hjeq]; exact h12
          · by_cases hj2 : j.val = 2
            · simp only [hj2, ↓reduceIte] at hj ⊢; exact hj
            · simp only [hj1, hj2, ↓reduceIte] at hj ⊢; exact hj
      · have hA2 : A = 2 := by omega
        simp only [h3, hA3, ↓reduceIte] at hall
        by_cases h20 : (α ⟨2, by omega⟩).val = 0
        · left
          funext j; apply Fin.ext
          simp only [dualMultiTarget, dualMultiTargetVec, h3, hA3, dite_true, dite_false]
          by_cases hj2 : j.val = 2
          · have hjeq : j = ⟨2, by omega⟩ := Fin.ext hj2
            rw [hjeq]; exact h20
          · have hj := hall j
            simp only [hj2, ↓reduceIte] at hj; exact hj
        · right
          funext j; apply Fin.ext
          rw [alphaDagger_apply]
          by_cases hj2 : j.val = 2
          · have heqL : j.val = X - 1 := by omega
            simp only [heqL, ↓reduceIte]
            have hjeq : j = ⟨2, by omega⟩ := Fin.ext hj2
            rw [hjeq]
            have hlt := (α ⟨2, by omega⟩).isLt
            omega
          · have hne : j.val ≠ X - 1 := by omega
            simp only [hne, ↓reduceIte]
            have hj := hall j
            simp only [hj2, ↓reduceIte] at hj; exact hj
    · have hX4 : 4 ≤ X := by omega
      simp only [h3, ↓reduceIte] at hall
      have h1 := hall ⟨1, by omega⟩
      simp only [↓reduceIte] at h1
      rcases h1 with h10 | h11
      · right
        funext j; apply Fin.ext
        rw [alphaDagger_apply]
        have hj := hall j
        by_cases hj1 : j.val = 1
        · have hne : j.val ≠ X - 1 := by omega
          simp only [hne, ↓reduceIte]
          have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hjeq]; exact h10
        · by_cases hjL : j.val = X - 1
          · have hX1 : X - 1 ≠ 1 := by omega
            simp only [hjL, hX1, ↓reduceIte] at hj ⊢; exact hj
          · simp only [hj1, hjL, ↓reduceIte] at hj ⊢; exact hj
      · left
        funext j; apply Fin.ext
        simp only [dualMultiTarget, dualMultiTargetVec, h3, dite_false]
        have hj := hall j
        by_cases hj1 : j.val = 1
        · simp only [hj1, true_or, ↓reduceIte]
          have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hjeq]; exact h11
        · by_cases hjL : j.val = X - 1
          · have hX1 : X - 1 ≠ 1 := by omega
            simp only [hjL, hX1, or_true, ↓reduceIte] at hj ⊢; exact hj
          · simp only [hj1, hjL, or_self, ↓reduceIte] at hj ⊢; exact hj
  · rintro (rfl | rfl)
    · exact dualMultiTarget_mem_inTarget hX hA
    · intro j
      rw [alphaDagger_apply]
      unfold inTarget
      by_cases h3 : X = 3
      · by_cases hA3 : 3 ≤ A
        · simp only [h3, hA3, ↓reduceIte]
          by_cases hj1 : j.val = 1
          · have hne : (1 : ℕ) ≠ 3 - 1 := by omega
            simp only [hj1, hne, ↓reduceIte]; left; trivial
          · by_cases hj2 : j.val = 2
            · have h31 : 3 - 1 = 2 := rfl
              have h21 : (2 : ℕ) ≠ 1 := by decide
              simp only [h31, hj2, h21, ↓reduceIte]
            · simp only [hj1, hj2, ↓reduceIte]
        · simp only [h3, hA3, ↓reduceIte]
          by_cases hj2 : j.val = 2
          · simp only [hj2, ↓reduceIte]
          · simp only [hj2, ↓reduceIte]
      · simp only [h3, ↓reduceIte]
        by_cases hj1 : j.val = 1
        · have hne : (1 : ℕ) ≠ X - 1 := by omega
          simp only [hj1, hne, ↓reduceIte]; left; trivial
        · by_cases hjL : j.val = X - 1
          · have hX1 : X - 1 ≠ 1 := by omega
            simp only [hjL, hX1, ↓reduceIte]
          · simp only [hj1, hjL, ↓reduceIte]

/-- Cells of `SettingMulti` contained inside `Ω₀ = {α : α 0 = 0}` (excluding `L₀`). -/
def inOmega0 (hX : 3 ≤ X) (hA : 2 ≤ A) : SettingMulti X A hX hA → Prop
  | Sum.inl i => i.val ≠ 0 ∧ i.val ≠ 1
  | Sum.inr u => u.val ⟨0, by omega⟩ = ⟨0, by omega⟩

instance (hX : 3 ≤ X) (hA : 2 ≤ A) (s : SettingMulti X A hX hA) :
    Decidable (inOmega0 hX hA s) := by
  cases s <;> unfold inOmega0 <;> infer_instance

lemma memCell_implies_zero_coord {hX : 3 ≤ X} {hA : 2 ≤ A}
    {s : SettingMulti X A hX hA} (hs : inOmega0 hX hA s) {α : Fin X → Fin A}
    (hα : memCell hX hA s α) : α 0 = 0 := by
  have h0X : (0 : Fin X) = ⟨0, by omega⟩ := Fin.ext (by simp)
  have h0A : (0 : Fin A) = ⟨0, by omega⟩ := Fin.ext (by simp)
  rw [h0X, h0A]
  cases s with
  | inl i =>
    rcases hs with ⟨hi0, hi1⟩
    have hmem : (⟨0, by omega⟩ : Fin X) ∈ fixedCoords hX hA (Sum.inl i) := by
      simp only [fixedCoords, Finset.mem_erase, Finset.mem_univ, and_true]
      intro h; exact hi0 (congrArg Fin.val h).symm
    have hval := hα ⟨0, by omega⟩ hmem
    have hne_pred : (⟨0, by omega⟩ : Fin X) ≠ predFin hX i := by
      intro h
      have hv : 0 = (predFin hX i).val := congrArg Fin.val h
      rw [predFin_val_pos hX (i := i) (by omega)] at hv
      omega
    rw [cellVal, ite_eq_right hne_pred] at hval
    exact hval.trans h0A
  | inr u =>
    have hEq := (memCell_sing_iff hX hA u α).mp hα
    rw [hEq]; exact hs

lemma mem_inOmega0_of_memCell {hX : 3 ≤ X} {hA : 2 ≤ A}
    {s : SettingMulti X A hX hA} (hs0 : s ≠ Sum.inl ⟨0, by omega⟩)
    {α : Fin X → Fin A} (hα : memCell hX hA s α) (h0 : α 0 = 0) :
    inOmega0 hX hA s := by
  have h0' : α ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    have h0X : (⟨0, by omega⟩ : Fin X) = 0 := Fin.ext (by simp)
    have h0A : (⟨0, by omega⟩ : Fin A) = 0 := Fin.ext (by simp)
    rw [h0X, h0A]; exact h0
  cases s with
  | inl i =>
    have hi0 : i.val ≠ 0 := fun hv => hs0 (congrArg Sum.inl (Fin.ext hv))
    have hi1 : i.val ≠ 1 := by
      intro hv
      have hi1' : i = ⟨1, by omega⟩ := Fin.ext hv
      have hline := (memCell_line_iff hX hA i α).mp hα
      have hp : predFin hX i = ⟨0, by omega⟩ := Fin.ext (by
        rw [hi1', predFin_val_pos hX (i := ⟨1, by omega⟩) (by omega)]; rfl)
      have h1 := hline.1
      rw [hp, h0'] at h1
      exact absurd (congrArg Fin.val h1) (by simp)
    exact ⟨hi0, hi1⟩
  | inr u =>
    have hEq := (memCell_sing_iff hX hA u α).mp hα
    simpa [inOmega0, hEq] using h0'

/-- Alice marginal coefficients `hxDualMulti` representing `h(α) = 1[α 0 = 0] = 1 - 1[α 0 ≠ 0]`. -/
def hxDualMulti (X A : ℕ) [NeZero X] [NeZero A] (x : Fin X) (a : Fin A) : ℝ :=
  if x = 0 then (if a ≠ 0 then -1 else 0) else 0

lemma hxDualMulti_zero (X A : ℕ) [NeZero X] [NeZero A] (x : Fin X) :
    hxDualMulti X A x 0 = 0 := by
  simp [hxDualMulti]

/-- Auxiliary definition `cDualMultiRaw` in `StrengtheningVisibilityDualMulti`. -/
def cDualMultiRaw (hX : 3 ≤ X) (hA : 2 ≤ A) (s : SettingMulti X A hX hA) : ℝ :=
  if s = Sum.inr (dualMultiTarget hX hA) then
    (∑ j : Fin X, if ¬ inTarget hX hA j 0 then (1 : ℝ) else 0) - 1
  else if inOmega0 hX hA s then cMultiRaw hX hA s
  else 0

/-- Auxiliary definition `uDualMultiRaw` in `StrengtheningVisibilityDualMulti`. -/
def uDualMultiRaw (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : SettingMulti X A hX hA) (x : Fin X) (a : Fin A) : ℝ :=
  if s = Sum.inr (dualMultiTarget hX hA) then
    (if ¬ inTarget hX hA x a then (1 : ℝ) else 0) -
    (if ¬ inTarget hX hA x 0 then (1 : ℝ) else 0)
  else if inOmega0 hX hA s then uMultiRaw hX hA s x a
  else 0

/-- Auxiliary definition `ellDualMultiRaw` in `StrengtheningVisibilityDualMulti`. -/
def ellDualMultiRaw (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : SettingMulti X A hX hA) (α : Fin X → Fin A) : ℝ :=
  cDualMultiRaw hX hA s + ∑ x : Fin X, uDualMultiRaw hX hA s x (α x)

omit [NeZero X] in
lemma uDualMultiRaw_zero (hX : 3 ≤ X) (hA : 2 ≤ A) (s : SettingMulti X A hX hA) (x : Fin X) :
    uDualMultiRaw hX hA s x 0 = 0 := by
  unfold uDualMultiRaw
  by_cases h1 : s = Sum.inr (dualMultiTarget hX hA)
  · rw [ite_eq_left h1]; exact sub_self _
  · rw [ite_eq_right h1]
    by_cases h2 : inOmega0 hX hA s
    · rw [ite_eq_left h2]; exact uMultiRaw_zero hX hA s x
    · rw [ite_eq_right h2]

omit [NeZero X] in
lemma ellDualMultiRaw_target (hX : 3 ≤ X) (hA : 2 ≤ A) (α : Fin X → Fin A) :
    ellDualMultiRaw hX hA (Sum.inr (dualMultiTarget hX hA)) α =
      (∑ j : Fin X, if ¬ inTarget hX hA j (α j) then (1 : ℝ) else 0) - 1 := by
  unfold ellDualMultiRaw cDualMultiRaw uDualMultiRaw
  simp only [↓reduceIte, Finset.sum_sub_distrib]
  ring

omit [NeZero X] in
lemma ellDualMultiRaw_of_ne_target (hX : 3 ≤ X) (hA : 2 ≤ A) {s : SettingMulti X A hX hA}
    (hs : s ≠ Sum.inr (dualMultiTarget hX hA)) (α : Fin X → Fin A) :
    ellDualMultiRaw hX hA s α =
      if inOmega0 hX hA s then ellMultiRaw hX hA s α else 0 := by
  unfold ellDualMultiRaw cDualMultiRaw uDualMultiRaw
  simp only [hs, ↓reduceIte]
  split_ifs
  · exact (ellMultiRaw_eq hX hA s α).symm
  · simp

lemma min_ellDualMultiRaw_target (hX : 3 ≤ X) (hA : 2 ≤ A) (α : Fin X → Fin A) :
    min 0 (ellDualMultiRaw hX hA (Sum.inr (dualMultiTarget hX hA)) α) =
      if α = (dualMultiTarget hX hA).val ∨ α = alphaDagger hX hA then (-1 : ℝ) else 0 := by
  rw [ellDualMultiRaw_target]
  by_cases hmem : α = (dualMultiTarget hX hA).val ∨ α = alphaDagger hX hA
  · rw [ite_eq_left hmem]
    have hall := (inTarget_forall_iff hX hA α).mpr hmem
    have hzero : (∑ j : Fin X, if ¬ inTarget hX hA j (α j) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hall j]
    rw [hzero, zero_sub]
    exact min_eq_right (by norm_num)
  · rw [ite_eq_right hmem]
    have hnot : ¬ ∀ j : Fin X, inTarget hX hA j (α j) := fun h =>
      hmem ((inTarget_forall_iff hX hA α).mp h)
    push Not at hnot
    rcases hnot with ⟨j₀, hj₀⟩
    have hge1 : (1 : ℝ) ≤ ∑ j : Fin X, if ¬ inTarget hX hA j (α j) then (1 : ℝ) else 0 := by
      calc (1 : ℝ) = if ¬ inTarget hX hA j₀ (α j₀) then (1 : ℝ) else 0 := (ite_eq_left hj₀).symm
        _ ≤ ∑ j : Fin X, if ¬ inTarget hX hA j (α j) then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f :=
            fun j : Fin X => if ¬ inTarget hX hA j (α j) then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j₀)
    exact min_eq_left (by linarith)

/-- Deterministic minimum of `H_Multi` vanishes identically on all `α : Fin X → Fin A`. -/
lemma dualMulti_det_eq_zero (hX : 3 ≤ X) (hA : 2 ≤ A) (α : Fin X → Fin A) :
    (1 + ∑ x : Fin X, hxDualMulti X A x (α x)) +
      ∑ y : Finset.univ.erase (y0DualMulti hX hA),
        min 0 (ellDualMultiRaw hX hA ((equivMulti hX hA).symm y.val) α) = 0 := by
  let e := equivMulti hX hA
  -- First reduce `1 + ∑ x, hxDualMulti x (α x)` to `if α 0 = 0 then 1 else 0`
  have hh_val : (1 + ∑ x : Fin X, hxDualMulti X A x (α x)) =
      if α 0 = 0 then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (0 : Fin X)]
    · unfold hxDualMulti
      by_cases h0 : α 0 = 0 <;> simp [h0]
    · intro x _ hx; simp [hxDualMulti, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hh_val]
  -- Lift sum over `S` to `SettingMulti` since `L_0` has `ellDualMultiRaw = 0`
  have hL0_zero : min 0 (ellDualMultiRaw hX hA (Sum.inl ⟨0, by omega⟩) α) = 0 := by
    have hne : (Sum.inl ⟨0,
      by omega⟩ : SettingMulti X A hX hA) ≠ Sum.inr (dualMultiTarget hX hA) := by
      intro h; cases h
    rw [ellDualMultiRaw_of_ne_target hX hA hne α]
    simp [inOmega0]
  have hsum_univ :
      (∑ y : Finset.univ.erase (y0DualMulti hX hA),
        min 0 (ellDualMultiRaw hX hA (e.symm y.val) α)) =
      ∑ s : SettingMulti X A hX hA, min 0 (ellDualMultiRaw hX hA s α) := by
    have h1 : (∑ y : Finset.univ.erase (y0DualMulti hX hA),
        min 0 (ellDualMultiRaw hX hA (e.symm y.val) α)) =
        ∑ y ∈ Finset.univ.erase (y0DualMulti hX hA),
          min 0 (ellDualMultiRaw hX hA (e.symm y) α) :=
      Finset.sum_coe_sort (Finset.univ.erase (y0DualMulti hX hA))
        (fun y => min 0 (ellDualMultiRaw hX hA (e.symm y) α))
    rw [h1]
    have hadd := Finset.add_sum_erase Finset.univ
      (fun y : Fin (settingBound X A) => min 0 (ellDualMultiRaw hX hA (e.symm y) α))
      (Finset.mem_univ (y0DualMulti hX hA))
    have hy0 : min 0 (ellDualMultiRaw hX hA (e.symm (y0DualMulti hX hA)) α) = 0 := by
      have hs : e.symm (y0DualMulti hX hA) = Sum.inl ⟨0, by omega⟩ := by
        simp [y0DualMulti, e]
      rw [hs, hL0_zero]
    rw [hy0, zero_add] at hadd
    rw [hadd, Equiv.sum_comp e.symm (fun s => min 0 (ellDualMultiRaw hX hA s α))]
  rw [hsum_univ]
  by_cases hα0 : α 0 = 0
  · rw [ite_eq_left hα0]
    rcases existsUnique_memCell hX hA α with ⟨s₀, hs₀, huniq⟩
    by_cases hs0_L0 : s₀ = Sum.inl ⟨0, by omega⟩
    · -- `α ∈ L₀` and `α 0 = 0` forces `α = α†`!
      have hα_dag : α = alphaDagger hX hA := by
        rw [hs0_L0] at hs₀
        have hline := (memCell_line_iff hX hA ⟨0, by omega⟩ α).mp hs₀
        rcases (inLine_iff_exists_linePoint hX hA ⟨0, by omega⟩ α).mp hline with ⟨a, ha⟩
        have ha0 : a = ⟨0, by omega⟩ := by
          have h00 := congrFun ha ⟨0, by omega⟩
          have hzero0 : (⟨0, by omega⟩ : Fin X) = 0 := Fin.ext (by simp)
          rw [hzero0, hα0] at h00
          apply Fin.ext
          have hv := congrArg Fin.val h00
          simpa [linePoint] using hv.symm
        rw [ha, ha0]; rfl
      have hsum_neg : (∑ s : SettingMulti X A hX hA, min 0 (ellDualMultiRaw hX hA s α)) = -1 := by
        rw [Finset.sum_eq_single (Sum.inr (dualMultiTarget hX hA))]
        · rw [min_ellDualMultiRaw_target, ite_eq_left (Or.inr hα_dag)]
        · intro s _ hs
          rw [ellDualMultiRaw_of_ne_target hX hA hs α]
          split_ifs with hOm
          · rw [min_ellMultiRaw]
            have hnot : ¬ memCell hX hA s α := by
              intro hm
              have heq := huniq s hm
              rw [hs0_L0] at heq
              rw [heq] at hOm
              exact hOm.1 rfl
            simp [hnot]
          · exact min_self 0
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_neg]; ring
    · -- `s₀ ≠ L₀` and `α 0 = 0` ⇒ `s₀ ∈ inOmega0` and `α ≠ α†`!
      have hs0_Om : inOmega0 hX hA s₀ := mem_inOmega0_of_memCell hs0_L0 hs₀ hα0
      have hne_dag : α ≠ alphaDagger hX hA := by
        intro hEq
        have hmem_L0 : memCell hX hA (Sum.inl ⟨0, by omega⟩) α := by
          rw [hEq]; exact (memCell_line_iff hX hA _ _).mpr (linePoint_mem_inLine hX hA _ _)
        exact hs0_L0 (huniq _ hmem_L0).symm
      have hsum_neg : (∑ s : SettingMulti X A hX hA, min 0 (ellDualMultiRaw hX hA s α)) = -1 := by
        rw [Finset.sum_eq_single s₀]
        · by_cases hsT : s₀ = Sum.inr (dualMultiTarget hX hA)
          · subst hsT
            rw [min_ellDualMultiRaw_target]
            have hEq := (memCell_sing_iff hX hA (dualMultiTarget hX hA) α).mp hs₀
            rw [ite_eq_left (Or.inl hEq)]
          · rw [ellDualMultiRaw_of_ne_target hX hA hsT α, ite_eq_left hs0_Om, min_ellMultiRaw,
            ite_eq_left hs₀]
        · intro s _ hs
          by_cases hsT : s = Sum.inr (dualMultiTarget hX hA)
          · rw [hsT, min_ellDualMultiRaw_target]
            have hneT : α ≠ (dualMultiTarget hX hA).val := by
              intro hEq
              have hm : memCell hX hA (Sum.inr (dualMultiTarget hX hA)) α :=
                (memCell_sing_iff hX hA _ _).mpr hEq
              exact hs (hsT.trans (huniq _ hm))
            simp [hneT, hne_dag]
          · rw [ellDualMultiRaw_of_ne_target hX hA hsT α]
            split_ifs
            · rw [min_ellMultiRaw]
              have hnot : ¬ memCell hX hA s α := fun hm => hs (huniq s hm)
              simp [hnot]
            · exact min_self 0
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_neg]; ring
  · rw [ite_eq_right hα0, zero_add]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hsT : s = Sum.inr (dualMultiTarget hX hA)
    · rw [hsT, min_ellDualMultiRaw_target]
      have hT0 : (dualMultiTarget hX hA).val 0 = 0 := by
        apply Fin.ext
        unfold dualMultiTarget dualMultiTargetVec
        by_cases h3 : X = 3
        · by_cases hA3 : 3 ≤ A
          · simp only [h3, hA3, ↓reduceIte, dite_true, Fin.val_zero,
              show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide]
          · simp only [h3, hA3, dite_true, dite_false, Fin.val_zero]
        · have hne : ¬((0 : ℕ) = 1 ∨ (0 : ℕ) = X - 1) := by omega
          simp only [h3, Fin.val_zero, hne, ↓reduceIte, dite_false]
      have hD0 : alphaDagger hX hA 0 = 0 := by
        rw [alphaDagger_apply]; simp [show (0 : ℕ) ≠ X - 1 by omega]
      have hne1 : α ≠ (dualMultiTarget hX hA).val := fun h => hα0 (by rw [h, hT0])
      have hne2 : α ≠ alphaDagger hX hA := fun h => hα0 (by rw [h, hD0])
      simp [hne1, hne2]
    · rw [ellDualMultiRaw_of_ne_target hX hA hsT α]
      split_ifs with hOm
      · rw [min_ellMultiRaw]
        have hnot : ¬ memCell hX hA s α := fun hm => hα0 (memCell_implies_zero_coord hOm hm)
        simp [hnot]
      · exact min_self 0

/-- Active-outcome two-qubit operator `N₁(s)` of `bobMulti` for each cell `s : SettingMulti`. -/
private noncomputable def dualMultiN1of (hX : 3 ≤ X) (hA : 2 ≤ A) :
    SettingMulti X A hX hA → Matrix (Fin 2) (Fin 2) ℂ
  | Sum.inl i => if i.val = 1 then 1 else if i.val = 2 then pB1 1 else 0
  | Sum.inr u => if u.val = (zeroUncovered hX hA).val then pB2 1 else 0

omit [NeZero X] in
private lemma dualMulti_pQMulti_lines (hX : 3 ≤ X) (hA : 2 ≤ A) :
    (∑ i : Fin X,
      (cDualMultiRaw hX hA (Sum.inl i) * bornQ 1 (dualMultiN1of hX hA (Sum.inl i)) +
       ∑ x : Fin X, ∑ a : PosFin A,
        uDualMultiRaw hX hA (Sum.inl i) x a.val *
          bornQ (aliceMulti X A hA x a.val) (dualMultiN1of hX hA (Sum.inl i)))) = -(9 / 20) +
            1 / 10 := by
  let i0 : Fin X := ⟨0, by omega⟩
  let i1 : Fin X := ⟨1, by omega⟩
  let i2 : Fin X := ⟨2, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i1])
  have hi02 : i0 ≠ i2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i2])
  have hi12 : i1 ≠ i2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i1, i2])
  have hpred2 : predFin hX i2 = i1 := Fin.ext (by
    rw [predFin_val_pos hX (i := i2) (by dsimp only [i2]; omega)]; rfl)
  have hdet0_0 : ∀ j : Fin X, j ≠ i0 → j ≠ i1 → aliceMulti X A hA j ⟨0, by omega⟩ = 1 := by
    intro j hj0 hj1
    have hv0 : j.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
    have hv1 : j.val ≠ 1 := fun hv => hj1 (Fin.ext hv)
    simp [aliceMulti, hv0, hv1, padPOVM, pDet0]
  rw [Finset.sum_eq_single i2]
  · have hneT : (Sum.inl i2 : SettingMulti X A hX hA) ≠ Sum.inr (dualMultiTarget hX hA) := by
      intro h; cases h
    have hOm : inOmega0 hX hA (Sum.inl i2) := by simp [inOmega0, i2]
    have hc : cDualMultiRaw hX hA (Sum.inl i2) = cMultiRaw hX hA (Sum.inl i2) := by
      simp [cDualMultiRaw, hneT, hOm]
    have hu : ∀ x a, uDualMultiRaw hX hA (Sum.inl i2) x a = uMultiRaw hX hA (Sum.inl i2) x a :=
      fun x a => by simp [uDualMultiRaw, hneT, hOm]
    rw [hc]
    simp_rw [hu]
    rw [multi_cell_contrib hX hA (Sum.inl i2) (dualMultiN1of hX hA (Sum.inl i2))]
    have hN1 : dualMultiN1of hX hA (Sum.inl i2) = pB1 1 := by simp [dualMultiN1of, i2]
    rw [hN1, bornQ_I_pB1_1]
    have hJ : fixedCoords hX hA (Sum.inl i2) = Finset.univ.erase i2 := rfl
    rw [hJ, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi02, Finset.mem_univ i0⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm,
            Finset.mem_erase.mpr ⟨hi12, Finset.mem_univ i1⟩⟩)]
    have h0 : bornQ (aliceMulti X A hA i0 (cellVal hX hA (Sum.inl i2) i0)) (pB1 1) = 2 / 5 := by
      rw [show cellVal hX hA (Sum.inl i2) i0 = ⟨0, by omega⟩ by simp [cellVal, hpred2, hi01]]
      simp only [aliceMulti, i0, ↓reduceIte, padPOVM, show (0 : ℕ) < 2 by omega, dite_true]
      exact bornQ_pAc0_pB1_1
    have h1 : bornQ (aliceMulti X A hA i1 (cellVal hX hA (Sum.inl i2) i1)) (pB1 1) = 9 / 20 := by
      rw [show cellVal hX hA (Sum.inl i2) i1 = ⟨1, by omega⟩ by simp [cellVal, hpred2]]
      simp only [aliceMulti, i1, Nat.one_ne_zero, ↓reduceIte, padPOVM,
        show (1 : ℕ) < 2 by omega, dite_true]
      exact bornQ_pAr1_pB1_1
    have htail :
        (∑ j ∈ ((Finset.univ.erase i2).erase i0).erase i1,
          bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inl i2) j)) (pB1 1)) =
        ((((Finset.univ.erase i2).erase i0).erase i1).card : ℝ) * (1 / 2) := by
      have hall : ∀ j ∈ ((Finset.univ.erase i2).erase i0).erase i1,
          bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inl i2) j)) (pB1 1) = 1 / 2 := by
        intro j hj
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [cellVal, hpred2, hj1, ↓reduceIte, hdet0_0 j hj0 hj1, bornQ_I_pB1_1]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
    rw [h0, h1, htail,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm,
          Finset.mem_erase.mpr ⟨hi12, Finset.mem_univ i1⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi02, Finset.mem_univ i0⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i2), Finset.card_univ, Fintype.card_fin]
    have h1' : 1 ≤ X := by omega
    have h2' : 1 ≤ X - 1 := by omega
    have h3' : 1 ≤ X - 1 - 1 := by omega
    rw [Nat.cast_sub h3', Nat.cast_sub h2', Nat.cast_sub h1']; push_cast; ring
  · intro i _ hi
    have hv2 : i.val ≠ 2 := fun hv => hi (Fin.ext hv)
    by_cases hv1 : i.val = 1
    · have hneT : (Sum.inl i : SettingMulti X A hX hA) ≠ Sum.inr (dualMultiTarget hX hA) := by
        intro h; cases h
      have hnotOm : ¬ inOmega0 hX hA (Sum.inl i) := by simp [inOmega0, hv1]
      simp [cDualMultiRaw, uDualMultiRaw, hneT, hnotOm]
    · simp [dualMultiN1of, hv1, hv2, bornQ_zero_right]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [NeZero X] in
private lemma dualMulti_pQMulti_sings (hX : 3 ≤ X) (hA : 2 ≤ A) :
    (∑ u : UncoveredSing X A hX hA,
      (cDualMultiRaw hX hA (Sum.inr u) * bornQ 1 (dualMultiN1of hX hA (Sum.inr u)) +
       ∑ x : Fin X, ∑ a : PosFin A,
        uDualMultiRaw hX hA (Sum.inr u) x a.val *
          bornQ (aliceMulti X A hA x a.val) (dualMultiN1of hX hA (Sum.inr u)))) =
    -(1 / 2) + 1 / 10 + 1 / 20 := by
  let i0 : Fin X := ⟨0, by omega⟩
  let i1 : Fin X := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i1])
  have hdet0_0 : ∀ j : Fin X, j ≠ i0 → j ≠ i1 → aliceMulti X A hA j ⟨0, by omega⟩ = 1 := by
    intro j hj0 hj1
    have hv0 : j.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
    have hv1 : j.val ≠ 1 := fun hv => hj1 (Fin.ext hv)
    simp [aliceMulti, hv0, hv1, padPOVM, pDet0]
  rw [Finset.sum_eq_single (zeroUncovered hX hA)]
  · have hN1 : dualMultiN1of hX hA (Sum.inr (zeroUncovered hX hA)) = pB2 1 :=
    by simp [dualMultiN1of]
    rw [hN1]
    have hc0_eq : cDualMultiRaw hX hA (Sum.inr (zeroUncovered hX hA)) = -1 := by
      unfold cDualMultiRaw
      split_ifs with hT hOm
      · have h0 : ∀ j : Fin X, inTarget hX hA j 0 := by
          intro j
          have hTval : (dualMultiTarget hX hA).val j = 0 := by
            have hEq := congrArg (fun u : UncoveredSing X A hX hA => u.val j) (Sum.inr.inj hT)
            simpa [zeroUncovered] using hEq.symm
          rw [← hTval]
          exact dualMultiTarget_mem_inTarget hX hA j
        simp [h0]
      · simp [cMultiRaw, cellVal, zeroUncovered]
      · exfalso; exact hOm rfl
    have hu0_eq : ∀ x : Fin X, ∀ a : PosFin A,
        uDualMultiRaw hX hA (Sum.inr (zeroUncovered hX hA)) x a.val *
          bornQ (aliceMulti X A hA x a.val) (pB2 1) =
        uMultiRaw hX hA (Sum.inr (zeroUncovered hX hA)) x a.val *
          bornQ (aliceMulti X A hA x a.val) (pB2 1) := by
      intro x a
      unfold uDualMultiRaw
      by_cases hT : (Sum.inr (zeroUncovered hX hA) : SettingMulti X A hX hA) =
          Sum.inr (dualMultiTarget hX hA)
      · rw [ite_eq_left hT]
        have hTval : ∀ j : Fin X, (dualMultiTarget hX hA).val j = 0 := fun j => by
          have hEq := congrArg (fun u : UncoveredSing X A hX hA => u.val j) (Sum.inr.inj hT)
          simpa [zeroUncovered] using hEq.symm
        have h0 : inTarget hX hA x 0 := by
          rw [← hTval x]; exact dualMultiTarget_mem_inTarget hX hA x
        by_cases hx01 : x = i0 ∨ x = i1
        · have hnot_a : ¬ inTarget hX hA x a.val := by
            have h3 : X = 3 := by
              by_contra hne3
              have hv := congrArg Fin.val (hTval ⟨1, by omega⟩)
              simp [dualMultiTarget, dualMultiTargetVec, hne3] at hv
            have hA2 : ¬(3 ≤ A) := by
              intro hA3
              have hv := congrArg Fin.val (hTval ⟨1, by omega⟩)
              simp [dualMultiTarget, dualMultiTargetVec, h3, hA3] at hv
            unfold inTarget
            rcases hx01 with rfl | rfl
            · simp only [h3, hA2, i0, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte]
              exact fun h => a.property (Fin.ext h)
            · simp only [h3, hA2, i1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
              exact fun h => a.property (Fin.ext h)
          simp [h0, hnot_a, uMultiRaw, fixedCoords, cellVal, zeroUncovered, a.property]
        · push Not at hx01
          have hM0 : aliceMulti X A hA x a.val = 0 := by
            have hv0 : x.val ≠ 0 := fun hv => hx01.1 (Fin.ext hv)
            have hv1 : x.val ≠ 1 := fun hv => hx01.2 (Fin.ext hv)
            simp only [aliceMulti, hv0, hv1, ↓reduceIte, padPOVM]
            split_ifs with hlt
            · have ha1 : (⟨a.val.val, hlt⟩ : Fin 2) = 1 := by
                have hne0 : a.val.val ≠ 0 := fun hv => a.property (Fin.ext hv)
                exact Fin.ext (show a.val.val = 1 by omega)
              rw [ha1]; rfl
            · rfl
          simp [hM0, bornQ_zero_left]
      · rw [ite_eq_right hT]
        have hOm : inOmega0 hX hA (Sum.inr (zeroUncovered hX hA)) := rfl
        rw [ite_eq_left hOm]
    rw [hc0_eq]
    simp_rw [hu0_eq]
    have hc0_raw : (-1 : ℝ) = cMultiRaw hX hA (Sum.inr (zeroUncovered hX hA)) := by
      simp [cMultiRaw, cellVal, zeroUncovered]
    rw [hc0_raw, multi_cell_contrib hX hA (Sum.inr (zeroUncovered hX hA)) (pB2 1), bornQ_I_pB2_1]
    have hJ : fixedCoords hX hA (Sum.inr (zeroUncovered hX hA)) = Finset.univ := rfl
    rw [hJ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have h0 : bornQ (aliceMulti X A hA i0 (cellVal hX hA (Sum.inr (zeroUncovered hX hA)) i0)) (pB2
      1) =
        9 / 20 := by
      simp only [cellVal, zeroUncovered, aliceMulti, i0, ↓reduceIte, padPOVM,
        show (0 : ℕ) < 2 by omega]
      exact bornQ_pAc0_pB2_1
    have h1 : bornQ (aliceMulti X A hA i1 (cellVal hX hA (Sum.inr (zeroUncovered hX hA)) i1)) (pB2
      1) =
        2 / 5 := by
      simp only [cellVal, zeroUncovered, aliceMulti, i1, Nat.one_ne_zero, ↓reduceIte, padPOVM,
        show (0 : ℕ) < 2 by omega]
      exact bornQ_pAr0_pB2_1
    have htail :
        (∑ j ∈ (Finset.univ.erase i0).erase i1,
          bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inr (zeroUncovered hX hA)) j)) (pB2 1)) =
        (((Finset.univ.erase i0).erase i1).card : ℝ) * (1 / 2) := by
      have hall : ∀ j ∈ (Finset.univ.erase i0).erase i1,
          bornQ (aliceMulti X A hA j (cellVal hX hA (Sum.inr (zeroUncovered hX hA)) j)) (pB2 1) =
          1 / 2 := by
        intro j hj
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [cellVal, zeroUncovered, hdet0_0 j hj0 hj1, bornQ_I_pB2_1]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
    rw [h0, h1, htail,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    have h1' : 1 ≤ X := by omega
    have h2' : 1 ≤ X - 1 := by omega
    rw [Nat.cast_sub h2', Nat.cast_sub h1']; push_cast; ring
  · intro u _ hu
    have hu' : u.val ≠ (zeroUncovered hX hA).val := fun h => hu (Subtype.ext h)
    simp [dualMultiN1of, hu', bornQ_zero_right]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Dual Bell evaluation on `pQMulti`: `H_Multi(pQMulti) = -1/5`. -/
lemma evalSubBell_dualMulti_pQMulti
    (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    let e := equivMulti hX hA
    evalSubBell (Finset.univ.erase (y0DualMulti hX hA)) (yStarDualMulti hX hA) 1
      (hxDualMulti X A)
      (fun y => cDualMultiRaw hX hA (e.symm y.val))
      (fun y => uDualMultiRaw hX hA (e.symm y.val))
      (pQMulti X A B hX hA hB) = -(1 : ℝ) / 5 := by
  intro e
  have halice_sum : ∀ x : Fin X, ∑ a : Fin A, aliceMulti X A hA x a = 1 := fun x => by
    unfold aliceMulti; split_ifs
    · exact (isPOVM_padPOVM hA isPOVM_pAc).2
    · exact (isPOVM_padPOVM hA isPOVM_pAr).2
    · exact (isPOVM_padPOVM hA isPOVM_pDet0).2
  have hbob_sum : ∀ y : Fin (settingBound X A), ∑ b : Fin B, bobMulti X A B hX hA hB y b = 1 :=
    fun y => by
      unfold bobMulti
      cases (equivMulti hX hA).symm y with
      | inl i =>
        dsimp only
        split_ifs
        · exact (isPOVM_padPOVM hB isPOVM_pDet1).2
        · exact (isPOVM_padPOVM hB isPOVM_pB1).2
        · exact (isPOVM_padPOVM hB isPOVM_pDet0).2
      | inr u =>
        dsimp only
        split_ifs
        · exact (isPOVM_padPOVM hB isPOVM_pB2).2
        · exact (isPOVM_padPOVM hB isPOVM_pDet0).2
  have hpad_b : ∀ (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      (∑ b : PosFin B, bornQ M (padPOVM hB P b.val)) = bornQ M (P 1) := by
    intro P M
    let b1 : PosFin B := ⟨⟨1, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
    rw [Finset.sum_eq_single b1]
    · simp [padPOVM, b1]
    · intro b _ hb
      have hne1 : b.val.val ≠ 1 := fun hv => hb (Subtype.ext (Fin.ext hv))
      have hne0 : b.val.val ≠ 0 := fun hv => b.property (Fin.ext hv)
      have hge : ¬ b.val.val < 2 := by omega
      simp [padPOVM, hge, bornQ_zero_right]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpad_a : ∀ (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ),
      (∑ a : PosFin A, bornQ (padPOVM hA P a.val) N) = bornQ (P 1) N := by
    intro P N
    let a1 : PosFin A := ⟨⟨1, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
    rw [Finset.sum_eq_single a1]
    · simp [padPOVM, a1]
    · intro a _ ha
      have hne1 : a.val.val ≠ 1 := fun hv => ha (Subtype.ext (Fin.ext hv))
      have hne0 : a.val.val ≠ 0 := fun hv => a.property (Fin.ext hv)
      have hge : ¬ a.val.val < 2 := by omega
      simp [padPOVM, hge, bornQ_zero_left]
    · intro h; exact absurd (Finset.mem_univ _) h
  let N1of : SettingMulti X A hX hA → Matrix (Fin 2) (Fin 2) ℂ := dualMultiN1of hX hA
  have hbob_eq : ∀ (s : SettingMulti X A hX hA) (M : Matrix (Fin 2) (Fin 2) ℂ),
      (∑ b : PosFin B, bornQ M (bobMulti X A B hX hA hB (e s) b.val)) = bornQ M (N1of s) := by
    intro s M
    cases s with
    | inl i =>
      simp only [bobMulti, e, Equiv.symm_apply_apply, N1of, dualMultiN1of]
      split_ifs
      · exact hpad_b pDet1 M
      · exact hpad_b pB1 M
      · exact hpad_b pDet0 M
    | inr u =>
      simp only [bobMulti, e, Equiv.symm_apply_apply, N1of, dualMultiN1of]
      split_ifs
      · exact hpad_b pB2 M
      · exact hpad_b pDet0 M
  -- Part 1: Alice marginal term `∑ x, ∑ a : PosFin A, hxDualMulti x a * pA(a|x) = -1/2`
  have hpart1 :
      (∑ x : Fin X, ∑ a : PosFin A, hxDualMulti X A x a.val *
        ∑ b : Fin B, pQMulti X A B hX hA hB a.val b x (yStarDualMulti hX hA).val) = -(1 / 2) := by
    rw [Finset.sum_eq_single (0 : Fin X)]
    · have hstep : ∀ a : PosFin A,
          hxDualMulti X A 0 a.val *
            ∑ b : Fin B, pQMulti X A B hX hA hB a.val b 0 (yStarDualMulti hX hA).val =
          (-1) * bornQ (padPOVM hA pAc a.val) 1 := fun a => by
        simp only [hxDualMulti, ↓reduceIte, a.property, ne_eq, not_false_eq_true, pQMulti,
          aliceMulti, Fin.val_zero]
        rw [bornQ_sum_right _ (hbob_sum _)]
      simp_rw [hstep, ← Finset.mul_sum]
      rw [hpad_a pAc 1, bornQ_pAc1_I]; ring
    · intro x _ hx
      exact Finset.sum_eq_zero fun a _ => by simp [hxDualMulti, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Part 2+3: Combine Bob + joint sums over `S`, lift to `SettingMulti`
  unfold evalSubBell
  rw [hpart1, Finset.sum_comm (s := (Finset.univ : Finset (Fin X))), add_assoc,
      ← Finset.sum_add_distrib]
  have hterm_s : ∀ s : SettingMulti X A hX hA,
      cDualMultiRaw hX hA s *
        (∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 (e s)) +
      (∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
        uDualMultiRaw hX hA s x a.val * pQMulti X A B hX hA hB a.val b.val x (e s)) =
      cDualMultiRaw hX hA s * bornQ 1 (N1of s) +
        ∑ x : Fin X, ∑ a : PosFin A,
          uDualMultiRaw hX hA s x a.val * bornQ (aliceMulti X A hA x a.val) (N1of s) := by
    intro s
    have h1 : (∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 (e s)) =
        bornQ 1 (N1of s) := by
      rw [Finset.sum_comm]
      have hinner : ∀ b : PosFin B,
          (∑ a : Fin A, pQMulti X A B hX hA hB a b.val 0 (e s)) =
          bornQ 1 (bobMulti X A B hX hA hB (e s) b.val) := fun b =>
        bornQ_sum_left (halice_sum 0) _
      simp_rw [hinner]; exact hbob_eq s 1
    have h2 : ∀ x : Fin X, ∀ a : PosFin A,
        (∑ b : PosFin B,
          uDualMultiRaw hX hA s x a.val * pQMulti X A B hX hA hB a.val b.val x (e s)) =
        uDualMultiRaw hX hA s x a.val * bornQ (aliceMulti X A hA x a.val) (N1of s) := fun x a => by
      rw [← Finset.mul_sum]; exact congrArg _ (hbob_eq s _)
    rw [h1]; simp_rw [h2]
  -- Lift the sum over `S` to `SettingMulti` since `N1of L_0 = 0`
  have hlift :
      (∑ y : Finset.univ.erase (y0DualMulti hX hA),
        (cDualMultiRaw hX hA (e.symm y.val) *
          (∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 y.val) +
         ∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
          uDualMultiRaw hX hA (e.symm y.val) x a.val *
            pQMulti X A B hX hA hB a.val b.val x y.val)) =
      ∑ s : SettingMulti X A hX hA,
        (cDualMultiRaw hX hA s * bornQ 1 (N1of s) +
         ∑ x : Fin X, ∑ a : PosFin A,
          uDualMultiRaw hX hA s x a.val * bornQ (aliceMulti X A hA x a.val) (N1of s)) := by
    have h1 : (∑ y : Finset.univ.erase (y0DualMulti hX hA),
        (cDualMultiRaw hX hA (e.symm y.val) *
          (∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 y.val) +
         ∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
          uDualMultiRaw hX hA (e.symm y.val) x a.val *
            pQMulti X A B hX hA hB a.val b.val x y.val)) =
        ∑ y ∈ Finset.univ.erase (y0DualMulti hX hA),
          (cDualMultiRaw hX hA (e.symm y) * bornQ 1 (N1of (e.symm y)) +
           ∑ x : Fin X, ∑ a : PosFin A,
            uDualMultiRaw hX hA (e.symm y) x a.val *
              bornQ (aliceMulti X A hA x a.val) (N1of (e.symm y))) := by
      have hrew :
          (∑ y : Finset.univ.erase (y0DualMulti hX hA),
            (cDualMultiRaw hX hA (e.symm y.val) *
              (∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 y.val) +
             ∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
              uDualMultiRaw hX hA (e.symm y.val) x a.val *
                pQMulti X A B hX hA hB a.val b.val x y.val)) =
          ∑ y : Finset.univ.erase (y0DualMulti hX hA),
            (cDualMultiRaw hX hA (e.symm y.val) * bornQ 1 (N1of (e.symm y.val)) +
             ∑ x : Fin X, ∑ a : PosFin A,
              uDualMultiRaw hX hA (e.symm y.val) x a.val *
                bornQ (aliceMulti X A hA x a.val) (N1of (e.symm y.val))) :=
        Finset.sum_congr rfl fun y _ => by
          have h := hterm_s (e.symm y.val)
          simpa only [Equiv.apply_symm_apply] using h
      rw [hrew]
      exact Finset.sum_coe_sort (Finset.univ.erase (y0DualMulti hX hA))
        (fun y => cDualMultiRaw hX hA (e.symm y) * bornQ 1 (N1of (e.symm y)) +
          ∑ x : Fin X, ∑ a : PosFin A,
            uDualMultiRaw hX hA (e.symm y) x a.val *
              bornQ (aliceMulti X A hA x a.val) (N1of (e.symm y)))
    rw [h1]
    have hadd := Finset.add_sum_erase Finset.univ
      (fun y : Fin (settingBound X A) =>
        cDualMultiRaw hX hA (e.symm y) * bornQ 1 (N1of (e.symm y)) +
        ∑ x : Fin X, ∑ a : PosFin A,
          uDualMultiRaw hX hA (e.symm y) x a.val *
            bornQ (aliceMulti X A hA x a.val) (N1of (e.symm y)))
      (Finset.mem_univ (y0DualMulti hX hA))
    have hy0 : (cDualMultiRaw hX hA (e.symm (y0DualMulti hX hA)) *
        bornQ 1 (N1of (e.symm (y0DualMulti hX hA))) +
        ∑ x : Fin X, ∑ a : PosFin A,
          uDualMultiRaw hX hA (e.symm (y0DualMulti hX hA)) x a.val *
            bornQ (aliceMulti X A hA x a.val) (N1of (e.symm (y0DualMulti hX hA)))) = 0 := by
      have hs : e.symm (y0DualMulti hX hA) = Sum.inl ⟨0, by omega⟩ := by simp [y0DualMulti, e]
      rw [hs]
      simp [N1of, dualMultiN1of, bornQ_zero_right]
    rw [hy0, zero_add] at hadd
    rw [hadd, Equiv.sum_comp e.symm (fun s : SettingMulti X A hX hA =>
      cDualMultiRaw hX hA s * bornQ 1 (N1of s) +
      ∑ x : Fin X, ∑ a : PosFin A,
        uDualMultiRaw hX hA s x a.val * bornQ (aliceMulti X A hA x a.val) (N1of s))]
  rw [hlift, Fintype.sum_sum_type]
  have hlines := dualMulti_pQMulti_lines hX hA
  have hsings := dualMulti_pQMulti_sings hX hA
  dsimp only [N1of]
  rw [hlines, hsings]; ring

/-- Exact Hamming-distance-1 property: `ellMultiRaw C' α† = 0`. -/
lemma ellMultiRaw_target_alphaDagger (hX : 3 ≤ X) (hA : 2 ≤ A) :
    ellMultiRaw hX hA (Sum.inr (dualMultiTarget hX hA)) (alphaDagger hX hA) = 0 := by
  unfold ellMultiRaw fixedCoords cellVal
  by_cases h3 : X = 3
  · by_cases hA3 : 3 ≤ A
    · -- `α† = (0,0,1)`, `C' = (0,2,1)`: unique mismatch at `j = 1`
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin X)]
      · rw [alphaDagger_apply]
        simp only [dualMultiTarget, dualMultiTargetVec, h3, hA3, show (1 : ℕ) ≠ 3 - 1 by omega,
          ↓reduceIte, dite_true]
        simp
      · intro j _ hj
        rw [alphaDagger_apply]
        have hj1 : j.val ≠ 1 := fun hv => hj (Fin.ext hv)
        simp only [dualMultiTarget, dualMultiTargetVec, h3, hA3, hj1, ↓reduceIte, dite_true]
        by_cases hj2 : j.val = 2 <;> simp [hj2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- `X = 3, A = 2`: `α† = (0,0,1)`, `C' = (0,0,0)`: unique mismatch at `j = 2`
      rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin X)]
      · rw [alphaDagger_apply]
        simp only [dualMultiTarget, dualMultiTargetVec, h3, hA3, show (2 : ℕ) = 3 - 1 by omega,
          ↓reduceIte, dite_true, dite_false]
        simp
      · intro j _ hj
        rw [alphaDagger_apply]
        have hj2 : j.val ≠ 2 := fun hv => hj (Fin.ext hv)
        simp only [dualMultiTarget, dualMultiTargetVec, h3, hA3, show j.val ≠ 3 - 1 by omega,
          ↓reduceIte, dite_true, dite_false]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
  · -- `X ≥ 4`: `α† = (0,0,...,0,1)`, `C' = (0,1,0,...,0,1)`: unique mismatch at `j = 1`
    have hX4 : 4 ≤ X := by omega
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin X)]
    · rw [alphaDagger_apply]
      simp only [dualMultiTarget, dualMultiTargetVec, h3, show (1 : ℕ) ≠ X - 1 by omega,
        true_or, ↓reduceIte, dite_false]
      simp
    · intro j _ hj
      rw [alphaDagger_apply]
      have hj1 : j.val ≠ 1 := fun hv => hj (Fin.ext hv)
      simp only [dualMultiTarget, dualMultiTargetVec, h3, hj1, false_or, dite_false]
      by_cases hjL : j.val = X - 1 <;> simp [hjL]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Universal evaluation of `H_Multi` on any full-support minimizing diagonal centroid
(covers BOTH `pCirc` and `pCircBalanced` simultaneously for ALL `X ≥ 3, A ≥ 2`!). -/
lemma evalSubBell_dualMulti_of_minimizing [NeZero (settingBound X A)]
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    {R : Fin (settingBound X A) → (Fin X → Fin A) → Fin B → ℝ}
    (hR1 : ∀ y α, ∑ b : Fin B, R y α b = 1)
    (hRmin : ∀ y α, (∑ b : PosFin B, R y α b.val) * (facetFamilyMulti X A hX hA).ell y α =
      min 0 ((facetFamilyMulti X A hX hA).ell y α)) :
    let e := equivMulti hX hA
    evalSubBell (Finset.univ.erase (y0DualMulti hX hA)) (yStarDualMulti hX hA) 1
      (hxDualMulti X A)
      (fun y => cDualMultiRaw hX hA (e.symm y.val))
      (fun y => uDualMultiRaw hX hA (e.symm y.val))
      (pDiagSupport Finset.univ R) =
    ((A ^ X : ℕ) : ℝ)⁻¹ * R (e (Sum.inr (dualMultiTarget hX hA))) (alphaDagger hX hA) 0 := by
  intro e
  rw [evalSubBell_pDiagSupport (Finset.univ.erase (y0DualMulti hX hA)) (yStarDualMulti hX hA) 1
    (hxDualMulti X A) (hxDualMulti_zero X A) _ _ (fun y x => uDualMultiRaw_zero hX hA _ x)
    ⟨fun _ => 0, Finset.mem_univ _⟩ hR1]
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  congr 1
  let yT : Finset.univ.erase (y0DualMulti hX hA) :=
    ⟨e (Sum.inr (dualMultiTarget hX hA)), Finset.mem_erase.mpr
      ⟨(by intro h; cases e.injective h), Finset.mem_univ _⟩⟩
  have hterm_eq : ∀ α : Fin X → Fin A,
      (1 + ∑ x : Fin X, hxDualMulti X A x (α x)) +
        ∑ y : Finset.univ.erase (y0DualMulti hX hA),
          (∑ b : PosFin B, R y.val α b.val) * ellDualMultiRaw hX hA (e.symm y.val) α =
      if α = alphaDagger hX hA then R yT.val (alphaDagger hX hA) 0 else 0 := by
    intro α
    have hdet0 := dualMulti_det_eq_zero hX hA α
    have hdiff :
        (1 + ∑ x : Fin X, hxDualMulti X A x (α x)) +
          ∑ y : Finset.univ.erase (y0DualMulti hX hA),
            (∑ b : PosFin B, R y.val α b.val) * ellDualMultiRaw hX hA (e.symm y.val) α =
        ∑ y : Finset.univ.erase (y0DualMulti hX hA),
          ((∑ b : PosFin B, R y.val α b.val) * ellDualMultiRaw hX hA (e.symm y.val) α -
            min 0 (ellDualMultiRaw hX hA (e.symm y.val) α)) := by
      rw [Finset.sum_sub_distrib]; linarith
    rw [hdiff]
    rw [Finset.sum_eq_single yT]
    · have hyT_s : e.symm yT.val = Sum.inr (dualMultiTarget hX hA) := by simp [yT, e]
      rw [hyT_s]
      by_cases hα : α = alphaDagger hX hA
      · subst hα
        rw [ite_eq_left rfl]
        have hell' : ellDualMultiRaw hX hA (Sum.inr (dualMultiTarget hX hA)) (alphaDagger hX hA) =
          -1 := by
          rw [ellDualMultiRaw_target]
          have hall := (inTarget_forall_iff hX hA (alphaDagger hX hA)).mpr (Or.inr rfl)
          have h0 : (∑ j : Fin X,
            if ¬ inTarget hX hA j (alphaDagger hX hA j) then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [hall j]
          rw [h0]; ring
        rw [hell', min_eq_right (by norm_num)]
        have hsum1 := hR1 yT.val (alphaDagger hX hA)
        rw [sum_fin_eq_zero_add_pos] at hsum1
        linarith
      · rw [ite_eq_right hα]
        by_cases hC' : α = (dualMultiTarget hX hA).val
        · subst hC'
          have heq_ell : ellDualMultiRaw hX hA (Sum.inr (dualMultiTarget hX hA))
              (dualMultiTarget hX hA).val =
              (facetFamilyMulti X A hX hA).ell yT.val (dualMultiTarget hX hA).val := by
            rw [ellDualMultiRaw_target]
            have hall := dualMultiTarget_mem_inTarget hX hA
            have h0 : (∑ j : Fin X,
              if ¬ inTarget hX hA j ((dualMultiTarget hX hA).val j) then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => by simp [hall j]
            rw [h0, zero_sub]
            simp only [facetFamilyMulti, yT, e, Equiv.symm_apply_apply, ellMultiRaw, fixedCoords,
              cellVal, ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero, zero_sub]
          rw [heq_ell, hRmin yT.val _, sub_self]
        · -- `α ∉ {C'.1, α†}`: `0 ≤ ellDualMultiRaw C' α ≤ ellMultiRaw C' α`
          have hle_ell : ellDualMultiRaw hX hA (Sum.inr (dualMultiTarget hX hA)) α ≤
              (facetFamilyMulti X A hX hA).ell yT.val α := by
            rw [ellDualMultiRaw_target]
            simp only [facetFamilyMulti, yT, e, Equiv.symm_apply_apply, ellMultiRaw, fixedCoords,
              cellVal]
            have hsum_le : (∑ j : Fin X, if ¬ inTarget hX hA j (α j) then (1 : ℝ) else 0) ≤
                ∑ j : Fin X, if α j ≠ (dualMultiTarget hX hA).val j then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hin : inTarget hX hA j (α j)
              · simp only [hin, not_true_eq_false, ↓reduceIte]
                split_ifs <;> norm_num
              · have hne : α j ≠ (dualMultiTarget hX hA).val j := fun h =>
                  hin (h ▸ dualMultiTarget_mem_inTarget hX hA j)
                simp [hin, hne]
            linarith
          have hge0 : 0 ≤ ellDualMultiRaw hX hA (Sum.inr (dualMultiTarget hX hA)) α := by
            have hmin0 := min_ellDualMultiRaw_target hX hA α
            simp only [hC', hα, or_self, ↓reduceIte] at hmin0
            exact le_of_eq_of_le hmin0.symm (min_le_right _ _)
          by_cases h0 : ellDualMultiRaw hX hA (Sum.inr (dualMultiTarget hX hA)) α = 0
          · rw [h0, mul_zero, min_self, sub_self]
          · have hpos' : 0 < ellDualMultiRaw hX hA (Sum.inr (dualMultiTarget hX hA)) α :=
              lt_of_le_of_ne hge0 (Ne.symm h0)
            have hpos_ell : 0 < (facetFamilyMulti X A hX hA).ell yT.val α :=
              lt_of_lt_of_le hpos' hle_ell
            have hRpos0 : (∑ b : PosFin B, R yT.val α b.val) = 0 := by
              have hm := hRmin yT.val α
              rw [min_eq_left (le_of_lt hpos_ell)] at hm
              rcases mul_eq_zero.mp hm with hsum0 | hell0
              · exact hsum0
              · exact absurd hell0 (ne_of_gt hpos_ell)
            rw [hRpos0, zero_mul, min_eq_left hge0, sub_self]
    · intro y _ hy
      have hneT : e.symm y.val ≠ Sum.inr (dualMultiTarget hX hA) := fun h =>
        hy (Subtype.ext (by
          have : y.val = e (Sum.inr (dualMultiTarget hX hA)) := by rw [← h, e.apply_symm_apply]
          exact this))
      rw [ellDualMultiRaw_of_ne_target hX hA hneT α]
      split_ifs
      · have heq : ellMultiRaw hX hA (e.symm y.val) α =
            (facetFamilyMulti X A hX hA).ell y.val α := rfl
        rw [heq, hRmin y.val α, sub_self]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  dsimp only [ellDualMultiRaw] at hterm_eq
  rw [Finset.sum_congr rfl fun α _ => hterm_eq α]
  simp [yT]

/-- **Theorem 13 (Part 2 — Necessity for ALL `X ≥ 3, A ≥ 2, B ≥ 2`):** No `λ > optVis X A B`
keeps `(1 - λ) p° + λ p_Q` local on every deleted setting. -/
theorem optVis_necessity_multi {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    [NeZero (settingBound X A)] (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B)
    {lam : ℝ} (hgt : optVis X A B < lam) :
    ∃ y₀ : Fin (settingBound X A),
      ¬ IsLocalOn (Finset.univ.erase y₀)
        (mixBehavior (pCirc (B := B) (facetFamilyMulti X A hX hA))
          (pQMulti X A B hX hA hB) lam) := by
  refine ⟨y0DualMulti hX hA, fun hloc => ?_⟩
  let e := equivMulti hX hA
  have hnonneg := evalSubBell_nonneg_of_isLocalOn (yStarDualMulti hX hA) (h₀ := 1)
    (hx := hxDualMulti X A) (hxDualMulti_zero X A)
    (c := fun y => cDualMultiRaw hX hA (e.symm y.val))
    (u := fun y => uDualMultiRaw hX hA (e.symm y.val))
    (fun y x => uDualMultiRaw_zero hX hA (e.symm y.val) x)
    (fun α => le_of_eq (dualMulti_det_eq_zero hX hA α).symm) hloc
  rw [evalSubBell_convexComb, evalSubBell_dualMulti_pQMulti hX hA hB,
      pCirc_eq_pDiagSupport] at hnonneg
  have hRmin : ∀ y α, (∑ b : PosFin B, respR (B := B) (facetFamilyMulti X A hX hA) y α b.val) *
      (facetFamilyMulti X A hX hA).ell y α = min 0 ((facetFamilyMulti X A hX hA).ell y α) := by
    intro y α
    have hmul : (∑ b : PosFin B, respR (B := B) (facetFamilyMulti X A hX hA) y α b.val) *
        (facetFamilyMulti X A hX hA).ell y α =
        ∑ b : Fin B, respR (B := B) (facetFamilyMulti X A hX hA) y α b *
          ((if b ≠ 0 then (1 : ℝ) else 0) * (facetFamilyMulti X A hX hA).ell y α) := by
      rw [sum_fin_eq_zero_add_pos, Finset.sum_mul]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun b _ => by simp [b.property]
    rw [hmul]
    have heq : ∀ b : Fin B,
        respR (B := B) (facetFamilyMulti X A hX hA) y α b *
          ((if b ≠ 0 then (1 : ℝ) else 0) * (facetFamilyMulti X A hX hA).ell y α) =
        respR (B := B) (facetFamilyMulti X A hX hA) y α b *
          min 0 ((facetFamilyMulti X A hX hA).ell y α) := by
      intro b
      classical
      by_cases hb : b ∈ minSet (B := B) (facetFamilyMulti X A hX hA) y α
      · rw [(mem_minSet_iff _ y α b).mp hb]
      · have h0 : respR (B := B) (facetFamilyMulti X A hX hA) y α b = 0 := by
          unfold respR; rw [ite_eq_right hb]
        simp [h0]
    simp_rw [heq, ← Finset.sum_mul, sum_respR _ hB y α, one_mul]
  have hpCirc := evalSubBell_dualMulti_of_minimizing hX hA (sum_respR _ hB) hRmin
  have hell0 : (facetFamilyMulti X A hX hA).ell (e (Sum.inr (dualMultiTarget hX hA)))
      (alphaDagger hX hA) = 0 := by
    simp only [facetFamilyMulti, e, Equiv.symm_apply_apply]
    exact ellMultiRaw_target_alphaDagger hX hA
  dsimp only at hpCirc
  rw [respR_zero_of_ell_eq_zero _ _ _ hell0] at hpCirc
  rw [hpCirc] at hnonneg
  have hne : ¬(X = 2 ∧ A = 2) := by omega
  rw [optVis_of_ne hne] at hgt
  have hAXB_pos : (0 : ℝ) < ((A ^ X * B : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
  have hden_pos : (0 : ℝ) < 5 + ((A ^ X * B : ℕ) : ℝ) := by linarith
  have hlt_mul : (5 : ℝ) < lam * (5 + ((A ^ X * B : ℕ) : ℝ)) := (div_lt_iff₀ hden_pos).mp hgt
  have hcast : ((A ^ X : ℕ) : ℝ)⁻¹ * (B : ℝ)⁻¹ = (((A ^ X * B : ℕ) : ℝ))⁻¹ := by
    rw [← mul_inv, ← Nat.cast_mul]
  rw [hcast] at hnonneg
  have hmul_nonneg : 0 ≤ ((1 - lam) * (((A ^ X * B : ℕ) : ℝ))⁻¹ + lam * (-(1 : ℝ) / 5)) *
      ((A ^ X * B : ℕ) : ℝ) :=
    mul_nonneg hnonneg (le_of_lt hAXB_pos)
  have hsimp : ((1 - lam) * (((A ^ X * B : ℕ) : ℝ))⁻¹ + lam * (-(1 : ℝ) / 5)) *
      ((A ^ X * B : ℕ) : ℝ) =
      (1 - lam) - (lam * ((A ^ X * B : ℕ) : ℝ)) / 5 := by
    rw [add_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hAXB_pos), mul_one]
    ring
  rw [hsimp] at hmul_nonneg
  linarith

/-- **Theorem 14 (Part 2 — Necessity for ALL `X ≥ 3, A ≥ 2, B ≥ 2`):** No `λ > optVisBalanced X A`
keeps `(1 - λ) p̃° + λ p_Q` local on every deleted setting. -/
theorem optVisBalanced_necessity_multi {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    [NeZero (settingBound X A)] (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B)
    {lam : ℝ} (hgt : optVisBalanced X A < lam) :
    ∃ y₀ : Fin (settingBound X A),
      ¬ IsLocalOn (Finset.univ.erase y₀)
        (mixBehavior (pCircBalanced (B := B) (facetFamilyMulti X A hX hA))
          (pQMulti X A B hX hA hB) lam) := by
  refine ⟨y0DualMulti hX hA, fun hloc => ?_⟩
  let e := equivMulti hX hA
  have hnonneg := evalSubBell_nonneg_of_isLocalOn (yStarDualMulti hX hA) (h₀ := 1)
    (hx := hxDualMulti X A) (hxDualMulti_zero X A)
    (c := fun y => cDualMultiRaw hX hA (e.symm y.val))
    (u := fun y => uDualMultiRaw hX hA (e.symm y.val))
    (fun y x => uDualMultiRaw_zero hX hA (e.symm y.val) x)
    (fun α => le_of_eq (dualMulti_det_eq_zero hX hA α).symm) hloc
  rw [evalSubBell_convexComb, evalSubBell_dualMulti_pQMulti hX hA hB] at hnonneg
  unfold pCircBalanced at hnonneg
  have hpBal := evalSubBell_dualMulti_of_minimizing hX hA
    (sum_respRBalanced _ hB) (sum_pos_respRBalanced_mul_ell _ hB)
  have hell0 : (facetFamilyMulti X A hX hA).ell (e (Sum.inr (dualMultiTarget hX hA)))
      (alphaDagger hX hA) = 0 := by
    simp only [facetFamilyMulti, e, Equiv.symm_apply_apply]
    exact ellMultiRaw_target_alphaDagger hX hA
  dsimp only at hpBal
  rw [respRBalanced_zero_of_ell_eq_zero _ _ _ hell0] at hpBal
  rw [hpBal] at hnonneg
  have hne : ¬(X = 2 ∧ A = 2) := by omega
  rw [optVisBalanced_of_ne hne] at hgt
  have hAX_pos : (0 : ℝ) < ((A ^ X : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hden_pos : (0 : ℝ) < 5 + 2 * ((A ^ X : ℕ) : ℝ) := by linarith
  have hlt_mul : (5 : ℝ) < lam * (5 + 2 * ((A ^ X : ℕ) : ℝ)) := (div_lt_iff₀ hden_pos).mp hgt
  have hmul_nonneg : 0 ≤ ((1 - lam) * (((A ^ X : ℕ) : ℝ)⁻¹ * (1 / 2)) + lam * (-(1 : ℝ) / 5)) *
      (2 * ((A ^ X : ℕ) : ℝ)) :=
    mul_nonneg hnonneg (by linarith)
  have hsimp : ((1 - lam) * (((A ^ X : ℕ) : ℝ)⁻¹ * (1 / 2)) + lam * (-(1 : ℝ) / 5)) *
      (2 * ((A ^ X : ℕ) : ℝ)) =
      (1 - lam) - (lam * (2 * ((A ^ X : ℕ) : ℝ))) / 5 := by
    have hinv : (((A ^ X : ℕ) : ℝ)⁻¹ * (1 / 2)) * (2 * ((A ^ X : ℕ) : ℝ)) = 1 := by
      calc
        (((A ^ X : ℕ) : ℝ)⁻¹ * (1 / 2)) * (2 * ((A ^ X : ℕ) : ℝ))
          = (((A ^ X : ℕ) : ℝ)⁻¹ * ((A ^ X : ℕ) : ℝ)) * ((1 / 2 : ℝ) * 2) := by ring
        _ = 1 * 1 := by rw [inv_mul_cancel₀ (ne_of_gt hAX_pos)]; norm_num
        _ = 1 := mul_one 1
    calc
      ((1 - lam) * (((A ^ X : ℕ) : ℝ)⁻¹ * (1 / 2)) + lam * (-(1 : ℝ) / 5)) * (2 * ((A ^ X : ℕ) : ℝ))
        = (1 - lam) * ((((A ^ X : ℕ) : ℝ)⁻¹ * (1 / 2)) * (2 * ((A ^ X : ℕ) : ℝ))) +
            lam * (-(1 : ℝ) / 5) * (2 * ((A ^ X : ℕ) : ℝ)) := by ring
      _ = (1 - lam) - (lam * (2 * ((A ^ X : ℕ) : ℝ))) / 5 := by rw [hinv]; ring
  rw [hsimp] at hmul_nonneg
  linarith

end DualMulti


end SharpBell

end

end Papers.bell_setting_bound
