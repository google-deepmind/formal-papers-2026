/-
Copyright (c) 2026 Marc Duponcheel and Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marc Duponcheel, Luc Duponcheel
-/
module

public import Papers.incremental_nc_coins.Defs

/-!
# Infinite Families of Incremental Cyclic Latin Squares ($F_1$–$F_4$)

Constructs and verifies four infinite families of incremental cyclic Latin squares
`cyclicLatinSquare σ : LatinSquare (Fin n)` covering all `n ≥ 4` except `n ∈ {4, 6, 8, 9, 15, 21}`:

- **Family $F_1$ (`case_fam1`):** `n % 6 = 1 ∨ n % 6 = 5` (all `n ≥ 5`).
- **Family $F_2$ (`case_fam2`):** `n % 6 = 2 ∨ n % 6 = 4` for `n ≥ 10`.
- **Family $F_3$ (`case_fam3`):** `n % 6 = 3` for `n ≥ 27`.
- **Family $F_4$ (`case_fam4`):** `n % 6 = 0` for `n ≥ 12`.
-/

namespace Papers.incremental_nc_coins

public section

variable {n : ℕ}

/-! ### Family $F_1$: `n % 6 = 1 ∨ n % 6 = 5` -/

/-- Column function for Family $F_1$, computing `(-2 * j) % n`. -/
private def cif1 (j : Fin n) : ℕ :=
  if j.val = 0 then 0
  else if 2 * j.val < n then n - 2 * j.val
  else 2 * n - 2 * j.val

private lemma cif1_prop (j : Fin n) :
    (j.val = 0 ∧ cif1 j = 0) ∨
    (j.val > 0 ∧ 2 * j.val < n ∧ cif1 j = n - 2 * j.val) ∨
    (j.val > 0 ∧ 2 * j.val ≥ n ∧ cif1 j = 2 * n - 2 * j.val) := by
  dsimp only [cif1]
  split_ifs <;> omega

/-- **Family $F_1$:** Existence of an incremental cyclic `LatinSquare (Fin n)` whenever
`n % 6 = 1 ∨ n % 6 = 5`. -/
theorem case_fam1 (hmod : n % 6 = 1 ∨ n % 6 = 5) :
    ∃ σ : Equiv.Perm (Fin n),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) := by
  apply exists_cyclic_incremental_of_majorants cif1 (splitMod cif1) (splitMod cif1)
  · intro j; have := cif1_prop j; omega
  · intro j₁ j₂ heq
    have := cif1_prop j₁; have := cif1_prop j₂
    exact Fin.ext (by omega)
  · intro _ _; exact le_rfl
  · intro _ _; exact le_rfl
  · intro (i₁, j₁) (i₂, j₂) hs hfeq
    apply cell_ext_of_sum hs; simp only [sumOf_mk] at hs
    have := cif1_prop j₁; have := cif1_prop j₂
    have := splitMod_prop cif1 i₁ j₁; have := splitMod_prop cif1 i₂ j₂
    omega
  · intro (i₁, j₁) (i₂, j₂) hd hfeq
    apply cell_ext_of_diff hd; simp only [diffOf_mk] at hd
    have := cif1_prop j₁; have := cif1_prop j₂
    have := splitMod_prop cif1 i₁ j₁; have := splitMod_prop cif1 i₂ j₂
    omega

/-! ### Family $F_2$: `n % 6 = 2 ∨ n % 6 = 4`, `n ≥ 10` -/

/-- Column function for Family $F_2$. -/
private def cif2 (j : Fin n) : ℕ :=
  let m := n / 2
  if j.val < m then
    if 2 * j.val + m + 1 < n then 2 * j.val + m + 1
    else 2 * j.val + m + 1 - n
  else
    if 2 * (j.val - m) + m + 4 < n then 2 * (j.val - m) + m + 4
    else 2 * (j.val - m) + m + 4 - n

/-- Sum-diagonal majorant for Family $F_2$. -/
private def sifs2 : Fin n × Fin n → ℕ
  | (i, j) =>
    if i.val < 3 ∧ j.val ≥ n - 3 then j.val - (n - 3)
    else splitMod cif2 (i, j)

/-- Difference-diagonal majorant for Family $F_2$. -/
private def sifd2 : Fin n × Fin n → ℕ
  | (i, j) =>
    if i.val = n - 1 ∧ j.val = n - 1 then 1
    else splitMod cif2 (i, j)

private lemma cif2_lt (j : Fin n) (hj : j.val < n / 2) :
    (2 * j.val + n / 2 + 1 < n ∧ cif2 j = 2 * j.val + n / 2 + 1) ∨
    (2 * j.val + n / 2 + 1 ≥ n ∧ cif2 j = 2 * j.val + n / 2 + 1 - n) := by
  dsimp only [cif2]
  split_ifs <;> omega

private lemma cif2_ge (j : Fin n) (hj : ¬ j.val < n / 2) :
    (2 * (j.val - n / 2) + n / 2 + 4 < n ∧
      cif2 j = 2 * (j.val - n / 2) + n / 2 + 4) ∨
    (2 * (j.val - n / 2) + n / 2 + 4 ≥ n ∧
      cif2 j = 2 * (j.val - n / 2) + n / 2 + 4 - n) := by
  dsimp only [cif2]
  split_ifs <;> omega

private lemma cif2_lt_prop (i j : Fin n) (hge : n ≥ 10) (heven : n % 2 = 0)
    (hj : j.val < n / 2) :
    sifs2 (i, j) = splitMod cif2 (i, j) ∧
    sifd2 (i, j) = splitMod cif2 (i, j) ∧
    splitMod cif2 (i, j) < n ∧
    (splitMod cif2 (i, j) = i.val + 2 * j.val + n / 2 + 1 ∨
     splitMod cif2 (i, j) + n = i.val + 2 * j.val + n / 2 + 1 ∨
     splitMod cif2 (i, j) + 2 * n = i.val + 2 * j.val + n / 2 + 1) := by
  have hc := cif2_lt j hj
  have hv := splitMod_prop cif2 i j
  have hs : sifs2 (i, j) = splitMod cif2 (i, j) := by
    dsimp only [sifs2]; generalize splitMod cif2 (i, j) = l; split_ifs <;> omega
  have hd : sifd2 (i, j) = splitMod cif2 (i, j) := by
    dsimp only [sifd2]; generalize splitMod cif2 (i, j) = l; split_ifs <;> omega
  omega

private lemma sifs2_ge_prop (i j : Fin n) (hge : n ≥ 10) (heven : n % 2 = 0)
    (hj : ¬ j.val < n / 2) :
    sifs2 (i, j) ≤ splitMod cif2 (i, j) ∧ sifs2 (i, j) < n ∧
    ((i.val < 3 ∧ j.val ≥ n - 3 ∧ sifs2 (i, j) = j.val - (n - 3)) ∨
     ((i.val ≥ 3 ∨ j.val < n - 3) ∧
      (sifs2 (i, j) + n = i.val + 2 * j.val + n / 2 + 4 ∨
       sifs2 (i, j) + 2 * n = i.val + 2 * j.val + n / 2 + 4 ∨
       sifs2 (i, j) + 3 * n = i.val + 2 * j.val + n / 2 + 4))) := by
  have hc := cif2_ge j hj
  have hv := splitMod_prop cif2 i j
  dsimp only [sifs2]
  split_ifs <;> omega

private lemma sifd2_ge_prop (i j : Fin n) (hge : n ≥ 10) (heven : n % 2 = 0)
    (hj : ¬ j.val < n / 2) :
    sifd2 (i, j) ≤ splitMod cif2 (i, j) ∧ sifd2 (i, j) < n ∧
    ((i.val = n - 1 ∧ j.val = n - 1 ∧ sifd2 (i, j) = 1) ∨
     (i.val + j.val < 2 * n - 2 ∧
      (sifd2 (i, j) + n = i.val + 2 * j.val + n / 2 + 4 ∨
       sifd2 (i, j) + 2 * n = i.val + 2 * j.val + n / 2 + 4 ∨
       sifd2 (i, j) + 3 * n = i.val + 2 * j.val + n / 2 + 4))) := by
  have hc := cif2_ge j hj
  have hv := splitMod_prop cif2 i j
  dsimp only [sifd2]
  split_ifs <;> omega

/-- **Family $F_2$:** Existence of an incremental cyclic `LatinSquare (Fin n)` whenever
`n % 6 = 2 ∨ n % 6 = 4` and `n ≥ 10`. -/
theorem case_fam2 (hmod : n % 6 = 2 ∨ n % 6 = 4) (hge : n ≥ 10) :
    ∃ σ : Equiv.Perm (Fin n),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) := by
  have heven : n % 2 = 0 := by omega
  apply exists_cyclic_incremental_of_majorants cif2 sifs2 sifd2
  · intro j
    by_cases h1 : j.val < n / 2
    · have := cif2_lt j h1; omega
    · have := cif2_ge j h1; omega
  · intro j₁ j₂ heq
    apply Fin.ext
    by_cases h1 : j₁.val < n / 2 <;> by_cases h2 : j₂.val < n / 2
    · have := cif2_lt j₁ h1; have := cif2_lt j₂ h2; omega
    · have := cif2_lt j₁ h1; have := cif2_ge j₂ h2; omega
    · have := cif2_ge j₁ h1; have := cif2_lt j₂ h2; omega
    · have := cif2_ge j₁ h1; have := cif2_ge j₂ h2; omega
  · intro i j
    by_cases h1 : j.val < n / 2
    · obtain ⟨hfs, _, _, _⟩ := cif2_lt_prop i j hge heven h1
      exact hfs.le
    · obtain ⟨hfs, _, _⟩ := sifs2_ge_prop i j hge heven h1
      exact hfs
  · intro i j
    by_cases h1 : j.val < n / 2
    · obtain ⟨_, hfd, _, _⟩ := cif2_lt_prop i j hge heven h1
      exact hfd.le
    · obtain ⟨hfd, _, _⟩ := sifd2_ge_prop i j hge heven h1
      exact hfd
  · intro (i₁, j₁) (i₂, j₂) hs hfeq
    apply cell_ext_of_sum hs; simp only [sumOf_mk] at hs
    by_cases h1 : j₁.val < n / 2 <;> by_cases h2 : j₂.val < n / 2
    · have := cif2_lt_prop i₁ j₁ hge heven h1
      have := cif2_lt_prop i₂ j₂ hge heven h2; omega
    · have := cif2_lt_prop i₁ j₁ hge heven h1
      have := sifs2_ge_prop i₂ j₂ hge heven h2; omega
    · have := sifs2_ge_prop i₁ j₁ hge heven h1
      have := cif2_lt_prop i₂ j₂ hge heven h2; omega
    · have := sifs2_ge_prop i₁ j₁ hge heven h1
      have := sifs2_ge_prop i₂ j₂ hge heven h2; omega
  · intro (i₁, j₁) (i₂, j₂) hd hfeq
    apply cell_ext_of_diff hd; simp only [diffOf_mk] at hd
    by_cases h1 : j₁.val < n / 2 <;> by_cases h2 : j₂.val < n / 2
    · have := cif2_lt_prop i₁ j₁ hge heven h1
      have := cif2_lt_prop i₂ j₂ hge heven h2; omega
    · have := cif2_lt_prop i₁ j₁ hge heven h1
      have := sifd2_ge_prop i₂ j₂ hge heven h2; omega
    · have := sifd2_ge_prop i₁ j₁ hge heven h1
      have := cif2_lt_prop i₂ j₂ hge heven h2; omega
    · have := sifd2_ge_prop i₁ j₁ hge heven h1
      have := sifd2_ge_prop i₂ j₂ hge heven h2; omega

/-! ### Family $F_3$: `n % 6 = 3`, `n ≥ 27` -/

/-- Column function for Family $F_3$. -/
private def cif3 (j : Fin n) : ℕ :=
  let k := n / 3
  if j.val < k then
    if 3 * j.val + 2 * k < n then 3 * j.val + 2 * k
    else 3 * j.val + 2 * k - n
  else if j.val < 2 * k then
    if 3 * (j.val - k) + 2 * k + 4 < n then 3 * (j.val - k) + 2 * k + 4
    else 3 * (j.val - k) + 2 * k + 4 - n
  else
    if 3 * (j.val - 2 * k) + 2 * k + 8 < n then 3 * (j.val - 2 * k) + 2 * k + 8
    else 3 * (j.val - 2 * k) + 2 * k + 8 - n

/-- Sum-diagonal majorant for Family $F_3$. -/
private def sifs3 : Fin n × Fin n → ℕ
  | (i, j) =>
    let l := splitMod cif3 (i, j)
    let k := n / 3
    if i.val < 4 ∧ (j.val = n - 4 ∨ j.val = n - 3) then l - k
    else if i.val < 4 ∧ (j.val = n - 2 ∨ j.val = n - 1) then l - 2 * k
    else l

/-- Difference-diagonal majorant for Family $F_3$. -/
private def sifd3 : Fin n × Fin n → ℕ
  | (i, j) =>
    let l := splitMod cif3 (i, j)
    let k := n / 3
    if i.val ≥ n - 2 ∧ j.val = n - 2 then l - 2 * k
    else if i.val ≥ n - 2 ∧ j.val = n - 1 then l - k
    else l

private lemma cif3_0 (j : Fin n) (hj : j.val < n / 3) :
    (3 * j.val + 2 * (n / 3) < n ∧ cif3 j = 3 * j.val + 2 * (n / 3)) ∨
    (3 * j.val + 2 * (n / 3) ≥ n ∧ cif3 j = 3 * j.val + 2 * (n / 3) - n) := by
  dsimp only [cif3]; split_ifs <;> omega

private lemma cif3_1 (j : Fin n) (hj1 : ¬ j.val < n / 3) (hj2 : j.val < 2 * (n / 3)) :
    (3 * (j.val - n / 3) + 2 * (n / 3) + 4 < n ∧
      cif3 j = 3 * (j.val - n / 3) + 2 * (n / 3) + 4) ∨
    (3 * (j.val - n / 3) + 2 * (n / 3) + 4 ≥ n ∧
      cif3 j = 3 * (j.val - n / 3) + 2 * (n / 3) + 4 - n) := by
  dsimp only [cif3]; split_ifs <;> omega

private lemma cif3_2 (j : Fin n) (hj1 : ¬ j.val < n / 3) (hj2 : ¬ j.val < 2 * (n / 3)) :
    (3 * (j.val - 2 * (n / 3)) + 2 * (n / 3) + 8 < n ∧
      cif3 j = 3 * (j.val - 2 * (n / 3)) + 2 * (n / 3) + 8) ∨
    (3 * (j.val - 2 * (n / 3)) + 2 * (n / 3) + 8 ≥ n ∧
      cif3 j = 3 * (j.val - 2 * (n / 3)) + 2 * (n / 3) + 8 - n) := by
  dsimp only [cif3]; split_ifs <;> omega

private lemma cif3_0_prop (i j : Fin n) (hmod : n % 6 = 3) (hge : n ≥ 27)
    (hj : j.val < n / 3) :
    sifs3 (i, j) = splitMod cif3 (i, j) ∧
    sifd3 (i, j) = splitMod cif3 (i, j) ∧
    splitMod cif3 (i, j) < n ∧
    (splitMod cif3 (i, j) = i.val + 3 * j.val + 2 * (n / 3) ∨
     splitMod cif3 (i, j) + n = i.val + 3 * j.val + 2 * (n / 3) ∨
     splitMod cif3 (i, j) + 2 * n = i.val + 3 * j.val + 2 * (n / 3)) := by
  have hs : sifs3 (i, j) = splitMod cif3 (i, j) := by
    dsimp only [sifs3]; generalize splitMod cif3 (i, j) = l; split_ifs <;> omega
  have hd : sifd3 (i, j) = splitMod cif3 (i, j) := by
    dsimp only [sifd3]; generalize splitMod cif3 (i, j) = l; split_ifs <;> omega
  have hc := cif3_0 j hj
  have hv := splitMod_prop cif3 i j
  omega

private lemma cif3_1_prop (i j : Fin n) (hmod : n % 6 = 3) (hge : n ≥ 27)
    (hj1 : ¬ j.val < n / 3) (hj2 : j.val < 2 * (n / 3)) :
    sifs3 (i, j) = splitMod cif3 (i, j) ∧
    sifd3 (i, j) = splitMod cif3 (i, j) ∧
    splitMod cif3 (i, j) < n ∧
    (splitMod cif3 (i, j) + n = i.val + 3 * j.val + 2 * (n / 3) + 4 ∨
     splitMod cif3 (i, j) + 2 * n = i.val + 3 * j.val + 2 * (n / 3) + 4 ∨
     splitMod cif3 (i, j) + 3 * n = i.val + 3 * j.val + 2 * (n / 3) + 4) := by
  have hs : sifs3 (i, j) = splitMod cif3 (i, j) := by
    dsimp only [sifs3]; generalize splitMod cif3 (i, j) = l; split_ifs <;> omega
  have hd : sifd3 (i, j) = splitMod cif3 (i, j) := by
    dsimp only [sifd3]; generalize splitMod cif3 (i, j) = l; split_ifs <;> omega
  have hc := cif3_1 j hj1 hj2
  have hv := splitMod_prop cif3 i j
  omega

private lemma sifs3_2_prop (i j : Fin n) (hmod : n % 6 = 3) (hge : n ≥ 27)
    (hj1 : ¬ j.val < n / 3) (hj2 : ¬ j.val < 2 * (n / 3)) :
    sifs3 (i, j) < n ∧
    ((i.val < 4 ∧ (j.val = n - 4 ∨ j.val = n - 3) ∧
        sifs3 (i, j) + 3 * n = i.val + 3 * j.val + n / 3 + 8) ∨
     (i.val < 4 ∧ (j.val = n - 2 ∨ j.val = n - 1) ∧
        sifs3 (i, j) + 3 * n = i.val + 3 * j.val + 8) ∨
     ((i.val ≥ 4 ∨ j.val < n - 4) ∧
      (sifs3 (i, j) + 2 * n = i.val + 3 * j.val + 2 * (n / 3) + 8 ∨
       sifs3 (i, j) + 3 * n = i.val + 3 * j.val + 2 * (n / 3) + 8 ∨
       sifs3 (i, j) + 4 * n = i.val + 3 * j.val + 2 * (n / 3) + 8))) := by
  have hc := cif3_2 j hj1 hj2
  have hv := splitMod_prop cif3 i j
  dsimp only [sifs3]
  split_ifs with h1 h2
  · obtain ⟨h1a, h1b⟩ := h1
    refine ⟨by omega, Or.inl ⟨h1a, h1b, by omega⟩⟩
  · obtain ⟨h2a, h2b⟩ := h2
    refine ⟨by omega, Or.inr (Or.inl ⟨h2a, h2b, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

private lemma sifd3_2_prop (i j : Fin n) (hmod : n % 6 = 3) (hge : n ≥ 27)
    (hj1 : ¬ j.val < n / 3) (hj2 : ¬ j.val < 2 * (n / 3)) :
    sifd3 (i, j) < n ∧
    ((i.val ≥ n - 2 ∧ j.val = n - 2 ∧ sifd3 (i, j) + n = i.val + 2) ∨
     (i.val ≥ n - 2 ∧ j.val = n - 1 ∧ sifd3 (i, j) + 2 * (n / 3) = i.val + 5) ∨
     ((i.val < n - 2 ∨ j.val < n - 2) ∧
      (sifd3 (i, j) + 2 * n = i.val + 3 * j.val + 2 * (n / 3) + 8 ∨
       sifd3 (i, j) + 3 * n = i.val + 3 * j.val + 2 * (n / 3) + 8 ∨
       sifd3 (i, j) + 4 * n = i.val + 3 * j.val + 2 * (n / 3) + 8))) := by
  have hc := cif3_2 j hj1 hj2
  have hv := splitMod_prop cif3 i j
  dsimp only [sifd3]
  split_ifs with h1 h2
  · obtain ⟨h1a, h1b⟩ := h1
    refine ⟨by omega, Or.inl ⟨h1a, h1b, by omega⟩⟩
  · obtain ⟨h2a, h2b⟩ := h2
    refine ⟨by omega, Or.inr (Or.inl ⟨h2a, h2b, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

private lemma cif3_lt_n (hmod : n % 6 = 3) (hge : n ≥ 27) (j : Fin n) : cif3 j < n := by
  by_cases h1 : j.val < n / 3
  · have := cif3_0 j h1; omega
  · by_cases h2 : j.val < 2 * (n / 3)
    · have := cif3_1 j h1 h2; omega
    · have := cif3_2 j h1 h2; omega

private lemma cif3_inj (hmod : n % 6 = 3)
    (j₁ j₂ : Fin n) (heq : cif3 j₁ = cif3 j₂) : j₁ = j₂ := by
  apply Fin.ext
  by_cases h1a : j₁.val < n / 3 <;> by_cases h2a : j₂.val < n / 3
  · have := cif3_0 j₁ h1a; have := cif3_0 j₂ h2a; omega
  · by_cases h2b : j₂.val < 2 * (n / 3)
    · have := cif3_0 j₁ h1a; have := cif3_1 j₂ h2a h2b; omega
    · have := cif3_0 j₁ h1a; have := cif3_2 j₂ h2a h2b; omega
  · by_cases h1b : j₁.val < 2 * (n / 3)
    · have := cif3_1 j₁ h1a h1b; have := cif3_0 j₂ h2a; omega
    · have := cif3_2 j₁ h1a h1b; have := cif3_0 j₂ h2a; omega
  · by_cases h1b : j₁.val < 2 * (n / 3) <;> by_cases h2b : j₂.val < 2 * (n / 3)
    · have := cif3_1 j₁ h1a h1b; have := cif3_1 j₂ h2a h2b; omega
    · have := cif3_1 j₁ h1a h1b; have := cif3_2 j₂ h2a h2b; omega
    · have := cif3_2 j₁ h1a h1b; have := cif3_1 j₂ h2a h2b; omega
    · have := cif3_2 j₁ h1a h1b; have := cif3_2 j₂ h2a h2b; omega

private lemma sifs3_sum_inj (hmod : n % 6 = 3) (hge : n ≥ 27) :
    ∀ ij₁ ij₂ : Fin n × Fin n,
      sumOf ij₁ = sumOf ij₂ → sifs3 ij₁ = sifs3 ij₂ → ij₁ = ij₂ := by
  intro (i₁, j₁) (i₂, j₂) hs hfeq
  apply cell_ext_of_sum hs; simp only [sumOf_mk] at hs
  by_cases h1a : j₁.val < n / 3 <;> by_cases h2a : j₂.val < n / 3
  · have := cif3_0_prop i₁ j₁ hmod hge h1a
    have := cif3_0_prop i₂ j₂ hmod hge h2a; omega
  · by_cases h2b : j₂.val < 2 * (n / 3)
    · have := cif3_0_prop i₁ j₁ hmod hge h1a
      have := cif3_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := cif3_0_prop i₁ j₁ hmod hge h1a
      have := sifs3_2_prop i₂ j₂ hmod hge h2a h2b; omega
  · by_cases h1b : j₁.val < 2 * (n / 3)
    · have := cif3_1_prop i₁ j₁ hmod hge h1a h1b
      have := cif3_0_prop i₂ j₂ hmod hge h2a; omega
    · have := sifs3_2_prop i₁ j₁ hmod hge h1a h1b
      have := cif3_0_prop i₂ j₂ hmod hge h2a; omega
  · by_cases h1b : j₁.val < 2 * (n / 3) <;> by_cases h2b : j₂.val < 2 * (n / 3)
    · have := cif3_1_prop i₁ j₁ hmod hge h1a h1b
      have := cif3_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := cif3_1_prop i₁ j₁ hmod hge h1a h1b
      have := sifs3_2_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := sifs3_2_prop i₁ j₁ hmod hge h1a h1b
      have := cif3_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := sifs3_2_prop i₁ j₁ hmod hge h1a h1b
      have := sifs3_2_prop i₂ j₂ hmod hge h2a h2b; omega

private lemma sifd3_diff_inj (hmod : n % 6 = 3) (hge : n ≥ 27) :
    ∀ ij₁ ij₂ : Fin n × Fin n,
      diffOf ij₁ = diffOf ij₂ → sifd3 ij₁ = sifd3 ij₂ → ij₁ = ij₂ := by
  intro (i₁, j₁) (i₂, j₂) hd hfeq
  apply cell_ext_of_diff hd; simp only [diffOf_mk] at hd
  by_cases h1a : j₁.val < n / 3 <;> by_cases h2a : j₂.val < n / 3
  · have := cif3_0_prop i₁ j₁ hmod hge h1a
    have := cif3_0_prop i₂ j₂ hmod hge h2a; omega
  · by_cases h2b : j₂.val < 2 * (n / 3)
    · have := cif3_0_prop i₁ j₁ hmod hge h1a
      have := cif3_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := cif3_0_prop i₁ j₁ hmod hge h1a
      have := sifd3_2_prop i₂ j₂ hmod hge h2a h2b; omega
  · by_cases h1b : j₁.val < 2 * (n / 3)
    · have := cif3_1_prop i₁ j₁ hmod hge h1a h1b
      have := cif3_0_prop i₂ j₂ hmod hge h2a; omega
    · have := sifd3_2_prop i₁ j₁ hmod hge h1a h1b
      have := cif3_0_prop i₂ j₂ hmod hge h2a; omega
  · by_cases h1b : j₁.val < 2 * (n / 3) <;> by_cases h2b : j₂.val < 2 * (n / 3)
    · have := cif3_1_prop i₁ j₁ hmod hge h1a h1b
      have := cif3_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := cif3_1_prop i₁ j₁ hmod hge h1a h1b
      have := sifd3_2_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := sifd3_2_prop i₁ j₁ hmod hge h1a h1b
      have := cif3_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := sifd3_2_prop i₁ j₁ hmod hge h1a h1b
      have := sifd3_2_prop i₂ j₂ hmod hge h2a h2b; omega

/-- **Family $F_3$:** Existence of an incremental cyclic `LatinSquare (Fin n)` whenever
`n % 6 = 3` and `n ≥ 27`. -/
theorem case_fam3 (hmod : n % 6 = 3) (hge : n ≥ 27) :
    ∃ σ : Equiv.Perm (Fin n),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) :=
  exists_cyclic_incremental_of_majorants cif3 sifs3 sifd3
    (cif3_lt_n hmod hge)
    (cif3_inj hmod)
    (fun i j => by dsimp only [sifs3]; generalize splitMod cif3 (i, j) = l; split_ifs <;> omega)
    (fun i j => by dsimp only [sifd3]; generalize splitMod cif3 (i, j) = l; split_ifs <;> omega)
    (sifs3_sum_inj hmod hge)
    (sifd3_diff_inj hmod hge)

/-! ### Family $F_4$: `n % 6 = 0`, `n ≥ 12` -/

/-- Column function for Family $F_4$. -/
private def cif4 (j : Fin n) : ℕ :=
  let m := n / 2
  if j.val = 0 then n - 2
  else if j.val < m - 2 then 2 * j.val + 2
  else if j.val = m - 2 then 0
  else if j.val < n - 1 then 2 * (j.val - (m - 1)) + 1
  else 2

/-- Sum-diagonal majorant for Family $F_4$. -/
private def sifs4 : Fin n × Fin n → ℕ
  | (i, j) =>
    if j.val = n / 2 - 1 ∧ i.val < n - 1 then splitMod cif4 (i, j) - 1
    else if j.val = n - 5 ∧ i.val + j.val < n then splitMod cif4 (i, j) - (n / 2 - 2)
    else if j.val = n - 1 ∧ i.val < 2 then splitMod cif4 (i, j) - 1
    else splitMod cif4 (i, j)

/-- Difference-diagonal majorant for Family $F_4$. -/
private def sifd4 : Fin n × Fin n → ℕ
  | (i, j) =>
    let l := splitMod cif4 (i, j)
    let m := n / 2
    let k := n / 3
    if 1 + k ≤ j.val ∧ j.val ≤ m - 3 ∧ i.val ≥ k then l - 1
    else if j.val = m - 1 + k ∧ i.val ≥ k ∧ i.val < 2 * k then l - 1
    else if j.val = m - 1 + k ∧ i.val ≥ 2 * k ∧ n = 12 then l - 4
    else if j.val = m - 1 + k ∧ i.val ≥ 2 * k ∧ n ≠ 12 then l - 5
    else if m + k ≤ j.val ∧ j.val ≤ n - 2 ∧ i.val ≥ k then l - 2
    else l

private lemma cif4_lt (j : Fin n) (hj : j.val < n / 2 - 1) :
    (j.val = 0 ∧ cif4 j = n - 2) ∨
    (1 ≤ j.val ∧ j.val < n / 2 - 2 ∧ cif4 j = 2 * j.val + 2) ∨
    (j.val = n / 2 - 2 ∧ cif4 j = 0) := by
  dsimp only [cif4]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, h2, rfl⟩)
  · exact Or.inr (Or.inr ⟨h3, rfl⟩)
  · omega
  · omega

private lemma cif4_ge (j : Fin n) (hge : n ≥ 12) (hj : ¬ j.val < n / 2 - 1) :
    (n / 2 - 1 ≤ j.val ∧ j.val < n - 1 ∧
      cif4 j = 2 * (j.val - (n / 2 - 1)) + 1) ∨
    (j.val = n - 1 ∧ cif4 j = 2) := by
  dsimp only [cif4]; split_ifs <;> omega

private lemma sifs4_0_prop (i j : Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj : j.val < n / 2 - 1) :
    sifs4 (i, j) < n ∧
    ((j.val = 0 ∧ (sifs4 (i, j) = i.val + n - 2 ∨ sifs4 (i, j) + 2 = i.val)) ∨
     (1 ≤ j.val ∧ j.val < n / 2 - 2 ∧
      (sifs4 (i, j) = i.val + 2 * j.val + 2 ∨
       sifs4 (i, j) + n = i.val + 2 * j.val + 2)) ∨
     (j.val = n / 2 - 2 ∧ sifs4 (i, j) = i.val)) := by
  have hs : sifs4 (i, j) = splitMod cif4 (i, j) := by
    dsimp only [sifs4]
    split_ifs <;> omega
  have hc := cif4_lt j hj
  have hv := splitMod_prop cif4 i j
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · refine ⟨by omega, Or.inl ⟨h1, by omega⟩⟩
  · refine ⟨by omega, Or.inr (Or.inl ⟨h1, h2, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨h1, by omega⟩)⟩

private lemma sifs4_1_prop (i j : Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj1 : ¬ j.val < n / 2 - 1) (hj2 : j.val < n - 5) :
    sifs4 (i, j) < n ∧
    ((j.val = n / 2 - 1 ∧ i.val < n - 1 ∧ sifs4 (i, j) = i.val) ∨
     (j.val = n / 2 - 1 ∧ i.val = n - 1 ∧ sifs4 (i, j) = 0) ∨
     (n / 2 ≤ j.val ∧ j.val < n - 5 ∧
      (sifs4 (i, j) + n = i.val + 2 * j.val + 3 ∨
       sifs4 (i, j) + 2 * n = i.val + 2 * j.val + 3))) := by
  have hc := cif4_ge j hge hj1
  have hv := splitMod_prop cif4 i j
  by_cases hs1 : j.val = n / 2 - 1 ∧ i.val < n - 1
  · have hs : sifs4 (i, j) = splitMod cif4 (i, j) - 1 := by
      dsimp only [sifs4]; split_ifs; rfl
    obtain ⟨hs1a, hs1b⟩ := hs1
    refine ⟨by omega, Or.inl ⟨hs1a, hs1b, by omega⟩⟩
  · have hs : sifs4 (i, j) = splitMod cif4 (i, j) := by
      dsimp only [sifs4]; split_ifs <;> omega
    by_cases hjm : j.val = n / 2 - 1
    · refine ⟨by omega, Or.inr (Or.inl ⟨hjm, by omega, by omega⟩)⟩
    · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, hj2, by omega⟩)⟩

private lemma sifs4_2_prop (i j : Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj2 : ¬ j.val < n - 5) :
    sifs4 (i, j) < n ∧
    ((j.val = n - 5 ∧ i.val < 5 ∧ sifs4 (i, j) = i.val + n / 2 - 5) ∨
     (j.val = n - 1 ∧ i.val < 2 ∧ sifs4 (i, j) = i.val + 1) ∨
     (j.val = n - 1 ∧ i.val ≥ 2 ∧
      (sifs4 (i, j) = i.val + 2 ∨ sifs4 (i, j) + n = i.val + 2)) ∨
     (j.val < n - 1 ∧ (j.val ≠ n - 5 ∨ i.val ≥ 5) ∧
      (sifs4 (i, j) + n = i.val + 2 * j.val + 3 ∨
       sifs4 (i, j) + 2 * n = i.val + 2 * j.val + 3))) := by
  have hc := cif4_ge j hge (by omega)
  by_cases hjn1 : j.val = n - 1
  · have hcval : cif4 j = 2 := by
      rcases hc with ⟨_, _, _⟩ | ⟨_, h⟩ <;> omega
    clear hc
    by_cases hi2 : i.val < 2
    · have hs : sifs4 (i, j) = splitMod cif4 (i, j) - 1 := by
        dsimp only [sifs4]; split_ifs <;> omega
      have hv := splitMod_prop cif4 i j
      refine ⟨by omega, Or.inr (Or.inl ⟨hjn1, hi2, by omega⟩)⟩
    · have hs : sifs4 (i, j) = splitMod cif4 (i, j) := by
        dsimp only [sifs4]; split_ifs <;> omega
      have hv := splitMod_prop cif4 i j
      refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hjn1, by omega, by omega⟩))⟩
  · have hcval : cif4 j = 2 * (j.val - (n / 2 - 1)) + 1 := by
      rcases hc with ⟨_, _, h⟩ | ⟨_, _⟩ <;> omega
    clear hc
    by_cases hj5 : j.val = n - 5 ∧ i.val < 5
    · have hs : sifs4 (i, j) = splitMod cif4 (i, j) - (n / 2 - 2) := by
        dsimp only [sifs4]; split_ifs <;> omega
      have hv := splitMod_prop cif4 i j
      obtain ⟨hj5a, hj5b⟩ := hj5
      refine ⟨by omega, Or.inl ⟨hj5a, hj5b, by omega⟩⟩
    · have hs : sifs4 (i, j) = splitMod cif4 (i, j) := by
        dsimp only [sifs4]; split_ifs <;> omega
      have hv := splitMod_prop cif4 i j
      refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩

private lemma sifd4_0_prop (i j : Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj : j.val < n / 2 - 1) :
    sifd4 (i, j) < n ∧
    ((j.val = 0 ∧ (sifd4 (i, j) = i.val + n - 2 ∨ sifd4 (i, j) + 2 = i.val)) ∨
     (j.val = n / 2 - 2 ∧ sifd4 (i, j) = i.val) ∨
     (1 + n / 3 ≤ j.val ∧ j.val ≤ n / 2 - 3 ∧ i.val ≥ n / 3 ∧
      sifd4 (i, j) + n = i.val + 2 * j.val + 1) ∨
     (1 ≤ j.val ∧ j.val ≤ n / 2 - 3 ∧ (j.val < 1 + n / 3 ∨ i.val < n / 3) ∧
      (sifd4 (i, j) = i.val + 2 * j.val + 2 ∨
       sifd4 (i, j) + n = i.val + 2 * j.val + 2))) := by
  have hc := cif4_lt j hj
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have hd : sifd4 (i, j) = splitMod cif4 (i, j) := by
      dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega
    have hv := splitMod_prop cif4 i j
    refine ⟨by omega, Or.inl ⟨h1, by omega⟩⟩
  · by_cases hw : 1 + n / 3 ≤ j.val ∧ i.val ≥ n / 3
    · have hd : sifd4 (i, j) = splitMod cif4 (i, j) - 1 := by
        dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega
      have hv := splitMod_prop cif4 i j
      obtain ⟨hwa, hwb⟩ := hw
      refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hwa, by omega, hwb, by omega⟩))⟩
    · have hd : sifd4 (i, j) = splitMod cif4 (i, j) := by
        dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega
      have hv := splitMod_prop cif4 i j
      refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨h1, by omega, by omega, by omega⟩))⟩
  · have hd : sifd4 (i, j) = splitMod cif4 (i, j) := by
      dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega
    have hv := splitMod_prop cif4 i j
    refine ⟨by omega, Or.inr (Or.inl ⟨h1, by omega⟩)⟩

private lemma sifd4_1_prop (i j : Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj1 : ¬ j.val < n / 2 - 1) (hj2 : j.val < n / 2 - 1 + n / 3) :
    sifd4 (i, j) < n ∧
    (sifd4 (i, j) + n = i.val + 2 * j.val + 3 ∨
     sifd4 (i, j) + 2 * n = i.val + 2 * j.val + 3) := by
  have hd : sifd4 (i, j) = splitMod cif4 (i, j) := by
    dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega
  have hc := cif4_ge j hge hj1
  have hv := splitMod_prop cif4 i j
  rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

private lemma sifd4_2_prop (i j : Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj2 : ¬ j.val < n / 2 - 1 + n / 3) :
    sifd4 (i, j) < n ∧
    ((j.val = n / 2 - 1 + n / 3 ∧ n / 3 ≤ i.val ∧ i.val < 2 * (n / 3) ∧
      sifd4 (i, j) + n / 3 = i.val) ∨
     (j.val = n / 2 - 1 + n / 3 ∧ i.val ≥ 2 * (n / 3) ∧ n = 12 ∧
      sifd4 (i, j) + 7 = i.val) ∨
     (j.val = n / 2 - 1 + n / 3 ∧ i.val ≥ 2 * (n / 3) ∧ n ≥ 18 ∧
      sifd4 (i, j) + n / 3 + 4 = i.val) ∨
     (n / 2 + n / 3 ≤ j.val ∧ j.val ≤ n - 2 ∧ i.val ≥ n / 3 ∧
      sifd4 (i, j) + 2 * n = i.val + 2 * j.val + 1) ∨
     (j.val ≤ n - 2 ∧ i.val < n / 3 ∧
      (sifd4 (i, j) + n = i.val + 2 * j.val + 3 ∨
       sifd4 (i, j) + 2 * n = i.val + 2 * j.val + 3)) ∨
     (j.val = n - 1 ∧ (sifd4 (i, j) = i.val + 2 ∨ sifd4 (i, j) + n = i.val + 2))) := by
  have hc := cif4_ge j hge (by omega)
  by_cases hjn1 : j.val = n - 1
  · have hcval : cif4 j = 2 := by
      rcases hc with ⟨_, _, _⟩ | ⟨_, h⟩ <;> omega
    clear hc
    have hd : sifd4 (i, j) = splitMod cif4 (i, j) := by
      dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega
    have hv := splitMod_prop cif4 i j
    refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hjn1, by omega⟩))))⟩
  · have hcval : cif4 j = 2 * (j.val - (n / 2 - 1)) + 1 := by
      rcases hc with ⟨_, _, h⟩ | ⟨_, _⟩ <;> omega
    clear hc
    by_cases hik : i.val < n / 3
    · have hd : sifd4 (i, j) = splitMod cif4 (i, j) := by
        dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega
      have hv := splitMod_prop cif4 i j
      refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hik, by omega⟩))))⟩
    · by_cases hjm : j.val = n / 2 - 1 + n / 3
      · by_cases hi2k : i.val < 2 * (n / 3)
        · have hd : sifd4 (i, j) = splitMod cif4 (i, j) - 1 := by
            dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega
          have hv := splitMod_prop cif4 i j
          refine ⟨by omega, Or.inl ⟨hjm, by omega, hi2k, by omega⟩⟩
        · by_cases hn12 : n = 12
          · have hd : sifd4 (i, j) = splitMod cif4 (i, j) - 4 := by
              dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega
            have hv := splitMod_prop cif4 i j
            refine ⟨by omega, Or.inr (Or.inl ⟨hjm, by omega, hn12, by omega⟩)⟩
          · have hd : sifd4 (i, j) = splitMod cif4 (i, j) - 5 := by
              dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega
            have hv := splitMod_prop cif4 i j
            refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hjm, by omega, by omega, by omega⟩))⟩
      · have hd : sifd4 (i, j) = splitMod cif4 (i, j) - 2 := by
          dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega
        have hv := splitMod_prop cif4 i j
        refine ⟨by omega,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))⟩

private lemma cif4_lt_n (hmod : n % 6 = 0) (hge : n ≥ 12) (j : Fin n) : cif4 j < n := by
  by_cases h1 : j.val < n / 2 - 1
  · have := cif4_lt j h1; omega
  · have := cif4_ge j hge h1; omega

private lemma cif4_inj (hmod : n % 6 = 0) (hge : n ≥ 12)
    (j₁ j₂ : Fin n) (heq : cif4 j₁ = cif4 j₂) : j₁ = j₂ := by
  apply Fin.ext
  by_cases h1 : j₁.val < n / 2 - 1 <;> by_cases h2 : j₂.val < n / 2 - 1
  · have := cif4_lt j₁ h1; have := cif4_lt j₂ h2; omega
  · have := cif4_lt j₁ h1; have := cif4_ge j₂ hge h2; omega
  · have := cif4_ge j₁ hge h1; have := cif4_lt j₂ h2; omega
  · have := cif4_ge j₁ hge h1; have := cif4_ge j₂ hge h2; omega

private lemma sifs4_sum_inj (hmod : n % 6 = 0) (hge : n ≥ 12) :
    ∀ ij₁ ij₂ : Fin n × Fin n,
      sumOf ij₁ = sumOf ij₂ → sifs4 ij₁ = sifs4 ij₂ → ij₁ = ij₂ := by
  intro (i₁, j₁) (i₂, j₂) hs hfeq
  apply cell_ext_of_sum hs; simp only [sumOf_mk] at hs
  by_cases h1a : j₁.val < n / 2 - 1 <;> by_cases h2a : j₂.val < n / 2 - 1
  · have := sifs4_0_prop i₁ j₁ hmod hge h1a
    have := sifs4_0_prop i₂ j₂ hmod hge h2a; omega
  · by_cases h2b : j₂.val < n - 5
    · have := sifs4_0_prop i₁ j₁ hmod hge h1a
      have := sifs4_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := sifs4_0_prop i₁ j₁ hmod hge h1a
      have := sifs4_2_prop i₂ j₂ hmod hge h2b; omega
  · by_cases h1b : j₁.val < n - 5
    · have := sifs4_1_prop i₁ j₁ hmod hge h1a h1b
      have := sifs4_0_prop i₂ j₂ hmod hge h2a; omega
    · have := sifs4_2_prop i₁ j₁ hmod hge h1b
      have := sifs4_0_prop i₂ j₂ hmod hge h2a; omega
  · by_cases h1b : j₁.val < n - 5 <;> by_cases h2b : j₂.val < n - 5
    · have := sifs4_1_prop i₁ j₁ hmod hge h1a h1b
      have := sifs4_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := sifs4_1_prop i₁ j₁ hmod hge h1a h1b
      have := sifs4_2_prop i₂ j₂ hmod hge h2b; omega
    · have := sifs4_2_prop i₁ j₁ hmod hge h1b
      have := sifs4_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := sifs4_2_prop i₁ j₁ hmod hge h1b
      have := sifs4_2_prop i₂ j₂ hmod hge h2b; omega

private lemma sifd4_diff_inj (hmod : n % 6 = 0) (hge : n ≥ 12) :
    ∀ ij₁ ij₂ : Fin n × Fin n,
      diffOf ij₁ = diffOf ij₂ → sifd4 ij₁ = sifd4 ij₂ → ij₁ = ij₂ := by
  intro (i₁, j₁) (i₂, j₂) hd hfeq
  apply cell_ext_of_diff hd; simp only [diffOf_mk] at hd
  by_cases h1a : j₁.val < n / 2 - 1 <;> by_cases h2a : j₂.val < n / 2 - 1
  · have := sifd4_0_prop i₁ j₁ hmod hge h1a
    have := sifd4_0_prop i₂ j₂ hmod hge h2a; omega
  · by_cases h2b : j₂.val < n / 2 - 1 + n / 3
    · have := sifd4_0_prop i₁ j₁ hmod hge h1a
      have := sifd4_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := sifd4_0_prop i₁ j₁ hmod hge h1a
      have := sifd4_2_prop i₂ j₂ hmod hge h2b; omega
  · by_cases h1b : j₁.val < n / 2 - 1 + n / 3
    · have := sifd4_1_prop i₁ j₁ hmod hge h1a h1b
      have := sifd4_0_prop i₂ j₂ hmod hge h2a; omega
    · have := sifd4_2_prop i₁ j₁ hmod hge h1b
      have := sifd4_0_prop i₂ j₂ hmod hge h2a; omega
  · by_cases h1b : j₁.val < n / 2 - 1 + n / 3 <;> by_cases h2b : j₂.val < n / 2 - 1 + n / 3
    · have := sifd4_1_prop i₁ j₁ hmod hge h1a h1b
      have := sifd4_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := sifd4_1_prop i₁ j₁ hmod hge h1a h1b
      have := sifd4_2_prop i₂ j₂ hmod hge h2b; omega
    · have := sifd4_2_prop i₁ j₁ hmod hge h1b
      have := sifd4_1_prop i₂ j₂ hmod hge h2a h2b; omega
    · have := sifd4_2_prop i₁ j₁ hmod hge h1b
      have := sifd4_2_prop i₂ j₂ hmod hge h2b; omega

/-- **Family $F_4$:** Existence of an incremental cyclic `LatinSquare (Fin n)` whenever
`n % 6 = 0` and `n ≥ 12`. -/
theorem case_fam4 (hmod : n % 6 = 0) (hge : n ≥ 12) :
    ∃ σ : Equiv.Perm (Fin n),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) :=
  exists_cyclic_incremental_of_majorants cif4 sifs4 sifd4
    (cif4_lt_n hmod hge)
    (cif4_inj hmod hge)
    (fun i j => by dsimp only [sifs4]; split_ifs <;> omega)
    (fun i j => by dsimp only [sifd4]; generalize splitMod cif4 (i, j) = l; split_ifs <;> omega)
    (sifs4_sum_inj hmod hge)
    (sifd4_diff_inj hmod hge)

end

end Papers.incremental_nc_coins
