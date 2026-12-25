module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two Ladder Families of Facets of the Holographic Entropy Cone",
Hexagon 2612.05294v1 (2026), https://hexagonmath.org/2612.05294v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/hec-ladder-facets/tree/f0c88645a68632d08205919476f2792d7a343a85
-/

public import Papers.hec_ladder_facets.Family2Ladder3

/-!
# Family2Ladder4

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-! ## 5. All-`k` `|M| = 2p ≥ 6` Even-Parity Vanishing via Monotonicity + `allPow2` Zero-Sep + Flower7 -/

/-- Every term `X` in `termsL2 k ++ termsR2 k` is monotone non-decreasing on `A`-ladder
    and monotone non-increasing on `B`-ladder! -/
theorem family2_term_ladder_monotone (k : Nat) (e : Nat × (Fin (6 + k + 1) → Bool))
    (he : e ∈ termsL2 k ++ termsR2 k) :
    (∀ p q : Fin (6 + k + 1), partyRole2 k p = ⟨6, by decide⟩ → partyRole2 k q = ⟨6, by decide⟩ →
      p.val < q.val → e.2 p = true → e.2 q = true) ∧
    (∀ p q : Fin (6 + k + 1), partyRole2 k p = ⟨7, by decide⟩ → partyRole2 k q = ⟨7, by decide⟩ →
      p.val < q.val → e.2 q = true → e.2 p = true) := by
  have hRoleA : ∀ p : Fin (6 + k + 1), partyRole2 k p = ⟨6, by decide⟩ →
      6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 0 := by
    intro p hp; unfold partyRole2 at hp
    by_cases h6 : p.val < 6
    · simp [h6] at hp; have := congrArg Fin.val hp; dsimp at this; omega
    · by_cases hlt : p.val < 6 + k
      · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte] at hp
        by_cases hev : (p.val - 6) % 2 = 0
        · exact ⟨by omega, hlt, hev⟩
        · simp [beq_false_of_ne hev] at hp
      · simp [h6, hlt] at hp
  have hRoleB : ∀ p : Fin (6 + k + 1), partyRole2 k p = ⟨7, by decide⟩ →
      6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 := by
    intro p hp; unfold partyRole2 at hp
    by_cases h6 : p.val < 6
    · simp [h6] at hp; have := congrArg Fin.val hp; dsimp at this; omega
    · by_cases hlt : p.val < 6 + k
      · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte] at hp
        by_cases hev : (p.val - 6) % 2 = 0
        · simp [beq_iff_eq.mpr hev] at hp
        · exact ⟨by omega, hlt, by omega⟩
      · simp [h6, hlt] at hp
  have hA_mono_isZ : ∀ t p q, 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 0 →
      6 ≤ q.val ∧ q.val < 6 + k ∧ (q.val - 6) % 2 = 0 → p.val < q.val →
      isZRem2 k t p = true → isZRem2 k t q = true := by
    intro t p q hp hq hlt h; unfold isZRem2 isALadGe2 at *; simp_all; omega
  have hB_mono_isBp : ∀ t p q, 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 →
      6 ≤ q.val ∧ q.val < 6 + k ∧ (q.val - 6) % 2 = 1 → p.val < q.val →
      isBPre2 k t q = true → isBPre2 k t p = true := by
    intro t p q hp hq hlt h; unfold isBPre2 isBLadLt2 at *; simp_all; omega
  unfold termsL2 termsR2 at he
  simp only [List.mem_append, mem_listOfFin_iff] at he
  constructor
  · intro p q hp hq hlt hpe
    have hpc := hRoleA p hp; have hqc := hRoleA q hq
    rcases he with ((⟨i, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ((⟨j, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · dsimp only at *; rw [sub2BaseL_eq_baseRole2L, hp, hq] at *; exact hpe
    · dsimp only at *; unfold sub2StepAL at *
      have hBp : isBPre2 k t.val p = false := by unfold isBPre2 isBLadLt2; simp; omega
      have hp23 : (p.val == 2) = false ∧ (p.val == 3) = false := by constructor <;> (apply beq_false_of_ne; omega)
      simp [hBp, hp23.1, hp23.2] at hpe
      have := hA_mono_isZ (t.val + 1) p q hpc hqc hlt hpe; simp [this]
    · dsimp only at *; unfold sub2StepBL at *
      have hBp : isBPre2 k (t.val + 1) p = false := by unfold isBPre2 isBLadLt2; simp; omega
      simp [hBp] at hpe
      have := hA_mono_isZ (t.val + 1) p q hpc hqc hlt hpe; simp [this]
    · dsimp only at *; rw [sub2BaseR_eq_baseRole2R, hp, hq] at *; exact hpe
    · dsimp only at *; unfold sub2StepAR at *
      have hBp : isBPre2 k t.val p = false := by unfold isBPre2 isBLadLt2; simp; omega
      have hp23 : (p.val == 2) = false ∧ (p.val == 3) = false := by constructor <;> (apply beq_false_of_ne; omega)
      simp [hBp, hp23.1, hp23.2] at hpe
      have := hA_mono_isZ t.val p q hpc hqc hlt hpe; simp [this]
    · dsimp only at *; unfold sub2StepBR at *
      have hBp : isBPre2 k t.val p = false := by unfold isBPre2 isBLadLt2; simp; omega
      simp [hBp] at hpe
      have := hA_mono_isZ (t.val + 1) p q hpc hqc hlt hpe; simp [this]
  · intro p q hp hq hlt hqe
    have hpc := hRoleB p hp; have hqc := hRoleB q hq
    rcases he with ((⟨i, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ((⟨j, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · dsimp only at *; rw [sub2BaseL_eq_baseRole2L, hp, hq] at *; exact hqe
    · dsimp only at *; unfold sub2StepAL at *
      have hZq : isZRem2 k (t.val + 1) q = false := by unfold isZRem2 isALadGe2; simp; omega
      have hq23 : (q.val == 2) = false ∧ (q.val == 3) = false := by constructor <;> (apply beq_false_of_ne; omega)
      simp [hZq, hq23.1, hq23.2] at hqe
      have := hB_mono_isBp t.val p q hpc hqc hlt hqe; simp [this]
    · dsimp only at *; unfold sub2StepBL at *
      have hZq : isZRem2 k (t.val + 1) q = false := by unfold isZRem2 isALadGe2; simp; omega
      simp [hZq] at hqe
      have := hB_mono_isBp (t.val + 1) p q hpc hqc hlt hqe; simp [this]
    · dsimp only at *; rw [sub2BaseR_eq_baseRole2R, hp, hq] at *; exact hqe
    · dsimp only at *; unfold sub2StepAR at *
      have hZq : isZRem2 k t.val q = false := by unfold isZRem2 isALadGe2; simp; omega
      have hq23 : (q.val == 2) = false ∧ (q.val == 3) = false := by constructor <;> (apply beq_false_of_ne; omega)
      simp [hZq, hq23.1, hq23.2] at hqe
      have := hB_mono_isBp t.val p q hpc hqc hlt hqe; simp [this]
    · dsimp only at *; unfold sub2StepBR at *
      have hZq : isZRem2 k (t.val + 1) q = false := by unfold isZRem2 isALadGe2; simp; omega
      simp [hZq] at hqe
      have := hB_mono_isBp t.val p q hpc hqc hlt hqe; simp [this]

/-- Exact `pickHeavy2` choice for `|M| = 6` (`nA ≤ 2`, `nB ≤ 2`):
    returns `0..5` (slot index in `sortedTupleOfPred M`) or `6` (use 7-arm flower with base party `4`). -/
def pickHeavy2Card6 (bmask : Nat) (lbits : Nat) : Nat :=
  match bmask, lbits with

  | 3, 3 => 1
  | 3, 5 => 0
  | 3, 6 => 0
  | 3, 9 => 0
  | 3, 10 => 0
  | 3, 12 => 0
  | 5, 3 => 2
  | 5, 5 => 0
  | 5, 6 => 0
  | 5, 9 => 0
  | 5, 10 => 0
  | 5, 12 => 0
  | 6, 3 => 0
  | 6, 5 => 0
  | 6, 6 => 0
  | 6, 9 => 0
  | 6, 10 => 0
  | 6, 12 => 2
  | 7, 1 => 1
  | 7, 2 => 0
  | 7, 3 => 1
  | 7, 4 => 0
  | 7, 5 => 0
  | 7, 6 => 0
  | 9, 3 => 2
  | 9, 5 => 0
  | 9, 6 => 0
  | 9, 9 => 0
  | 9, 10 => 0
  | 9, 12 => 0
  | 10, 3 => 0
  | 10, 5 => 0
  | 10, 6 => 0
  | 10, 9 => 0
  | 10, 10 => 0
  | 10, 12 => 2
  | 11, 1 => 1
  | 11, 2 => 0
  | 11, 3 => 1
  | 11, 4 => 0
  | 11, 5 => 0
  | 11, 6 => 0
  | 12, 3 => 2
  | 12, 5 => 2
  | 12, 6 => 3
  | 12, 9 => 3
  | 12, 10 => 2
  | 12, 12 => 2
  | 13, 1 => 4
  | 13, 2 => 0
  | 13, 3 => 3
  | 13, 4 => 0
  | 13, 5 => 0
  | 13, 6 => 0
  | 14, 1 => 0
  | 14, 2 => 0
  | 14, 3 => 0
  | 14, 4 => 3
  | 14, 5 => 0
  | 14, 6 => 4
  | 15, 0 => 4
  | 15, 1 => 1
  | 15, 2 => 0
  | 15, 3 => 4
  | 17, 3 => 2
  | 17, 5 => 0
  | 17, 6 => 0
  | 17, 9 => 0
  | 17, 10 => 0
  | 17, 12 => 0
  | 18, 3 => 0
  | 18, 5 => 0
  | 18, 6 => 0
  | 18, 9 => 0
  | 18, 10 => 0
  | 18, 12 => 0
  | 19, 1 => 1
  | 19, 2 => 0
  | 19, 3 => 1
  | 19, 4 => 0
  | 19, 5 => 0
  | 19, 6 => 0
  | 20, 3 => 2
  | 20, 5 => 2
  | 20, 6 => 3
  | 20, 9 => 2
  | 20, 10 => 2
  | 20, 12 => 2
  | 21, 1 => 4
  | 21, 2 => 0
  | 21, 3 => 3
  | 21, 4 => 0
  | 21, 5 => 0
  | 21, 6 => 0
  | 22, 1 => 0
  | 22, 2 => 0
  | 22, 3 => 0
  | 22, 4 => 0
  | 22, 5 => 0
  | 22, 6 => 0
  | 23, 0 => 4
  | 23, 1 => 1
  | 23, 2 => 0
  | 23, 3 => 1
  | 24, 3 => 2
  | 24, 5 => 2
  | 24, 6 => 3
  | 24, 9 => 2
  | 24, 10 => 2
  | 24, 12 => 2
  | 25, 1 => 4
  | 25, 2 => 0
  | 25, 3 => 3
  | 25, 4 => 0
  | 25, 5 => 0
  | 25, 6 => 0
  | 26, 1 => 0
  | 26, 2 => 0
  | 26, 3 => 0
  | 26, 4 => 0
  | 26, 5 => 0
  | 26, 6 => 0
  | 27, 0 => 4
  | 27, 1 => 1
  | 27, 2 => 0
  | 27, 3 => 1
  | 28, 1 => 5
  | 28, 2 => 5
  | 28, 3 => 3
  | 28, 4 => 3
  | 28, 5 => 3
  | 28, 6 => 4
  | 29, 0 => 4
  | 29, 1 => 5
  | 29, 2 => 0
  | 29, 3 => 4
  | 30, 0 => 5
  | 30, 1 => 0
  | 30, 2 => 0
  | 30, 3 => 0
  | 31, 0 => 5
  | 31, 1 => 1
  | 33, 3 => 2
  | 33, 5 => 0
  | 33, 6 => 0
  | 33, 9 => 0
  | 33, 10 => 0
  | 33, 12 => 0
  | 34, 3 => 0
  | 34, 5 => 0
  | 34, 6 => 0
  | 34, 9 => 0
  | 34, 10 => 0
  | 34, 12 => 0
  | 35, 1 => 1
  | 35, 2 => 0
  | 35, 3 => 1
  | 35, 4 => 0
  | 35, 5 => 0
  | 35, 6 => 0
  | 36, 3 => 1
  | 36, 5 => 1
  | 36, 6 => 1
  | 36, 9 => 1
  | 36, 10 => 1
  | 36, 12 => 2
  | 37, 1 => 2
  | 37, 2 => 0
  | 37, 3 => 2
  | 37, 4 => 0
  | 37, 5 => 0
  | 37, 6 => 0
  | 38, 1 => 0
  | 38, 2 => 0
  | 38, 3 => 0
  | 38, 4 => 0
  | 38, 5 => 0
  | 38, 6 => 0
  | 39, 0 => 3
  | 39, 1 => 1
  | 39, 2 => 0
  | 39, 3 => 1
  | 40, 3 => 1
  | 40, 5 => 1
  | 40, 6 => 1
  | 40, 9 => 1
  | 40, 10 => 1
  | 40, 12 => 2
  | 41, 1 => 2
  | 41, 2 => 0
  | 41, 3 => 2
  | 41, 4 => 0
  | 41, 5 => 0
  | 41, 6 => 0
  | 42, 1 => 0
  | 42, 2 => 0
  | 42, 3 => 0
  | 42, 4 => 0
  | 42, 5 => 0
  | 42, 6 => 0
  | 43, 0 => 3
  | 43, 1 => 1
  | 43, 2 => 0
  | 43, 3 => 1
  | 44, 1 => 2
  | 44, 2 => 2
  | 44, 3 => 2
  | 44, 4 => 3
  | 44, 5 => 2
  | 44, 6 => 4
  | 45, 0 => 4
  | 45, 1 => 3
  | 45, 2 => 0
  | 45, 3 => 4
  | 46, 0 => 3
  | 46, 1 => 0
  | 46, 2 => 0
  | 46, 3 => 0
  | 47, 0 => 4
  | 47, 1 => 1
  | 48, 3 => 2
  | 48, 5 => 2
  | 48, 6 => 3
  | 48, 9 => 2
  | 48, 10 => 2
  | 48, 12 => 2
  | 49, 1 => 4
  | 49, 2 => 0
  | 49, 3 => 3
  | 49, 4 => 0
  | 49, 5 => 0
  | 49, 6 => 0
  | 50, 1 => 0
  | 50, 2 => 0
  | 50, 3 => 0
  | 50, 4 => 0
  | 50, 5 => 0
  | 50, 6 => 0
  | 51, 0 => 4
  | 51, 1 => 1
  | 51, 2 => 0
  | 51, 3 => 1
  | 52, 1 => 2
  | 52, 2 => 2
  | 52, 3 => 2
  | 52, 4 => 2
  | 52, 5 => 2
  | 52, 6 => 2
  | 53, 0 => 3
  | 53, 1 => 3
  | 53, 2 => 0
  | 53, 3 => 3
  | 54, 0 => 3
  | 54, 1 => 0
  | 54, 2 => 0
  | 54, 3 => 0
  | 55, 0 => 4
  | 55, 1 => 1
  | 56, 1 => 2
  | 56, 2 => 2
  | 56, 3 => 2
  | 56, 4 => 2
  | 56, 5 => 2
  | 56, 6 => 2
  | 57, 0 => 3
  | 57, 1 => 3
  | 57, 2 => 0
  | 57, 3 => 3
  | 58, 0 => 3
  | 58, 1 => 0
  | 58, 2 => 0
  | 58, 3 => 0
  | 59, 0 => 4
  | 59, 1 => 1
  | 60, 0 => 3
  | 60, 1 => 3
  | 60, 2 => 3
  | 60, 3 => 3
  | 61, 0 => 4
  | 61, 1 => 4
  | 62, 0 => 4
  | 62, 1 => 0
  | 63, 0 => 5
  | 65, 3 => 0
  | 65, 5 => 0
  | 65, 6 => 0
  | 65, 9 => 0
  | 65, 10 => 0
  | 65, 12 => 0
  | 66, 3 => 0
  | 66, 5 => 0
  | 66, 6 => 0
  | 66, 9 => 0
  | 66, 10 => 0
  | 66, 12 => 1
  | 67, 1 => 0
  | 67, 2 => 0
  | 67, 3 => 0
  | 67, 4 => 0
  | 67, 5 => 0
  | 67, 6 => 0
  | 68, 3 => 1
  | 68, 5 => 1
  | 68, 6 => 1
  | 68, 9 => 2
  | 68, 10 => 1
  | 68, 12 => 1
  | 69, 1 => 0
  | 69, 2 => 0
  | 69, 3 => 0
  | 69, 4 => 0
  | 69, 5 => 0
  | 69, 6 => 0
  | 70, 1 => 0
  | 70, 2 => 0
  | 70, 3 => 0
  | 70, 4 => 2
  | 70, 5 => 0
  | 70, 6 => 3
  | 71, 0 => 0
  | 71, 1 => 0
  | 71, 2 => 0
  | 71, 3 => 3
  | 72, 3 => 1
  | 72, 5 => 1
  | 72, 6 => 1
  | 72, 9 => 2
  | 72, 10 => 1
  | 72, 12 => 1
  | 73, 1 => 0
  | 73, 2 => 0
  | 73, 3 => 0
  | 73, 4 => 0
  | 73, 5 => 0
  | 73, 6 => 0
  | 74, 1 => 0
  | 74, 2 => 0
  | 74, 3 => 0
  | 74, 4 => 2
  | 74, 5 => 0
  | 74, 6 => 3
  | 75, 0 => 0
  | 75, 1 => 0
  | 75, 2 => 0
  | 75, 3 => 3
  | 76, 1 => 3
  | 76, 2 => 2
  | 76, 3 => 2
  | 76, 4 => 2
  | 76, 5 => 4
  | 76, 6 => 4
  | 77, 0 => 0
  | 77, 1 => 0
  | 77, 2 => 0
  | 77, 3 => 4
  | 78, 0 => 3
  | 78, 1 => 0
  | 78, 2 => 4
  | 78, 3 => 3
  | 79, 0 => 0
  | 79, 1 => 4
  | 80, 3 => 0
  | 80, 5 => 0
  | 80, 6 => 0
  | 80, 9 => 0
  | 80, 10 => 0
  | 80, 12 => 1
  | 81, 1 => 0
  | 81, 2 => 0
  | 81, 3 => 0
  | 81, 4 => 0
  | 81, 5 => 0
  | 81, 6 => 0
  | 82, 1 => 0
  | 82, 2 => 0
  | 82, 3 => 0
  | 82, 4 => 0
  | 82, 5 => 0
  | 82, 6 => 0
  | 83, 0 => 0
  | 83, 1 => 0
  | 83, 2 => 0
  | 83, 3 => 1
  | 84, 1 => 1
  | 84, 2 => 1
  | 84, 3 => 1
  | 84, 4 => 2
  | 84, 5 => 1
  | 84, 6 => 3
  | 85, 0 => 0
  | 85, 1 => 0
  | 85, 2 => 0
  | 85, 3 => 3
  | 86, 0 => 2
  | 86, 1 => 0
  | 86, 2 => 0
  | 86, 3 => 0
  | 87, 0 => 0
  | 87, 1 => 1
  | 88, 1 => 1
  | 88, 2 => 1
  | 88, 3 => 1
  | 88, 4 => 2
  | 88, 5 => 1
  | 88, 6 => 3
  | 89, 0 => 0
  | 89, 1 => 0
  | 89, 2 => 0
  | 89, 3 => 3
  | 90, 0 => 2
  | 90, 1 => 0
  | 90, 2 => 0
  | 90, 3 => 0
  | 91, 0 => 0
  | 91, 1 => 1
  | 92, 0 => 3
  | 92, 1 => 2
  | 92, 2 => 5
  | 92, 3 => 3
  | 93, 0 => 0
  | 93, 1 => 5
  | 94, 0 => 3
  | 94, 1 => 0
  | 95, 0 => 5
  | 96, 3 => 1
  | 96, 5 => 1
  | 96, 6 => 1
  | 96, 9 => 1
  | 96, 10 => 1
  | 96, 12 => 1
  | 97, 1 => 0
  | 97, 2 => 0
  | 97, 3 => 0
  | 97, 4 => 0
  | 97, 5 => 0
  | 97, 6 => 0
  | 98, 1 => 0
  | 98, 2 => 0
  | 98, 3 => 0
  | 98, 4 => 0
  | 98, 5 => 0
  | 98, 6 => 0
  | 99, 0 => 0
  | 99, 1 => 0
  | 99, 2 => 0
  | 99, 3 => 1
  | 100, 1 => 1
  | 100, 2 => 1
  | 100, 3 => 1
  | 100, 4 => 2
  | 100, 5 => 1
  | 100, 6 => 3
  | 101, 0 => 0
  | 101, 1 => 0
  | 101, 2 => 0
  | 101, 3 => 3
  | 102, 0 => 2
  | 102, 1 => 0
  | 102, 2 => 0
  | 102, 3 => 0
  | 103, 0 => 0
  | 103, 1 => 1
  | 104, 1 => 1
  | 104, 2 => 1
  | 104, 3 => 1
  | 104, 4 => 2
  | 104, 5 => 1
  | 104, 6 => 3
  | 105, 0 => 0
  | 105, 1 => 0
  | 105, 2 => 0
  | 105, 3 => 3
  | 106, 0 => 2
  | 106, 1 => 0
  | 106, 2 => 0
  | 106, 3 => 0
  | 107, 0 => 0
  | 107, 1 => 1
  | 108, 0 => 3
  | 108, 1 => 2
  | 108, 2 => 6
  | 108, 3 => 3
  | 109, 0 => 0
  | 109, 1 => 6
  | 110, 0 => 3
  | 110, 1 => 0
  | 111, 0 => 6
  | 112, 1 => 0
  | 112, 2 => 0
  | 112, 3 => 0
  | 112, 4 => 0
  | 112, 5 => 0
  | 112, 6 => 0
  | 113, 0 => 0
  | 113, 1 => 0
  | 113, 2 => 0
  | 113, 3 => 1
  | 114, 0 => 1
  | 114, 1 => 0
  | 114, 2 => 0
  | 114, 3 => 0
  | 115, 0 => 0
  | 115, 1 => 1
  | 116, 0 => 2
  | 116, 1 => 1
  | 116, 2 => 1
  | 116, 3 => 2
  | 117, 0 => 0
  | 117, 1 => 2
  | 118, 0 => 2
  | 118, 1 => 0
  | 119, 0 => 3
  | 120, 0 => 2
  | 120, 1 => 1
  | 120, 2 => 1
  | 120, 3 => 2
  | 121, 0 => 0
  | 121, 1 => 2
  | 122, 0 => 2
  | 122, 1 => 0
  | 123, 0 => 3
  | 124, 0 => 3
  | 124, 1 => 3
  | 125, 0 => 4
  | 126, 0 => 4
  | _, _ => 0

/-- Exact `pickHeavy2` choice for `|M| ≥ 8` (`nA ≤ 2`, `nB ≤ 2`):
    returns slot ID in `0..10` (`0..6` = base `0..5, O`; `7,8` = `A_lad[0,1]`; `9,10` = `B_lad[0,1]`). -/
def pickHeavy2Ge8 (bmask nA nB : Nat) : Nat :=
  match bmask, nA, nB with

  | 15, 2, 2 => 7
  | 23, 2, 2 => 1
  | 27, 2, 2 => 1
  | 29, 2, 2 => 7
  | 30, 2, 2 => 1
  | 31, 1, 2 => 1
  | 31, 2, 1 => 1
  | 39, 2, 2 => 1
  | 43, 2, 2 => 1
  | 45, 2, 2 => 7
  | 46, 2, 2 => 1
  | 47, 1, 2 => 1
  | 47, 2, 1 => 1
  | 51, 2, 2 => 1
  | 53, 2, 2 => 5
  | 54, 2, 2 => 1
  | 55, 1, 2 => 1
  | 55, 2, 1 => 1
  | 57, 2, 2 => 5
  | 58, 2, 2 => 1
  | 59, 1, 2 => 1
  | 59, 2, 1 => 1
  | 60, 2, 2 => 5
  | 61, 1, 2 => 5
  | 61, 2, 1 => 5
  | 62, 1, 2 => 1
  | 62, 2, 1 => 1
  | 63, 0, 2 => 1
  | 63, 1, 1 => 1
  | 63, 2, 0 => 5
  | 63, 2, 2 => 1
  | 71, 2, 2 => 0
  | 75, 2, 2 => 0
  | 77, 2, 2 => 0
  | 78, 2, 2 => 7
  | 79, 1, 2 => 0
  | 79, 2, 1 => 0
  | 83, 2, 2 => 0
  | 85, 2, 2 => 0
  | 86, 2, 2 => 1
  | 87, 1, 2 => 0
  | 87, 2, 1 => 0
  | 89, 2, 2 => 0
  | 90, 2, 2 => 1
  | 91, 1, 2 => 0
  | 91, 2, 1 => 0
  | 92, 2, 2 => 7
  | 93, 1, 2 => 0
  | 93, 2, 1 => 0
  | 94, 1, 2 => 1
  | 94, 2, 1 => 1
  | 95, 0, 2 => 1
  | 95, 1, 1 => 0
  | 95, 2, 0 => 0
  | 95, 2, 2 => 0
  | 99, 2, 2 => 0
  | 101, 2, 2 => 0
  | 102, 2, 2 => 1
  | 103, 1, 2 => 0
  | 103, 2, 1 => 0
  | 105, 2, 2 => 0
  | 106, 2, 2 => 1
  | 107, 1, 2 => 0
  | 107, 2, 1 => 0
  | 108, 2, 2 => 7
  | 109, 1, 2 => 0
  | 109, 2, 1 => 0
  | 110, 1, 2 => 1
  | 110, 2, 1 => 1
  | 111, 0, 2 => 1
  | 111, 1, 1 => 0
  | 111, 2, 0 => 0
  | 111, 2, 2 => 0
  | 113, 2, 2 => 0
  | 114, 2, 2 => 1
  | 115, 1, 2 => 0
  | 115, 2, 1 => 0
  | 116, 2, 2 => 4
  | 117, 1, 2 => 0
  | 117, 2, 1 => 0
  | 118, 1, 2 => 1
  | 118, 2, 1 => 1
  | 119, 0, 2 => 1
  | 119, 1, 1 => 0
  | 119, 2, 0 => 0
  | 119, 2, 2 => 0
  | 120, 2, 2 => 4
  | 121, 1, 2 => 0
  | 121, 2, 1 => 0
  | 122, 1, 2 => 1
  | 122, 2, 1 => 1
  | 123, 0, 2 => 1
  | 123, 1, 1 => 0
  | 123, 2, 0 => 0
  | 123, 2, 2 => 0
  | 124, 1, 2 => 4
  | 124, 2, 1 => 4
  | 125, 0, 2 => 4
  | 125, 1, 1 => 0
  | 125, 2, 0 => 0
  | 125, 2, 2 => 0
  | 126, 0, 2 => 1
  | 126, 1, 1 => 1
  | 126, 2, 0 => 4
  | 126, 2, 2 => 1
  | 127, 0, 1 => 1
  | 127, 1, 0 => 0
  | 127, 1, 2 => 0
  | 127, 2, 1 => 0
  | _, _, _ => 0

/-! ### Pure-Kernel `allPow2` Verification of Both Zero-Separating Tables (`|M| = 6` and `|M| ≥ 8`) -/

/-- Auxiliary definition `popMask7` in `Family2Ladder4`. -/
def popMask7 (bmask : Nat) : Nat :=
  sumFin 7 (fun q => if bmask.testBit q.val then 1 else 0)

/-- Auxiliary definition `basePattern2` in `Family2Ladder4`. -/
def basePattern2 (idx : Fin 22) (r : Fin 9) : Bool :=
  if h : idx.val < 10 then baseRole2L ⟨idx.val, h⟩ r
  else baseRole2R ⟨idx.val - 10, by omega⟩ r

/-- Auxiliary definition `isSepMask` in `Family2Ladder4`. -/
def isSepMask (n : Nat) (f : Fin n → Bool) (h : Fin n) : Bool :=
  allFin n (fun i => if i == h then true else (f i != f h))

-- Check `|M| = 6` strict-gap model (`bmask : Fin 128`, `lbits : Fin 16`):
/-- Auxiliary definition `card6RoleVec2` in `Family2Ladder4`. -/
def card6RoleVec2 (bmask lbits : Nat) : List (Fin 9) :=
  let b05 : List (Fin 9) := (listOfFin 6 (fun q => (q, bmask.testBit q.val))).filterMap
    (fun e => if e.2 then some ⟨e.1.val, by omega⟩ else none)
  let m := 6 - popMask7 bmask
  let lads : List (Fin 9) := listOfFin m (fun i => if lbits.testBit i.val then ⟨7, by decide⟩ else ⟨6, by decide⟩)
  let bO : List (Fin 9) := if bmask.testBit 6 then [⟨8, by decide⟩] else []
  b05 ++ lads ++ bO

/-- Auxiliary definition `card6LadCount2` in `Family2Ladder4`. -/
def card6LadCount2 (lbits m : Nat) (isB : Bool) : Nat :=
  sumFin m (fun i => if lbits.testBit i.val == isB then 1 else 0)

/-- Auxiliary definition `card6GapOk2` in `Family2Ladder4`. -/
def card6GapOk2 (lbits m cutB cutA : Nat) : Bool :=
  allFin m (fun i =>
    if cutB ≤ i.val && i.val + 1 < cutA then
      (!lbits.testBit i.val) && lbits.testBit (i.val + 1)
    else true)

/-- Auxiliary definition `card6NoSep2` in `Family2Ladder4`. -/
def card6NoSep2 (roles : List (Fin 9)) (bPre m lbits : Nat) (hIdx : Nat) : Bool :=
  let n := roles.length
  if hh : hIdx < n then
    let rAt (i : Fin n) : Fin 9 := roles.get ⟨i.val, i.isLt⟩
    let baseOk := allFin 22 (fun idx => !isSepMask n (fun i => basePattern2 idx (rAt i)) ⟨hIdx, hh⟩)
    let stepOk := allFin (m + 1) (fun cB => allFin (m + 1) (fun cA =>
      if cB.val ≤ cA.val && card6GapOk2 lbits m cB.val cA.val then
        let stepPat (isA : Bool) (i : Fin n) : Bool :=
          let r := rAt i
          if r.val < 6 then
            if isA then (r.val == 1 || r.val == 2 || r.val == 3 || r.val == 4 || r.val == 5)
            else (r.val == 1 || r.val == 4 || r.val == 5)
          else if r.val == 8 then false
          else
            let li := i.val - bPre
            if r.val == 6 then decide (cA.val ≤ li) else decide (li < cB.val)
        (!isSepMask n (stepPat true) ⟨hIdx, hh⟩) && (!isSepMask n (stepPat false) ⟨hIdx, hh⟩)
      else true))
    baseOk && stepOk
  else false

/-- Auxiliary definition `checkCard6Code2` in `Family2Ladder4`. -/
def checkCard6Code2 (code : Nat) : Bool :=
  let bmask := code / 16
  let lbits := code % 16
  let bcnt := popMask7 bmask
  if 2 ≤ bcnt && bcnt ≤ 6 then
    let m := 6 - bcnt
    if lbits < 2 ^ m && card6LadCount2 lbits m false ≤ 2 && card6LadCount2 lbits m true ≤ 2 then
      let bPre := sumFin 6 (fun q => if bmask.testBit q.val then 1 else 0)
      let ch := pickHeavy2Card6 bmask lbits
      if ch < 6 then
        card6NoSep2 (card6RoleVec2 bmask lbits) bPre m lbits ch
      else if ch == 6 then
        (!bmask.testBit 4) &&
        let bmask7 := bmask + 16
        let bPre7 := sumFin 6 (fun q => if bmask7.testBit q.val then 1 else 0)
        let h4 := sumFin 4 (fun q => if bmask.testBit q.val then 1 else 0)
        let roles7 :=
          ((listOfFin 6 (fun q => (q, bmask7.testBit q.val))).filterMap
            (fun e => if e.2 then some ⟨e.1.val, by omega⟩ else none)) ++
          (listOfFin m (fun i => if lbits.testBit i.val then ⟨7, by decide⟩ else ⟨6, by decide⟩)) ++
          (if bmask7.testBit 6 then [⟨8, by decide⟩] else [])
        card6NoSep2 roles7 bPre7 m lbits h4
      else false
    else true
  else true

theorem checkCard6_2_c0 : allPow2 9 0 (fun c => checkCard6Code2 c) = true := by decide
theorem checkCard6_2_c1 : allPow2 9 512 (fun c => checkCard6Code2 c) = true := by decide
theorem checkCard6_2_c2 : allPow2 9 1024 (fun c => checkCard6Code2 c) = true := by decide
theorem checkCard6_2_c3 : allPow2 9 1536 (fun c => checkCard6Code2 c) = true := by decide

theorem checkCard6_2_all (c : Nat) (hc : c < 2048) : checkCard6Code2 c = true := by
  by_cases h0 : c < 512
  · exact (allPow2_eq_true_iff 9 0 _).mp checkCard6_2_c0 c (Nat.zero_le _) h0
  · by_cases h1 : c < 1024
    · exact (allPow2_eq_true_iff 9 512 _).mp checkCard6_2_c1 c (by omega) (by omega)
    · by_cases h2 : c < 1536
      · exact (allPow2_eq_true_iff 9 1024 _).mp checkCard6_2_c2 c (by omega) (by omega)
      · exact (allPow2_eq_true_iff 9 1536 _).mp checkCard6_2_c3 c (by omega) (by omega)

-- Check `|M| ≥ 8` order-free model (`bmask : Fin 128`, `nA : Fin 3`, `nB : Fin 3`):
/-- Auxiliary definition `ge8SlotPresent2` in `Family2Ladder4`. -/
def ge8SlotPresent2 (bmask nA nB : Nat) (s : Fin 11) : Bool :=
  if s.val < 7 then bmask.testBit s.val
  else if s.val < 9 then decide (s.val - 7 < nA)
  else decide (s.val - 9 < nB)

/-- Auxiliary definition `ge8SlotRole2` in `Family2Ladder4`. -/
def ge8SlotRole2 (s : Fin 11) : Fin 9 :=
  if h : s.val < 6 then ⟨s.val, by omega⟩
  else if s.val == 6 then ⟨8, by decide⟩
  else if s.val < 9 then ⟨6, by decide⟩
  else ⟨7, by decide⟩

/-- Auxiliary definition `isSep11` in `Family2Ladder4`. -/
def isSep11 (active : Fin 11 → Bool) (f : Fin 11 → Bool) (h : Fin 11) : Bool :=
  allFin 11 (fun s => if active s && (s != h) then (f s != f h) else true)

/-- Auxiliary definition `checkGe8Code2` in `Family2Ladder4`. -/
def checkGe8Code2 (code : Nat) : Bool :=
  let bmask := code / 9
  let nA := (code % 9) / 3
  let nB := code % 3
  let sz := popMask7 bmask + nA + nB
  if 8 ≤ sz && sz % 2 == 0 then
    let ch := pickHeavy2Ge8 bmask nA nB
    if hch : ch < 11 then
      let h : Fin 11 := ⟨ch, hch⟩
      let act := ge8SlotPresent2 bmask nA nB
      let baseOk := allFin 22 (fun idx => !isSep11 act (fun s => basePattern2 idx (ge8SlotRole2 s)) h)
      let stepOk := allFin 3 (fun cA => allFin 3 (fun cB =>
        let stepPat (isA : Bool) (s : Fin 11) : Bool :=
          if s.val < 6 then
            if isA then (s.val == 1 || s.val == 2 || s.val == 3 || s.val == 4 || s.val == 5)
            else (s.val == 1 || s.val == 4 || s.val == 5)
          else if s.val == 6 then false
          else if s.val < 9 then decide (cA.val ≤ s.val - 7)
          else decide (s.val - 9 < cB.val)
        (!isSep11 act (stepPat true) h) && (!isSep11 act (stepPat false) h)))
      act h && baseOk && stepOk
    else false
  else true

theorem checkGe8_2_all :
    allPow2 11 0 (fun c => if c < 1152 then checkGe8Code2 c else true) = true := by
  decide

end HECK24

end

end Papers.hec_ladder_facets
