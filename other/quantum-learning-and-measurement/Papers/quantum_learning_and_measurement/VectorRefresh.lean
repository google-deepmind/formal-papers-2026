/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.VectorDraw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reallocating the whole derivative to a random set of coordinates
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {ι : Type} [Fintype ι] [DecidableEq ι] [AddGroup ι]
variable {S : Finset ι} {s r i : ι} {j : ℕ}

/-- `level` is given by `Real.sqrt (f p k j/k)`. -/
def level (p k j : ℕ) := Real.sqrt (f p k j/k)

theorem level_sq {k : ℕ} (p j : ℕ) (hk : 0 < k) :
    level p k j ^ 2 = f p k j/k :=
  Real.sq_sqrt (div_nonneg (f_nonneg _ _ _) (by positivity))

theorem level_root {k : ℕ} (p j : ℕ) (hk : 0 < k) :
    k*level p k j = Real.sqrt (k*f p k j) := by
  have hn := f_nonneg p k j
  have hn' : 0 ≤ level p k j := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,level_sq p j hk,Real.sq_sqrt (by positivity)]
  field_simp

theorem level_gain {k : ℕ} (p j : ℕ) (hk : 0 < k) :
    k*(1+level p k j)^2 = k + (f p k (j+1)-p) := by
  have h := level_sq p j hk
  rw [eq_div_iff (by positivity)] at h
  rw [f_succ]
  linarith only [h,level_root p j hk]

/-- `afterCall` is given by `1 + level (Fintype.card ι) S.card j * mark S s i`. -/
def afterCall (S : Finset ι) (j : ℕ) (s i : ι) :=
  1 + level (Fintype.card ι) S.card j * mark S s i

theorem after_pos (S : Finset ι) (j : ℕ) (s i : ι) : 0 < afterCall S j s i :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.sqrt_nonneg _) (mark_nonneg _ _ _))

theorem inclusion (hs : 0 < S.card) (j : ℕ) (s i : ι) :
    selected S j s i =
      S.card * (afterCall S j s i)^2 / f (Fintype.card ι) S.card (j+1) := by
  have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hf := f_pos hp (Nat.succ_pos j) S.card
  rw [selected_eq,afterCall,mark]
  by_cases h : i-s ∈ S
  · simp only [h,ite_true,mul_one,level_gain _ _ hs]
    field_simp
  simp [h]

theorem inclusion_pos (hs : 0 < S.card) (j : ℕ) (s i : ι) :
    0 < selected S j s i := by
  have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [inclusion hs]
  exact div_pos (mul_pos (by positivity) (sq_pos_of_pos (after_pos S j s i)))
    (f_pos hp (Nat.succ_pos j) S.card)

theorem exact_refresh (hs : 0 < S.card) (j : ℕ) (s i : ι) :
    afterCall S j s i / Real.sqrt (selected S j s i) =
      level (Fintype.card ι) S.card (j+1) := by
  have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hf := f_pos hp (Nat.succ_pos j) S.card
  have ha := after_pos S j s i
  apply (sq_eq_sq₀ (by positivity) (show 0 ≤ level (Fintype.card ι) S.card (j+1) from
      Real.sqrt_nonneg _)).mp
  rw [div_pow,Real.sq_sqrt (inclusion_pos hs j s i).le,inclusion hs,level_sq _ _ hs]
  field_simp

end Phase.VectorMemory


end

end Papers.quantum_learning_and_measurement
