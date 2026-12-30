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

public import Papers.quantum_learning_and_measurement.LearnBridgeChains
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Leading terms for the support test

A linear form vanishing on every tensor power of a rectangular matrix
is determined by its coefficients on the words containing a sufficiently
long decreasing subsequence.  This replaces the tableau dimension count
in the falling tail estimate.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] {t l : ℕ}

theorem height_strict {w : Fin t → D} {b : Fin t → Fin l} (hb : Sorted w b)
    (i : Fin t) (a : ℕ) (ha : a ≠ letter (w i)) :
    height w b (b i) (letter (w i)) + weight i * a <
      height w b (b i) a + weight i * letter (w i) := by
  let j := letter (w i)
  rcases lt_or_gt_of_ne ha with h | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.le
    have hk' : 0 < k := by omega
    have hs : ∑ x ∈ range k, slope w b (b i) (a + x) <
        ∑ _x ∈ range k, weight i := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hk'.ne')
      intro x hx
      apply slope_low hb
      have := mem_range.mp hx
      omega
    rw [sum_const, card_range, smul_eq_mul, mul_comm] at hs
    unfold height
    rw [hk, sum_range_add, Nat.mul_add]
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have hk : 0 < k := by omega
    have hs : ∑ _x ∈ range k, weight i <
        ∑ x ∈ range k, slope w b (b i) (letter (w i) + x) := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hk.ne')
      intro x _
      exact slope_high b i (Nat.le_add_right _ _)
    rw [sum_const, card_range, smul_eq_mul, mul_comm] at hs
    unfold height
    rw [sum_range_add, Nat.mul_add]
    omega

/-- `priority` is given by `∑ i, weight i * letter (w i)`. -/
def priority (w : Fin t → D) := ∑ i, weight i * letter (w i)

/-- `level` is given by `∑ i, height w b (b i) (letter (v i))`. -/
def level (w : Fin t → D) (b : Fin t → Fin l) (v : Fin t → D) :=
  ∑ i, height w b (b i) (letter (v i))

theorem level_strict {w v : Fin t → D} {b : Fin t → Fin l} (hb : Sorted w b)
    (hvw : v ≠ w) (h : priority w ≤ priority v) :
    level w b w < level w b v := by
  have hs : level w b w + priority v < level w b v + priority w := by
    unfold level priority
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_lt_sum ?_ ?_
    · intro i _
      by_cases hi : v i = w i
      · rw [hi]
      · exact (height_strict hb i _ (letter_inj.ne hi)).le
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hvw
      exact ⟨i, mem_univ _, height_strict hb i _ (letter_inj.ne hi)⟩
  omega

private theorem leading_coeff {ι : Type*} [Fintype ι] (f : ι → ℂ) (p : ι → ℕ)
    (h : ∀ z : ℂ, ∑ v, f v * z ^ p v = 0) (w : ι)
    (hw : ∀ v, v ≠ w → f v ≠ 0 → p w < p v) : f w = 0 := by
  classical
  have hp : ∑ v, Polynomial.C (f v) * Polynomial.X ^ p v = (0 : Polynomial ℂ) := by
    apply Polynomial.funext
    intro z
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] using h z
  have hc := congrArg (fun P : Polynomial ℂ => P.coeff (p w)) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [sum_eq_single w] at hc
  · simpa using hc
  · intro v _ hv
    by_cases hz : f v = 0
    · simp [hz]
    · simp [(hw v hv hz).ne]
  · simp

theorem determined {f : (Fin t → D) → ℂ}
    (hz : ∀ v, Bad (l + 1) v → f v = 0)
    (hh : ∀ (G : Matrix D (Fin l) ℂ) (b : Fin t → Fin l),
      ∑ v, f v * copies t G v b = 0) :
    ∀ w, f w = 0 := by
  classical
  by_contra! he
  obtain ⟨v, hv⟩ := he
  let S := univ.filter fun v => f v ≠ 0
  obtain ⟨w, hw, hm⟩ := exists_min_image S priority ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hn := (mem_filter.mp hw).2
  obtain ⟨b, hb⟩ := color (l := l) (w := w) (fun h => hn (hz w h))
  apply hn
  apply leading_coeff f (level w b) _ w
  · intro y hy hy'
    exact level_strict hb hy (hm y (mem_filter.mpr ⟨mem_univ _, hy'⟩))
  · intro z
    let G := Matrix.of (fun a : D => fun r : Fin l => z ^ height w b r (letter a))
    simpa only [G, level, copies_apply, of_apply, Finset.prod_pow_eq_pow_sum] using hh G b

theorem block_zero {B : Mat (Fin t → D)}
    (hz : ∀ i v, Bad (l + 1) v → B i v = 0)
    (hh : ∀ G : Matrix D (Fin l) ℂ, B * copies t G = 0) : B = 0 := by
  classical
  ext i j
  apply determined (hz i) _ j
  intro G b
  exact congrArg (fun M => M i b) (hh G)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
