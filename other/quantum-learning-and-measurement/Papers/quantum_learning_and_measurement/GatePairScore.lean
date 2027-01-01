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

public import Papers.quantum_learning_and_measurement.GatePairParts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two-state contrast

Multiplying the overlap by k accounts for a future sequence of
independent declared blocks. Superadditivity follows by representing
contrast and twice the overlap as coordinates on a circle.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Gram

variable {G H : Gram} {k l : ℝ}

/-- `score` is given by `Real.sqrt (G.mass^2 - (2*k*G.c)^2)`. -/
def score (G : Gram) (k : ℝ) := Real.sqrt (G.mass^2 - (2*k*G.c)^2)

theorem score_nonneg (G : Gram) (k : ℝ) : 0 ≤ G.score k := Real.sqrt_nonneg _

theorem score_le (G : Gram) (k : ℝ) : G.score k ≤ G.mass :=
  Real.sqrt_le_iff.mpr ⟨G.mass_nonneg,sub_le_self _ (sq_nonneg _)⟩

theorem score_zero (k : ℝ) : (0 : Gram).score k = 0 :=
  ((score_le 0 k).trans_eq (zero_add 0)).antisymm (score_nonneg 0 k)

theorem score_max (G : Gram) : G.score 0 = G.mass := by
  simp [score,Real.sqrt_sq G.mass_nonneg]

theorem score_perfect (G : Gram) (k : ℝ) :
    G.score k = G.mass ↔ k = 0 ∨ G.c = 0 := by
  constructor
  · intro h
    by_cases hg : G.mass = 0
    · exact Or.inr (congrArg Gram.c (mass_zero hg))
    have ht := G.mass_nonneg.lt_of_ne (Ne.symm hg)
    have hb : 0 < G.score k := ht.trans_eq h.symm
    have hp := Real.sqrt_pos.mp hb
    have he := Real.sq_sqrt hp.le
    rw [← show G.score k = Real.sqrt _ from rfl,h] at he
    have hz : (2*k*G.c)^2 = 0 := by linarith
    simpa using hz
  · rintro (rfl | hc)
    · exact G.score_max
    · simp [score,hc,Real.sqrt_sq G.mass_nonneg]

theorem score_sq (G : Gram) (hk : 0 ≤ k) (hu : k ≤ 1) :
    G.score k ^ 2 + (2*k*G.c)^2 = G.mass^2 := by
  have ht : 2*k*G.c ≤ G.mass := by
    rw [mul_right_comm]
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) G.hc) hu).trans G.twice_le
  have hi := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) hk) G.hc) ht 2
  rw [score,Real.sq_sqrt (sub_nonneg.mpr hi),sub_add_cancel]

theorem score_anti (G : Gram) (hk : 0 ≤ k) (hl : k ≤ l) : G.score l ≤ G.score k :=
  Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (by norm_num) hk) G.hc)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) G.hc) 2) _)

theorem Covers.score (h : G.Covers H) (k : ℝ) : H.score k ≤ G.score k := by
  unfold Gram.score
  rw [h.mass_eq,mul_pow (2*k) H.c,mul_pow (2*k) G.c]
  exact Real.sqrt_le_sqrt (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ G.hc h.cross 2) (sq_nonneg _)) _)

theorem score_scale (G : Gram) (k : ℝ) {x : ℝ} (h : 0 ≤ x) :
    (G.scale x h).score k = x*G.score k := by
  rw [score,score,scale_mass]
  change Real.sqrt ((x*G.mass)^2 - (2*k*(x*G.c))^2) = _
  rw [show (x*G.mass)^2-(2*k*(x*G.c))^2 = x^2*(G.mass^2-(2*k*G.c)^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h]

theorem gap_le (G : Gram) : |G.a-G.b| ≤ G.score 1 := by
  have h := G.score_sq zero_le_one le_rfl
  have hs := G.score_nonneg 1
  unfold mass at h
  exact abs_le.mpr (by constructor <;> nlinarith [G.bound])

theorem Relaxed.contrast {r : Type} [Fintype r] {P : r → Gram}
    (h : G.Relaxed P) (hk : 0 ≤ k) (hu : k ≤ 1) :
    ∑ i, (P i).score k ≤ G.score k := by
  let z := fun i : r => Complex.mk ((P i).score k) (2*k*(P i).c)
  have hz (i : r) : ‖z i‖ = (P i).mass := by
    rw [Complex.norm_def,Complex.normSq_mk,← sq,← sq,(P i).score_sq hk hu,
      Real.sqrt_sq (P i).mass_nonneg]
  have ht := norm_sum_le Finset.univ z
  simp only [hz,h.mass] at ht
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,← sq,← sq] at hs
  simp only [z,← Finset.mul_sum] at hs
  have hi := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk) G.hc)
    (mul_le_mul_of_nonneg_left h.cross (mul_nonneg (by norm_num) hk)) 2
  have hs' := G.score_sq hk hu
  nlinarith [G.score_nonneg k]

end Gram

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
