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

public import Papers.quantum_learning_and_measurement.PhaseCurve

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact quadratic scaling of the signal and the loss

Apply two congruences to the same positive tester block. Their sum gives
the desired cross block while restoring both diagonal normalizations.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

variable {n : Type*} {V : Submodule ℝ (Mat n)} {t : ℝ}
variable {X X₀ X₁ D F G Z : Mat n}

/-- (1-t²) U + t² Re Z + i t Im Z, written using only real coefficients. -/
def weaken (F G Z : Mat n) (t : ℝ) : Mat n :=
  ((1-t^2)/2) • (F+G) + ((t^2+t)/2) • Z + ((t^2-t)/2) • Zᴴ

variable [Fintype n] [DecidableEq n]

/-- Congruence by the symmetric mixing matrix and a correction on the
difference of the two arms. The correction has nonnegative weight. -/
theorem weaken_cross (hf : tester V F) (hg : tester V G)
    (hp : (fromBlocks F Z Zᴴ G).PosSemidef) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    cross V (weaken F G Z t) := by
  let a := (1+t)/2
  let b := (1-t)/2
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hab : a+b = 1 := by unfold a b; ring
  refine ⟨_,_,hf.mix hg ha hb hab,hf.mix hg hb ha ((add_comm b a).trans hab),?_⟩
  have h₁ := hp.mul_mul_conjTranspose_same
    (fromBlocks (a • (1 : Mat n)) (b • (1 : Mat n)) (b • (1 : Mat n)) (a • (1 : Mat n)))
  have h₂ := hp.mul_mul_conjTranspose_same
    (fromBlocks (1 : Mat n) (-1 : Mat n) (1 : Mat n) (-1 : Mat n))
  have hh := h₁.add (h₂.smul (mul_nonneg ha hb))
  simp only [fromBlocks_conjTranspose, conjTranspose_smul, star_trivial, conjTranspose_neg,
    conjTranspose_one, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    mul_one, neg_mul, mul_neg, fromBlocks_smul, fromBlocks_add] at hh
  convert hh using 1
  simp only [fromBlocks_inj, weaken, conjTranspose_add, conjTranspose_smul, star_trivial,
    conjTranspose_conjTranspose, hf.1.isHermitian.eq, hg.1.isHermitian.eq, a, b]
  exact ⟨by module, by module, by module, by module⟩

lemma weaken_loss (hf : tester V F) (hg : tester V G) (hx : proc V X) (Z : Mat n) (t : ℝ) :
    1 - rp X (weaken F G Z t) = t^2 * (1 - rp X Z) := by
  rw [weaken, rp_add, rp_add, rp_smul, rp_smul, rp_smul, rp_add, hf.rp_eq hx, hg.rp_eq hx,
    rp_conj hx.1.isHermitian]
  ring

omit [DecidableEq n] in
lemma weaken_im (hf : F.IsHermitian) (hg : G.IsHermitian) (hd : D.IsHermitian)
    (Z : Mat n) (t : ℝ) :
    (D * weaken F G Z t).trace.im = t * (D * Z).trace.im := by
  simp only [weaken, mul_add, Matrix.mul_smul, trace_add, trace_smul, Complex.add_im,
    Complex.smul_im, smul_eq_mul, trace_adj hd, Complex.conj_im,
    trace_im_zero hd hf, trace_im_zero hd hg]
  ring

/-- One block simultaneously works for every process and every Hermitian direction. -/
theorem cross.weaken (hz : cross V Z) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ W, cross V W ∧
      (∀ X, proc V X → 1 - rp X W = t^2 * (1 - rp X Z)) ∧
      (∀ D, D.IsHermitian → (D * W).trace.im = t * (D * Z).trace.im) := by
  obtain ⟨F,G,hf,hg,hp⟩ := hz
  exact ⟨_,weaken_cross hf hg hp ht ht',fun _ hx => weaken_loss hf hg hx Z t,
    fun _ hd => weaken_im hf.1.isHermitian hg.1.isHermitian hd Z t⟩


end Phase
end

end Papers.quantum_learning_and_measurement
