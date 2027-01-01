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

public import Papers.quantum_learning_and_measurement.ResetBridgeTesterProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The support function is the signed tester norm

On the difference of two deterministic processes, one half of this
norm is the exact one-use contrast, already attained by an overlap.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]


theorem binary_bound (hv : traceless V) (J : Mat n) (hf : F.PosSemidef)
    (hg : G.PosSemidef) (ht : tester V (F + G)) :
    |rp F J| + |rp G J| ≤ support V J := by
  have hh : ∀ i : Bool, (if i then F else G).PosSemidef := by
    intro i
    cases i <;> assumption
  have he : tester V (∑ i : Bool, if i then F else G) := by simpa using ht
  simpa using signed hv J hh he

theorem binary_maximum (hv : traceless V) (hj : J.IsHermitian) :
    ∃ F G : Mat n, F.PosSemidef ∧ G.PosSemidef ∧ tester V (F+G) ∧
      |rp F J| + |rp G J| = support V J := by
  obtain ⟨Z,⟨F,G,hf,hg,hb⟩,he⟩ := (support_duality hv J).1.1
  have ha := quadrature_psd hb (show (1:ℂ)*conj 1 = 1 by simp)
  have hd := quadrature_psd hb (show (-1:ℂ)*conj (-1) = 1 by simp)
  have ht : tester V (quadrature F Z G 1 + quadrature F Z G (-1)) := by
    rw [quadrature_sum,smul_add]
    exact hf.mix hg (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_,_,ha,hd,ht,le_antisymm (binary_bound hv _ ha hd ht) ?_⟩
  have h := quadrature_difference hj F Z G 1
  rw [one_mul] at h
  rw [← he,rp,← h,sub_eq_add_neg]
  exact add_le_add (le_abs_self _) (neg_le_abs _)

omit [Fintype n] [DecidableEq n] [Nonempty n] in
lemma copies_sub_one (X Y : Mat n) : copies 1 (Y-X) = copies 1 Y - copies 1 X := by
  ext i j
  simp [copies_apply]

theorem unrestricted_single_upper (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    tAll V 1 X Y ≤ support V (Y-X)/2 := by
  obtain ⟨F,G,ht,he⟩ := tAll_attained 1 hv X Y
  have h := (support_duality hv (Y-X)).2.1.tensor_bound ht
  rw [copies_sub_one,pow_one] at h
  have h' := (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans h
  change |rp F (copies 1 Y - copies 1 X)| + |rp G (copies 1 Y - copies 1 X)| ≤ _ at h'
  have hg : rp G (copies 1 Y) - rp G (copies 1 X) =
      -(rp F (copies 1 Y) - rp F (copies 1 X)) := by
    linarith only [ht.rp_sum hx,ht.rp_sum hy]
  rw [rp_sub,rp_sub,hg,abs_neg,← two_mul] at h'
  rw [← he,advantage,le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact h'

theorem single_identity (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    tAll V 1 X Y = support V (Y-X)/2 ∧ tCross V 1 X Y = tAll V 1 X Y := by
  obtain ⟨Z,hz,he⟩ := (support_duality hv (Y-X)).1.1
  have h : support V (Y-X)/2 ≤ tCross V 1 X Y := by
    refine le_trans ?_ (cross.le_tCross hz 1 hv X Y)
    rw [phaseGap,← he,rp,sub_mul,trace_sub,pow_one,pow_one]
    exact div_le_div_of_nonneg_right (Complex.re_le_norm _) (by norm_num)
  have ht := tCross_le_tAll 1 hv hx hy
  have hu := unrestricted_single_upper hv hx hy
  exact ⟨le_antisymm hu (h.trans ht),le_antisymm ht (hu.trans h)⟩

end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
