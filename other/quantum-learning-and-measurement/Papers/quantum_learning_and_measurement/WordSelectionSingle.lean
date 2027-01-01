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

public import Papers.quantum_learning_and_measurement.WordSelectionCalls
public import Papers.quantum_learning_and_measurement.WordFamilyTen
public import Papers.quantum_learning_and_measurement.PhaseParityTangent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The largest quadrature slope is bounded by one-copy information
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordContour WordArms
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {S : Submodule ℝ (Mat n)} {V W X D Z : Mat n}

theorem slope_bound (hx : proc S X) (hV : X = V * Vᴴ) (hD : D = W * Vᴴ + V * Wᴴ)
    (hz : cross S Z) (he : (X * Z).trace.im = 0) :
    (D*Z).trace.im^2 ≤ jOne S X D := by
  obtain ⟨F,G,hf,hg,hp⟩ := hz
  let u := -Complex.I
  have hu : u * conj u = 1 := by simp [u]
  let H : Bool → Mat n := fun b => if b then quadrature F Z G u else quadrature F Z G (-u)
  have hpos : ∀ b, (H b).PosSemidef := by
    rintro (_|_)
    · exact quadrature_psd hp (by simpa using hu : -u * conj (-u) = 1)
    exact quadrature_psd hp hu
  have ht : tester S (∑ i, H i) := by
    rw [Fintype.sum_bool]
    simp only [H, ite_true, Bool.false_eq_true, ite_false, quadrature_sum, smul_add]
    exact hf.mix hg (by norm_num) (by norm_num) (by norm_num)
  apply le_trans _ (oneFisher_le_jOne hV hD hpos ht)
  have hd : D.IsHermitian := by rw [hD]; exact gram_derivative_hermitian _ _
  have hg₀ : rp (H true) D - rp (H false) D = (D*Z).trace.im := by
    simpa [H,u,Complex.mul_re] using quadrature_difference hd F Z G u
  have p : rp (H true) X = 1/2 := by
    simpa [H,u,Complex.mul_re,he] using quadrature_rp (Z:=Z) (u:=u)
      (hf.rp_eq hx) (hg.rp_eq hx) hx.1.isHermitian
  have q : rp (H false) X = 1/2 := by
    simpa [H,u,Complex.mul_re,he] using quadrature_rp (Z:=Z) (u:=-u)
      (hf.rp_eq hx) (hg.rp_eq hx) hx.1.isHermitian
  rw [oneFisher, Fintype.sum_bool, p, q, ← hg₀]
  nlinarith [sq_nonneg (rp (H true) D + rp (H false) D)]

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
