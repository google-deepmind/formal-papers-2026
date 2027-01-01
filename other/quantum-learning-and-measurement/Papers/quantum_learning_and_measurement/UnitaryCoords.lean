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

public import Papers.quantum_learning_and_measurement.UnitaryWhiten

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Whitened one-sensor program under a real change of output coordinates
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


variable {p r h m d : ℕ} {n : Type} [Fintype n] {A : Option (Fin p) → Matrix n n ℂ}
    {G : Matrix (Fin h) (Fin p) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
    {ρ : Matrix n n ℂ} {L : Matrix (Fin h) (Option (Fin p)) ℂ}

theorem Feasible.mix (hf : Feasible m A G V ρ L) (R : Matrix (Fin r) (Fin h) ℝ) :
    Feasible m A (R*G) (R*V*Rᵀ) ρ (R.map Complex.ofReal * L) := by
  refine ⟨hf.rho_psd, hf.rho_trace, ?_, ?_, ?_⟩
  · have hu := hf.gram.mul_mul_conjTranspose_same
      (Matrix.fromBlocks (R.map Complex.ofReal) 0 0 (1 : Matrix (Option (Fin p)) _ ℂ))
    have hr : Rᵀ.map Complex.ofReal = (R.map Complex.ofReal)ᴴ := by
      ext i j
      simp
    have hR : (R*V*Rᵀ).map Complex.ofReal =
        (R.map Complex.ofReal) * (V.map Complex.ofReal) * (R.map Complex.ofReal)ᴴ := by
      rw [← hr]
      ext i j
      simp [Matrix.mul_apply,Complex.ofReal_sum]
    rw [hR]
    simpa [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.conjTranspose_mul]
      using hu
  · intro a
    simp [Matrix.mul_apply,hf.zero]
  intro a i
  simp only [Matrix.mul_apply,Matrix.map_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,
    Finset.mul_sum,← hf.gain]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Feasible.whiten (hf : Feasible m A G V ρ L) (hr : G.rank = r) :
    ∃ (D : Matrix (Fin r) (Fin p) ℝ) (B : Matrix (Fin h) (Fin r) ℝ)
      (Z : Matrix (Fin r) (Option (Fin p)) ℂ),
      Feasible m A D 1 ρ Z ∧ B * D = G ∧ (V - B * Bᵀ).PosSemidef := by
  obtain ⟨R,B,hv,hg,hb⟩ := hf.reduction hr
  have hx := hf.mix R
  rw [hv] at hx
  exact ⟨_,_,_,hx,hg,hb⟩

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
