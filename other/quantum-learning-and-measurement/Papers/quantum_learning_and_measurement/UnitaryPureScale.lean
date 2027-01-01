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

public import Papers.quantum_learning_and_measurement.UnitaryGram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Scaling of the entire covariance region

A congruence on the estimate indices rescales the full complex Gram
block. No inverse of a covariance matrix or of a sensor Gram matrix is
needed, even for the reverse direction.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section
namespace Phase.UnitaryMemory

variable {n : Type} [Fintype n] {m p r : ℕ}
  {A : Option (Fin p) → Mat n} {ρ : Mat n}
  {G : Matrix (Fin r) (Fin p) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}
  {L : Matrix (Fin r) (Option (Fin p)) ℂ}

theorem Feasible.rescale {j : ℕ} (hf : Feasible m A G V ρ L)
    (s : ℝ) (he : (j : ℝ) * s = (m : ℝ)) :
    Feasible j A G (s ^ 2 • V) ρ (s • L) := by
  refine ⟨hf.rho_psd,hf.rho_trace,?_,?_,?_⟩
  · have h := hf.gram.mul_mul_conjTranspose_same
      (fromBlocks (s • (1 : Mat (Fin r))) 0 0 (1 : Mat (Option (Fin p))))
    rw [Matrix.map_smul _ _ (fun a => by simp [Complex.real_smul])]
    simpa [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, sq] using h
  · intro a
    rw [Matrix.smul_apply, hf.zero, smul_zero]
  · intro a i
    rw [Matrix.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, ← hf.gain, ← he]
    ring

theorem feasible_one_iff (hm : 0 < m) :
    (∃ ρ L, Feasible m A G V ρ L) ↔
    ∃ ρ L, Feasible 1 A G ((m : ℝ) ^ 2 • V) ρ L := by
  constructor
  · rintro ⟨ρ,L,h⟩
    exact ⟨ρ,(m : ℝ) • L,h.rescale _ (by simp)⟩
  · rintro ⟨ρ,L,h⟩
    have hm' : (m : ℝ) ≠ 0 := by positivity
    refine ⟨ρ,(m : ℝ)⁻¹ • L,?_⟩
    simpa only [smul_smul, ← mul_pow, inv_mul_cancel₀ hm', one_pow, one_smul] using
      h.rescale (j := m) (m : ℝ)⁻¹ (by simp [hm'])


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
