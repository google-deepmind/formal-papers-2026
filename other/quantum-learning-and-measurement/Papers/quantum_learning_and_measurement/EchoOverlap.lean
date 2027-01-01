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

public import Papers.quantum_learning_and_measurement.EchoFidelity
public import Papers.quantum_learning_and_measurement.BlockTraceNorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A root-overlap bound for any two effects of a measurement
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


variable {ι : Type} [Fintype ι] {X Y E F : Mat ι}

theorem positive_factor (hx : X.PosSemidef) : ∃ A, X = Aᴴ * A := by
  classical
  obtain ⟨A,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  exact ⟨A,ha⟩

section
open scoped Matrix.Norms.Frobenius

theorem root_pair (A B : Mat ι) : Real.sqrt (rp (Aᴴ * A) (Bᴴ * B)) = ‖A * Bᴴ‖ := by
  have he := Matrix.frobenius_norm_sq_eq_trace (A * Bᴴ)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc Aᴴ A Bᴴ,Matrix.mul_assoc (Aᴴ*A) Bᴴ,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at he
  have hh : rp (Aᴴ * A) (Bᴴ * B) = ‖A * Bᴴ‖ ^ 2 := by rw [rp,← he,Complex.ofReal_re]
  rw [hh,Real.sqrt_sq (norm_nonneg _)]

theorem root_sum [DecidableEq ι] (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (he : E.PosSemidef) (hf : F.PosSemidef) (hs : E + F = 1) :
    Real.sqrt (rp X Y) ≤ Real.sqrt (rp X E) * Real.sqrt (rp Y E) +
      Real.sqrt (rp X F) * Real.sqrt (rp Y F) := by
  obtain ⟨A,rfl⟩ := positive_factor hx
  obtain ⟨B,rfl⟩ := positive_factor hy
  obtain ⟨C,rfl⟩ := positive_factor he
  obtain ⟨D,rfl⟩ := positive_factor hf
  rw [rp_comm (Bᴴ * B) (Cᴴ * C),rp_comm (Bᴴ * B) (Dᴴ * D)]
  simp only [root_pair]
  have hh : A * Bᴴ = A * Cᴴ * (C * Bᴴ) + A * Dᴴ * (D * Bᴴ) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc (A * Dᴴ),Matrix.mul_assoc A Cᴴ,
      Matrix.mul_assoc A Dᴴ,← Matrix.add_mul,← Matrix.mul_add,hs,Matrix.mul_one]
  rw [hh]
  exact (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _)
    (Matrix.frobenius_norm_mul _ _))
end

theorem binary_loss {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hP : p ≤ 1) (hQ : q ≤ 1) (ht : 0 ≤ t)
    (hs : Real.sqrt t ≤ Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q)) :
    (p-q)^2 ≤ 1-t := by
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt ht] at hh
  have hf := sq_nonneg (Real.sqrt p * Real.sqrt (1-p) - Real.sqrt q * Real.sqrt (1-q))
  rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq,
    Real.sq_sqrt (sub_nonneg.mpr hP),Real.sq_sqrt (sub_nonneg.mpr hQ)] at hh
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq,
    Real.sq_sqrt (sub_nonneg.mpr hP),Real.sq_sqrt (sub_nonneg.mpr hQ)] at hf
  nlinarith only [hf,hh]

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
