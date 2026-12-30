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

public import Papers.quantum_learning_and_measurement.VectorRead

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniformity of the newest instrument label
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {ι : Type} [Fintype ι] [DecidableEq ι] [AddGroup ι]
variable {S : Finset ι} {s r i : ι} {j : ℕ}

variable {H : Type} [Fintype H] {l : H → ι} {u : H → ℝ}

/-- Nominal history amplitudes with uniform final label. -/
structure Balanced (l : H → ι) (u : H → ℝ) : Prop where
  /-- `Balanced.pos` has type `∀ h, 0 < u h`. -/
  pos : ∀ h, 0 < u h
  /-- `Balanced.mean` has type `∀ g : ι → ℝ, (∑ h, u h ^ 2 * g (l h)) = (∑ r, g r) /
  Fintype.card ι`. -/
  mean : ∀ g : ι → ℝ, (∑ h, u h ^ 2 * g (l h)) = (∑ r, g r) / Fintype.card ι

/-- `startWeight` is given by `1 / Real.sqrt (Fintype.card ι)`. -/
def startWeight (ι : Type) [Fintype ι] (_ : ι) : ℝ :=
  1 / Real.sqrt (Fintype.card ι)

omit [DecidableEq ι] [AddGroup ι] in
theorem balanced_start (hp : 0 < Fintype.card ι) : Balanced id (startWeight ι) := by
  constructor
  · intro h
    unfold startWeight
    positivity
  intro g
  simp only [startWeight,div_pow,one_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ Fintype.card ι),
    id_eq,← Finset.mul_sum]
  ring

omit [DecidableEq ι] [AddGroup ι] in
theorem Balanced.mass (hu : Balanced l u) (hp : 0 < Fintype.card ι) :
    ∑ h, u h ^ 2 = 1 := by
  have h := hu.mean (fun _ => 1)
  simpa [hp.ne'] using h

/-- `nextWeight` is given by `u h.1 * Real.sqrt (draw k j (l h.1) h.2)`. -/
def nextWeight (l : H → ι) (u : H → ℝ) (k j : ℕ) (h : Σ _ : H, ι) :=
  u h.1 * Real.sqrt (draw k j (l h.1) h.2)

omit [AddGroup ι] in
theorem Balanced.succ (hu : Balanced l u) (k j : ℕ) :
    Balanced (fun h : Σ _ : H, ι => h.2) (nextWeight l u k j) := by
  constructor
  · intro h
    exact mul_pos (hu.pos h.1) (Real.sqrt_pos.2 (draw_pos _ _ _ _))
  intro g
  rw [Fintype.sum_sigma]
  simp only [nextWeight,mul_pow]
  simp_rw [fun s r => Real.sq_sqrt (draw_pos k j s r).le, mul_assoc,← Finset.mul_sum]
  rw [hu.mean (fun s => ∑ r, draw k j s r * g r),Finset.sum_comm]
  simp_rw [← Finset.sum_mul,draw_uniform,one_mul]

end Phase.VectorMemory


end

end Papers.quantum_learning_and_measurement
