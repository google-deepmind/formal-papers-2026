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

public import Papers.quantum_learning_and_measurement.ResetBridgeDiamondPure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The completely bounded trace norm is achieved on a pure state
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

namespace Diamond

open QuantumLearning.Block.Lower

universe u v w

open QuantumLearning.Block.Last (channel channel_tp Device)
open scoped Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
  {R : Type u} {e : Type v} [Fintype e] {f : Type w} [Fintype f]
  {P X Q : Mat (B × A)} {U Z W : Mat (A × R)}

variable [DecidableEq B] [DecidableEq A] [Nonempty B] [Nonempty A]


theorem induced_unit [Fintype R] [DecidableEq R] (X : Mat (B × A))
    (hz : traceNorm Z ≤ 1) :
    traceNorm (channel X Z) ≤ support (space B A) X :=
  (induced X Z).trans (mul_le_of_le_one_right (support_nonneg (proper B A) _) hz)

omit [Nonempty A] in
lemma pure_norm (x : A × A → ℂ) (ht : (vecMulVec x (star x)).trace = 1) :
    traceNorm (vecMulVec x (star x)) = 1 := by
  rw [traceNorm,CFC.abs_of_nonneg _ (posSemidef_vecMulVec_self_star x).nonneg,
    ht,Complex.one_re]

theorem stabilized (hx : X.IsHermitian) :
    IsGreatest {z : ℝ | ∃ Z : Mat (A × A), traceNorm Z ≤ 1 ∧
      traceNorm (channel X Z) = z} (support (space B A) X) := by
  constructor
  · obtain ⟨x,ht,he⟩ := pure_attains hx
    exact ⟨_,(pure_norm x ht).le,he⟩
  · rintro _ ⟨_,hz,rfl⟩
    exact induced_unit X hz

theorem all_refs (hx : X.IsHermitian) :
    IsGreatest {z : ℝ | ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R)
      (Z : Mat (A × R)), traceNorm Z ≤ 1 ∧ traceNorm (channel X Z) = z}
      (support (space B A) X) := by
  constructor
  · obtain ⟨Z,hz,he⟩ := (stabilized hx).1
    exact ⟨A, inferInstance, inferInstance, Z,hz,he⟩
  · rintro _ ⟨_,_,_,_,hz,rfl⟩
    exact induced_unit X hz

omit [Nonempty A] [Nonempty B] [DecidableEq B] [DecidableEq A] in
lemma channel_sub (X Y : Mat (B × A)) (Z : Mat (A × R)) :
    channel (Y - X) Z = channel Y Z - channel X Z := by
  ext i j
  simp [channel,sub_mul,Finset.sum_sub_distrib,mul_sub]

theorem half_diamond (hp : Device P) (hq : Device Q) :
    IsGreatest {z : ℝ | ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R)
      (Z : Mat (A × R)), traceNorm Z ≤ 1 ∧
      traceNorm (channel Q Z - channel P Z) / 2 = z}
      (tAll (space B A) 1 P Q) := by
  have hx := device.mpr hp
  have hy := device.mpr hq
  have h := all_refs (hy.1.isHermitian.sub hx.1.isHermitian)
  rw [(single_identity (proper B A) hx hy).1]
  constructor
  · obtain ⟨R,hr,dr,Z,hz,he⟩ := h.1
    exact ⟨R,hr,dr,Z,hz,by rw [← channel_sub,he]⟩
  · rintro _ ⟨R,hr,dr,Z,hz,rfl⟩
    rw [← channel_sub]
    exact div_le_div_of_nonneg_right (h.2 ⟨R,hr,dr,Z,hz,rfl⟩) (by norm_num)

end Diamond
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
