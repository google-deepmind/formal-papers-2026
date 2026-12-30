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

public import Papers.quantum_learning_and_measurement.LearnBridgeProcessDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Metric consequences for every intermediate policy class
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {U V W : Device.{u} a} {M : X → Device.{u} a}
open Device
variable {D : Device.{u} a → Device.{u} a → ℝ}

/-- Fields of `Operational` for metric consequences for every intermediate policy class: `symm`,
`triangle`, `lower`, `upper`. -/
structure Operational (T : ℝ) (D : Device.{u} a → Device.{u} a → ℝ) : Prop where
  /-- `Operational.symm` has type `∀ U V, D U V = D V U`. -/
  symm : ∀ U V, D U V = D V U
  /-- `Operational.triangle` has type `∀ U V W, D U W ≤ D U V + D V W`. -/
  triangle : ∀ U V W, D U W ≤ D U V + D V W
  /-- `Operational.lower` has type `∀ U V, bitDist T U V ≤ D U V`. -/
  lower : ∀ U V, bitDist T U V ≤ D U V
  /-- `Operational.upper` has type `∀ U V, D U V ≤ fullDist T U V`. -/
  upper : ∀ U V, D U V ≤ fullDist T U V

namespace Operational

theorem full (ha : 0 < a) (hT : 0 ≤ T) :
    Operational T (fullDist (a := a) T) :=
  ⟨full_symm T,full_triangle ha hT,bits_le ha hT,fun _ _ => le_rfl⟩

theorem bit (ha : 0 < a) (hT : 0 ≤ T) :
    Operational T (bitDist (a := a) T) :=
  ⟨bit_symm T,bit_triangle T,fun _ _ => le_rfl,bits_le ha hT⟩

theorem zero (h : Operational T D) (ha : 0 < a) (hT : 0 < T) :
    D U V = 0 ↔ bitDist T U V = 0 := by
  have hb : 0 ≤ bitDist T U V := oneBit_nonneg _ _ _
  exact ⟨fun hz => le_antisymm ((h.lower _ _).trans_eq hz) hb, fun hz =>
    le_antisymm ((h.upper _ _).trans_eq (finite_zero ha hT hz)) (hb.trans (h.lower _ _))⟩

theorem sharp (h : Operational T D) (ha : 0 < a) (hT : 0 ≤ T) (U V : Device.{u} a) :
    Truncation T U.bath V.bath (2*D U V) :=
  fun n => (mul_le_mul_of_nonneg_left (h.upper U V) zero_le_two).trans
    (dyson_sharp ha hT _ _ n)

theorem truncation (h : Operational T D) (ha : 0 < a) (hT : 0 ≤ T) (U V : Device.{u} a) :
    Truncation T U.bath V.bath (D U V) :=
  fun n => (h.upper U V).trans (dyson_truncation ha hT _ _ n)

theorem robust (h : Operational T D) (ha : 0 < a) (hT : 0 < T) {m : ℕ} (hm : 0 < m)
    (hd : D U V = 0) :
    D (U.averaged hT m) (V.averaged hT m) ≤ (6*a*T)^2 * Real.exp (6*a*T) / (2*m) ∧
      |D U (U.averaged hT m) - D V (V.averaged hT m)| ≤
        (6*a*T)^2 * Real.exp (6*a*T) / (2*m) := by
  let A := U.averaged hT m
  let B := V.averaged hT m
  have hb := representative_rate ha hT hm ((h.zero ha hT).mp hd) (h.sharp ha hT.le A B)
  refine ⟨hb,?_⟩
  have h₁ := h.triangle U V A
  have h₂ := h.triangle V B A
  have h₃ := h.triangle V U B
  have h₄ := h.triangle U A B
  rw [h.symm B A] at h₂
  rw [h.symm V U] at h₃
  rw [abs_le]
  constructor <;> linarith

theorem comparison (h : Operational T D) (ha : 0 < a) (hT : 0 ≤ T) (M : X → Device.{u} a) :
    Comparison T M (fun x y => D (M x) (M y)) :=
  ⟨fun B x y => (B.advantage (M x).bath (M y).bath).trans (h.lower _ _),
    fun x y => h.truncation ha hT (M x) (M y)⟩

end Operational


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
