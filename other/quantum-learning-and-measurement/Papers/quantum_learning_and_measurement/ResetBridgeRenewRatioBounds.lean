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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewStock

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}
open Prices Declared
variable {u : Prices.Tree} {a : Choices} {c : ℕ → Prices.Tree} {q : ℕ → ℝ}
  {p : Fin m → ℝ} {B : Multiset ℕ}

theorem gain_upper (hl : Schedules m L) (hm : 0 < m) (hr : 0 < R) :
    price m R L / declaredPrice m R L ≤ F m L / greatest L := by
  have hg : 0 < greatest L := (Nat.cast_pos.mpr hm).trans_le (greatest_range hl).1
  rw [gain_price hl hm hr]
  conv_rhs =>
    rw [show F m L / greatest L = 1 + (F m L - greatest L)/greatest L by field_simp;ring]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sub_nonneg.mpr (greatest_range hl).2)
    hg (le_add_of_nonneg_left (by positivity)))

theorem gain_lower (hl : Schedules m L) (hm : 0 < m) :
    (F m L / greatest L) / 2 ≤ price m 1 L / declaredPrice m 1 L := by
  have hg : 0 < greatest L := (Nat.cast_pos.mpr hm).trans_le (greatest_range hl).1
  rw [price,declaredPrice,Nat.cast_one,div_one,div_one,div_div]
  refine (div_le_div_of_nonneg_left (F_nonneg m L) (by positivity : 0 < (m:ℝ)+greatest L)
    ?_).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
  linarith only [(greatest_range hl).1]

theorem stock_ratio (hm : 2 ≤ m) :
    Real.log m / 8 - 15/4 ≤ price m 1 (permutations (sharpStock m)) /
      declaredPrice m 1 (permutations (sharpStock m)) ∧
    ∀ R, 0 < R → price m R (permutations (sharpStock m)) /
      declaredPrice m R (permutations (sharpStock m)) ≤ Real.log m/4 + 15/2 := by
  have hl := legal_stock (sharp_positive hm) (sharp_sum m)
  have hh : 0 < m := by omega
  constructor
  · linarith only [stock_phase hm,gain_lower hl hh]
  intro R hr
  linarith only [gain_upper hl hh hr,(abs_le.mp (stock_sharp hm)).2]

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
