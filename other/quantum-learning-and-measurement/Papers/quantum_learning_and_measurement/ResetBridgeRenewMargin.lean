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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewBroad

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

lemma price_ge (m b : ℕ) (L : Set (List ℕ)) : (m:ℝ) ≤ price m b L :=
  le_add_of_nonneg_right (div_nonneg (F_nonneg _ _) (Nat.cast_nonneg _))

lemma price_short (hm : m ≤ b) (hb : 0 < b) (L : Set (List ℕ)) :
    price m b L ≤ 2 * (m:ℝ) := by
  have hh : F m L / b ≤ m := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < b)]
    refine (F_bound _ _).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg _)
  unfold price
  linarith only [hh]

lemma zero_use (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hs : Schedules 0 L) : dstop V L X Y = 0 := by
  have hh := segment hv hx hy hs (by decide : 0 < 1)
  exact le_antisymm (by simpa [price,F_zero] using hh) (dstop_range hx hy _).1

/-- `allStops` is given by `∀ (m : ℕ) (L : Set (List ℕ)), Schedules m L → dstop V L X Y ≤ min 1
(margin (dim V) N ξ (12 * price m R L))`. -/
def allStops (V : Submodule ℝ (Mat A)) (N R : ℕ) (ξ : ℝ) (X Y : Mat A) : Prop :=
  ∀ (m : ℕ) (L : Set (List ℕ)), Schedules m L →
    dstop V L X Y ≤ min 1 (margin (dim V) N ξ (12 * price m R L))

omit [Nonempty A] in
lemma stop_constant (hd : dim V = 0) (hx : proc V X) (hy : proc V Y) (N R : ℕ) (ξ : ℝ) :
    allStops V N R ξ X Y := by
  have he := constant hd hx hy
  subst Y
  intro m L _
  have hn := le_min zero_le_one (margin_nonneg (dim V) N ξ (12 * price m R L))
  apply Real.sSup_le _ hn
  rintro _ ⟨_,_,_,_,_,_,rfl⟩
  simpa using hn

theorem stop_trivial (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hξ : 0 < ξ) (hu : 1 / 64 < Fit.scale (dim V) N ξ) (R : ℕ) :
    allStops V N R ξ X Y := by
  intro m L hs
  refine le_min (dstop_range hx hy L).2 ?_
  rcases Nat.eq_zero_or_pos m with h|h
  · subst m
    rw [zero_use hv hx hy hs]
    exact margin_nonneg _ _ _ _
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h
  have hp := price_ge m R L
  have ht := mul_le_mul_of_nonneg_left hu.le (price_nonneg m R L)
  exact (dstop_range hx hy _).2.trans (margin_large hξ
    (mul_nonneg (by norm_num) (price_nonneg _ _ _)) (by linarith only [hp,ht,hm]))

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
