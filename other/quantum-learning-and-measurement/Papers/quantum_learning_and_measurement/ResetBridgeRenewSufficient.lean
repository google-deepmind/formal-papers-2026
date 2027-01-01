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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewRequired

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

theorem funded (hv : traceless V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (he : 0 < ε)
    (hl : Schedules m L) (hu : Fit.enough (dim V) (ξ / 2) (12 * price m R L) ε ≤ N) :
    N ∈ labCosts V L R ε ξ := by
  obtain ⟨p,hp,h⟩ := simultaneous hv hn hr (half_pos hξ) (by linarith)
  refine ⟨p,hp,fun X hx => ?_⟩
  refine hp.improve hx ?_ ((h X hx).trans_eq (show 2*(ξ/2) = ξ by ring))
  intro W hW
  exact (hW.2 _ _ hl).trans ((min_le_right _ _).trans
    (margin_le hn he (mul_nonneg (by norm_num) (price_nonneg _ _ _)) hu))

theorem zero_cost (hv : traceless V) (hξ : 0 ≤ ξ) (he : 0 ≤ ε)
    (hl : Schedules 0 L) (R : ℕ) : 0 ∈ labCosts V L R ε ξ := by
  refine ⟨_,Lab.pure ⟨1,proc_one V⟩,fun X hx => ?_⟩
  have hh := (zero_use hv hx (proc_one V) hl).le.trans he
  simpa only [ret,miss,hh,↓reduceIte]

/-- `ceilingFactor` is given by `12 * upperFactor V ξ`. -/
def ceilingFactor (V : Submodule ℝ (Mat A)) (ξ : ℝ) := 12 * upperFactor V ξ

omit [Fintype A] [DecidableEq A] [Nonempty A] in
lemma ceiling_positive (V : Submodule ℝ (Mat A)) (ξ : ℝ) : 0 < ceilingFactor V ξ :=
  mul_pos (by norm_num) (upper_positive V ξ)

omit [Fintype A] [DecidableEq A] [Nonempty A] in
lemma paid (V : Submodule ℝ (Mat A)) (ξ : ℝ) (he : 0 < ε) (hs : ε ≤ 1) (hw : 1 ≤ w) :
    ((Fit.enough (dim V) (ξ/2) (12*w) ε + 1 : ℕ) : ℝ) ≤ ceilingFactor V ξ * w / ε^2 :=
  (rounded he hs (show 1 ≤ 12*w by linarith)).trans_eq (by unfold ceilingFactor upperFactor;ring)

theorem affordable (hv : traceless V) (hr : 0 < R) (he : 0 < ε)
    (hs : ε ≤ 1) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hl : Schedules m L) :
    ∃ N ∈ labCosts V L R ε ξ, (N:ℝ) ≤ ceilingFactor V ξ * price m R L / ε^2 := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · subst m
    exact ⟨0,zero_cost hv hξ.le he.le hl R,by simp [price,F_zero]⟩
  have hw : 1 ≤ price m R L := (show (1:ℝ) ≤ m by exact_mod_cast hm).trans (price_ge _ _ _)
  exact ⟨_,funded hv (Nat.succ_pos _) hr hξ hξ' he hl (Nat.le_succ _),
    paid V ξ he hs hw⟩

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
