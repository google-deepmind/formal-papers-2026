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

public import Papers.quantum_learning_and_measurement.StopBridgeArcJoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}


namespace Arc
variable {u v s α k : ℝ}
open Polynomial
variable {P : Polynomial ℂ}
variable {i j : ℕ} {ρ : ℝ}
variable {B : Bool → Mat (Slots n D)}

theorem query_pos (h : confidence B ε η) (hd : 2 ≤ Fintype.card D) (he : ε ≤ 1)
    (ha : η < law B 1 true) : 0 < n := by
  by_contra! hn
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  have hz : 2*ε ≤ ‖(-1:ℂ) - 1‖ := by
    rw [show (-1:ℂ)-1 = -2 by ring,norm_neg,Complex.norm_ofNat]
    linarith
  have hh := h _ (shift_qualifies hd i (by simp) hz)
  have hn' := Nat.eq_zero_of_le_zero hn
  subst n
  have hc (V : Mat D) : copies 0 (choiOp V) = copies 0 (choiOp (1:Mat D)) := by
    ext
    simp [copies,tensor]
  rw [law,hc] at hh
  exact ha.not_ge hh

theorem perfect (ht : JointTester B) (hc : confidence B ε η) (hn : law B 1 true = 1)
    (hd : 2 ≤ Fintype.card D) (he : 1 / 2 < ε) (he' : ε < 1) (hp : 0 < η) :
    log (1/η) ≤ 60 * rate ε * n := by
  have hh := budget ht (hc.perfect ht hn) hd he he' (sqrt_pos_of_pos hp)
  rw [one_div,log_inv,log_sqrt hp.le] at hh
  rw [one_div,log_inv]
  linarith only [hh]

theorem bilateral (ht : JointTester B) (hc : confidence B ε η) (hn : 1 - η ≤ law B 1 true)
    (hd : 2 ≤ Fintype.card D) (he : 1 / 2 < ε) (he' : ε < 1)
    (hp : 0 < η) (hp' : η ≤ 1 / 3) :
    log (1/η) ≤ 960 * rate ε * n := by
  have hs := normalized ht 1 (by simp)
  rw [Fintype.sum_bool] at hs
  have hh := budget ht (hc.two ht hp (by linarith) (by linarith)) hd he he'
    (radius_pos hp (by linarith))
  linarith only [hh,radius_log hp hp']

theorem special (ht : JointTester B) (hc : confidence B ε η) (hn : errors (law B 1 true) η)
    (hd : 2 ≤ Fintype.card D) (he : 1 / 2 < ε) (he' : ε ≤ 1) :
    cost ε η ≤ 961 * n := by
  have hn' := query_pos hc hd he' (by linarith [hn.gap])
  have hu : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  rcases he'.eq_or_lt with rfl | hh
  · rw [endpoint]
    linarith
  have h0 : 0 < rate ε := by linarith [floor he hh]
  have hr : log (1/η) ≤ 960 * rate ε * n := by
    rcases hn with ⟨ha,hp,_⟩ | ⟨ha,hp,hp'⟩
    · linarith [perfect ht hc ha hd he hh hp,show 0 ≤ rate ε * n by positivity]
    · exact bilateral ht hc ha hd he hh hp hp'
  have hm : log (1/η) / rate ε ≤ 960 * n := by
    rw [div_le_iff₀ h0]
    linarith only [hr]
  rw [cost]
  linarith

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
