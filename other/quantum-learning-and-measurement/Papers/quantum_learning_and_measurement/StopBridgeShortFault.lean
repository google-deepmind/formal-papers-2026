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

public import Papers.quantum_learning_and_measurement.StopBridgeShortJoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

variable {L : Mat D → ℝ≥0∞} {k c ε η ρ : ℝ}

variable {B : Bool → Mat (Slots n D)} {P Q : Bool → ℝ}

namespace Short
variable {K : Bool → Matrix I (Slots n D) ℂ}

/-- `quadratic` is given by `((n:ℝ) * ε)^2 / d`. -/
def quadratic (d n : ℕ) (ε : ℝ) := ((n:ℝ) * ε)^2 / d
/-- `linear` is given by `(n:ℝ) * ε / d`. -/
def linear (d n : ℕ) (ε : ℝ) := (n:ℝ) * ε / d
/-- `scale` is given by `min (linear d n ε) (quadratic d n ε)`. -/
def scale (d n : ℕ) (ε : ℝ) := min (linear d n ε) (quadratic d n ε)

theorem boundary (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z-1‖ = 2*ε := by
  refine ⟨circle (2 * arcsin ε),circle_norm _,?_⟩
  rw [chord ⟨by linarith [arcsin_pos.mpr he],by linarith [arcsin_le_pi_div_two ε,pi_pos]⟩,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sin_arcsin (by linarith) he']

theorem short_fault (ht : JointTester B) (hn : law B 1 true = 1)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ i : D, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z-1‖ = 2*ε ∧ qualifies ε (gate (shift i) z) ∧
      law B (gate (shift i) z) false ≤ 4 * quadratic (Fintype.card D) n ε := by
  obtain ⟨z,hz,hs⟩ := boundary he he'
  have hp : (0:ℝ) < Fintype.card D := Nat.cast_pos.mpr (by omega)
  have hh : ∑ i, law B (gate (shift i) z) false ≤
      ∑ _i : D, 4 * quadratic (Fintype.card D) n ε := by
    refine (reject ht hn hz).trans_eq ?_
    rw [hs,sum_const,card_univ,nsmul_eq_mul,quadratic]
    field_simp
    ring
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le
    (show (univ : Finset D).Nonempty by rw [← card_pos,card_univ];omega) hh
  exact ⟨i,z,hz,hs,shift_qualifies hd i hz hs.ge,hi⟩

theorem miss (hc : confidence B ε η) (ht : JointTester B) (hn : law B 1 true = 1)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1) :
    1-η ≤ 4 * quadratic (Fintype.card D) n ε := by
  obtain ⟨i,z,_,_,hv,hh⟩ := short_fault ht hn hd he he'
  have h := normalized ht _ hv.1
  rw [Fintype.sum_bool] at h
  linarith only [hc _ hv,hh,h]

theorem log_miss (he : 0 < η) (hp : 0 ≤ a) (hm : 1 - η ≤ 4 * a) (ha : 4 * a ≤ 1 / 2) :
    log (1/η) ≤ 8*a := by
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ he]
  nlinarith only [hm,mul_nonneg hp (show 0 ≤ η-1/2 by linarith)]

end Short
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
