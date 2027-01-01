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

public import Papers.quantum_learning_and_measurement.LearnBridgeModeUniform

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical finite representatives of tapered spectra
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
variable {X : Type*} {P : X → Spectrum ι M} {a b d ε : ℝ}

open Spectrum
variable {p : ℕ} {U V : Spectrum ι M}

open QuantumLearning.Stationary.Dual Calibration

/-- `ModeCovered` is given by `∀ ε : ℝ, 0 < ε → ∃ S : Finset X, ∀ x, ∃ y ∈ S, (P x).Close (P y) p
ε`. -/
def ModeCovered (P : X → Spectrum ι M) (p : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset X, ∀ x, ∃ y ∈ S, (P x).Close (P y) p ε

/-- `table` is given by `(P x).mode v.1 v.2.1 v.2.2.val`. -/
def table (P : X → Spectrum ι M) (S : Finset ℤ) (x : X) (v : ι × ι × S) :=
  (P x).mode v.1 v.2.1 v.2.2.val

theorem table_covered (P : X → Spectrum ι M) (S : Finset ℤ) :
    Covered (fun x y => dist (table P S x) (table P S y)) := by
  apply (covered_iff_totallyBounded _).mpr
  refine (isCompact_closedBall (0 : ι × ι × S → ℂ) M).totallyBounded.subset ?_
  rintro _ ⟨x,rfl⟩
  rw [Metric.mem_closedBall,dist_pi_le_iff (P x).nonneg]
  intro v
  rw [Pi.zero_apply,dist_zero_right]
  exact ((P x).mode_le _ _ _).trans ((P x).power_bound _)

theorem PowerTail.covered (h : PowerTail P) (hp : 2 ≤ p) : ModeCovered P p := by
  intro ε he
  obtain ⟨S,a,ha,h⟩ := h.uniform hp he
  obtain ⟨T,hT⟩ := table_covered P S _ ha
  refine ⟨T,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hT x
  refine ⟨y,hy,h _ _ ?_⟩
  intro i j n hn
  rw [← dist_eq_norm]
  exact (dist_pi_le_iff ha.le).mp hxy (i,j,⟨n,hn⟩)

theorem Spectrum.Close.single (h : U.Close V p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (i j : ι) (n : ℤ) : ‖U.mode i j n - V.mode i j n‖ ≤ d := by
  have hh := h i j {n}
  rw [sum_singleton] at hh
  exact le_of_pow_le_pow_left₀ (by omega : p ≠ 0) hd hh

theorem Spectrum.Close.power (h : U.Close V p d) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (n : ℤ) : U.power n ≤ V.power n + Fintype.card ι * d := by
  have hh : ‖(U.power n:ℂ) - V.power n‖ ≤ Fintype.card ι * d := by
    rw [← U.mode_trace,← V.mode_trace,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h.single hp hd i i n).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  linarith [le_abs_self (U.power n - V.power n)]


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
