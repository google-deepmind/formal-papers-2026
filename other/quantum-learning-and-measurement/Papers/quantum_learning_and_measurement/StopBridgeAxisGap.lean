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

public import Papers.quantum_learning_and_measurement.StopBridgeAxisVariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

namespace Quadratures
variable {n m : ℕ}

open Filter Topology

theorem penalty (n : ℕ) (hm : 0 < m) :
    optimum n m / indiv m = 2 - 2/((n:ℝ)+1) := by
  unfold optimum indiv
  field_simp
  ring

theorem penalty_limit (hm : 0 < m) :
    Tendsto (fun n : ℕ => optimum n m / indiv m) atTop (𝓝 2) := by
  have hd : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₂ : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hh := h₂.sub (h₂.div_atTop hd)
  simp only [penalty _ hm]
  simpa only [sub_zero] using hh

theorem impossible (hn : 1 < n) (hm : 0 < m) (μ : Axes n → ℝ) :
    ¬JointReports m (U n) μ 1 (indiv m • (1 : Matrix (Axes n) (Axes n) ℝ)) := by
  intro hp
  obtain ⟨i,hi⟩ := lower_joint (by omega) hm hp
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] at hi
  have hh : optimum n m / indiv m ≤ 1 := by
    rw [div_le_iff₀ (show 0 < indiv m by unfold indiv; positivity),one_mul]
    exact hi
  rw [penalty _ hm] at hh
  have ha : 1 < (n : ℝ) := by exact_mod_cast hn
  have hb : 2 / ((n:ℝ)+1) < 1 := by
    rw [div_lt_one (by positivity : 0 < (n:ℝ) + 1)]
    linarith
  linarith

end Quadratures
end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
