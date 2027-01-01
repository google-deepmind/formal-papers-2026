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

public import Papers.quantum_learning_and_measurement.StopBridgeTwoAxes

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

variable {ρ : Mat (Modes n)} {V : Matrix (Axes n) (Axes n) ℝ}
  {L : Matrix (Axes n) (Option (Axes n)) ℂ}

theorem lower (hn : 0 < n) (hm : 0 < m) (hf : Feasible m (A n) 1 V ρ L) :
    ∃ i, optimum n m ≤ V i i := by
  obtain ⟨B,z,hb,hz,hl⟩ := hf.pure_vectors
  have hd (a) : ‖z a‖^2 = V a a := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),hz]
    rfl
  obtain ⟨j,hj⟩ := rare B (pureVec_unit hb hf.rho_trace) hn
  have ha (a) : (⟪z a,pureKet B (A n (some a))⟫_ℂ).re = 1 / (2*m:ℝ) := by
    rw [hl,eq_div_iff (by positivity : (2:ℝ)*m ≠ 0),mul_comm,hf.gain,Matrix.one_apply_eq]
  have hx := ha (first j)
  have hy := ha (second j)
  rw [first_state] at hx
  rw [second_state] at hy
  have h := joint_bound (z (first j)) (z (second j)) (pureKet B (rise j))
    (pureKet B (fall j)) (by rw [hz,Complex.ofReal_im])
  rw [hx,hy,show 1/(2*m:ℝ)+1/(2*m:ℝ)=1/(m:ℝ) by field_simp; norm_num] at h
  have hu := aggregate hm hj (add_nonneg (sq_nonneg _) (sq_nonneg _)) h
  rw [hd,hd] at hu
  rcases le_max_iff.mp hu with hu|hu
  · exact ⟨_,hu⟩
  · exact ⟨_,hu⟩

theorem lower_joint (hn : 0 < n) (hm : 0 < m) {μ : Axes n → ℝ}
    (hp : JointReports m (U n) μ 1 V) : ∃ i, optimum n m ≤ V i i := by
  obtain ⟨_,_,hf⟩ := (jointReports_iff_feasible hm (sensor n)).mp hp
  exact lower hn hm hf

end Quadratures
end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
