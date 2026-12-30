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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewContrast

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}
variable {G Q : Gram} {ι : Type} [Fintype ι] {P : ι → Gram}
  {H : ι → Mat Bool} {u : ι → Mat A → ℝ} {r : Mat A → ℝ} {v : ℝ}

lemma separation (hl : Schedules m L) (hm : 0 < m)
    {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1 / 40) :
    ∃ γ : GatePair.Angle, γ.θ - (-γ.θ) = 40 * ε / √(F m L) ∧
      2*ε < min (γ.θ * √(F m L)) (1/2) / √73 := by
  have hf := F_one hl hm
  have hf' : 1 ≤ √(F m L) := Real.one_le_sqrt.mpr hf
  have ht : 0 < √(F m L) := by linarith
  let θ := 20 * ε / √(F m L)
  have hb : θ ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith only [hf',hs])
  refine ⟨⟨θ,by unfold θ; positivity,by linarith [Real.pi_gt_three]⟩,?_,?_⟩
  · change θ - -θ = _
    unfold θ
    ring
  have hθ : θ * √(F m L) = 20 * ε := div_mul_cancel₀ _ ht.ne'
  change 2*ε < min (θ * √(F m L)) (1/2) / √73
  rw [hθ,min_eq_left (by linarith),lt_div_iff₀ (by positivity)]
  have hr : √73 < 10 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 73),Real.sqrt_nonneg 73]
  linarith only [mul_lt_mul_of_pos_left hr he]

theorem separated (h : Rotor V M) (hl : Schedules m L) (hm : 0 < m)
    {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1 / 40) :
    ∃ (a b : ℝ) (r : Mat A → ℝ), b-a = 40 * ε / √(F m L) ∧ Classic V L r ∧
      2*ε < r (M b) - r (M a) := by
  obtain ⟨γ,hγ,ht⟩ := separation hl hm he hs
  obtain ⟨r,hr,hb⟩ := contrast h hl γ
  exact ⟨-γ.θ,γ.θ,r,hγ,hr,ht.trans_le hb⟩

theorem separated_downstream (h : Rotor V M) (hl : Schedules m L) (hm : 0 < m)
    {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1 / 40) :
    ∃ a b : ℝ, b-a = 40 * ε / √(F m L) ∧ 2*ε < dstop V L (M a) (M b) := by
  obtain ⟨a,b,r,ht,hr,hb⟩ := separated h hl hm he hs
  exact ⟨a,b,ht,hb.trans_le ((le_abs_self _).trans (hr.bound (h.physical _) (h.physical _)))⟩

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
