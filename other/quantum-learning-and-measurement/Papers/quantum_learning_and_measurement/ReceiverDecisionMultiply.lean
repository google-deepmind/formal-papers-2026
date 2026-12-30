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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionConfiguration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Symmetric multiplication by the tidal interaction on square-integrable states
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

open MeasureTheory
open scoped InnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (g : Geometry ν)

/-- `Geometry.observable` has type `Lp H 2 ν →ₗ[ℂ] Lp H 2 ν` in symmetric multiplication by the
tidal interaction on square-integrable states. -/
def Geometry.observable (E : ℂ) : Lp H 2 ν →ₗ[ℂ] Lp H 2 ν where
  toFun := g.act E
  map_add' u v := by
    apply Lp.ext
    filter_upwards [g.act_apply E (u+v),Lp.coeFn_add u v,
      Lp.coeFn_add (g.act E u) (g.act E v),g.act_apply E u,g.act_apply E v]
      with i ha hb hc hd he
    rw [ha,hb,hc,Pi.add_apply,Pi.add_apply,hd,he,smul_add]
  map_smul' c v := by
    apply Lp.ext
    change g.act E (c • v) =ᵐ[ν] ⇑(c • g.act E v)
    filter_upwards [g.act_apply E (c • v),Lp.coeFn_smul c v,
      Lp.coeFn_smul c (g.act E v),g.act_apply E v] with i ha hb hc hd
    rw [ha,hb,hc,Pi.smul_apply,Pi.smul_apply,hd,smul_comm]

theorem Geometry.symmetric (E : ℂ) :
    (g.observable (H:=H) E).IsSymmetric := by
  intro u v
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [g.act_apply E u,g.act_apply E v] with i hu hv
  change ⟪g.act E u i,v i⟫_ℂ = ⟪u i,g.act E v i⟫_ℂ
  rw [hu,hv,inner_smul_left,inner_smul_right,Geometry.price,Complex.conj_ofReal]

theorem Geometry.bounded (E : ℂ) (v : Lp H 2 ν) :
    ‖g.observable E v‖ ≤ g.scale E * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [g.act_apply E v,g.scalar_bound E] with i ha hb
  change ‖g.act E v i‖ ≤ _
  rw [ha,norm_smul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
