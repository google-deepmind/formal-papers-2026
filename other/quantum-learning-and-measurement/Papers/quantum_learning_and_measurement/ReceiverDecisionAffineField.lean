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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriven
public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Checking the affine hypothesis from a common Hamiltonian and the separation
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

lemma Geometry.mid_price (E Y : ℂ) (i : Ω) :
    g.price (E+Y) i + g.price (E-Y) i = g.price E i + g.price E i := by
  simp only [Geometry.price,energy,quadrupole,projection,mul_add,mul_sub,Complex.add_re,
    Complex.sub_re,Complex.ofReal_add,Complex.ofReal_sub]
  ring

lemma Geometry.mid_observable (E Y : ℂ) (v : Lp H 2 ν) :
    g.observable (E+Y) v + g.observable (E-Y) v =
      g.observable E v + g.observable E v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (g.act (E+Y) v) (g.act (E-Y) v),
    Lp.coeFn_add (g.act E v) (g.act E v),g.act_apply (E+Y) v,g.act_apply (E-Y) v,
    g.act_apply E v] with i ha hb hp hm hz
  apply ha.trans
  refine Eq.trans ?_ hb.symm
  rw [Pi.add_apply,Pi.add_apply,hp,hm,hz,← add_smul,← add_smul,g.mid_price]

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem Geometry.affine (E : A →ₗ[ℝ] ℂ) {T hbar : ℝ} (ht : 0 ≤ T) (hp : 0 < hbar)
    (C : ℝ → Lp H 2 ν →ₗ[ℂ] Lp H 2 ν) (hc : ∀ t ∈ Icc 0 T, (C t).IsSymmetric)
    (ψ : A → ℝ → Lp H 2 ν)
    (hψ : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (ψ x)
      (velocity (g.generator hbar (C t) (E x)) (ψ x t)) t) :
    AffineDrive (g.pulse E ht hp C hc ψ hψ) := by
  constructor
  · intro x h t v
    simp only [Geometry.pulse,Geometry.generator,map_add,map_sub,LinearMap.add_apply,
      LinearMap.smul_apply]
    rw [add_add_add_comm,← smul_add,g.mid_observable,smul_add,add_add_add_comm]
  · intro t x h a b
    simp only [Geometry.pulse,map_add,map_smul,add_sub_add_left_eq_sub,add_sub_cancel_left,
      ← sub_smul,norm_smul,Real.norm_eq_abs]
    ring
  intro x y t _
  have h := g.mass_nonneg
  simp only [Geometry.pulse]
  positivity

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
