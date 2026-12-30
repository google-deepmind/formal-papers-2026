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

public import Papers.quantum_learning_and_measurement.CombFactorKet
public import Papers.quantum_learning_and_measurement.CombFactorCayley
public import Papers.quantum_learning_and_measurement.PulseRank

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compilation of one matrix gate to rank-one pulse directions

The linear isometry and pulse list are fixed for all inputs and all
frequencies. Summing the column energies charges a retained tester register
without imposing any choice of basis on the tester.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace

variable {A B E : Type} [Fintype A] [Fintype B]

variable {κ : ℝ} {U : ℂ → Matrix B A ℂ}

theorem pulse_coordinate (κ x : ℝ) : cayley κ x = Pulse.cayley κ x := by
  rw [cayley, Pulse.cayley, Pulse.phase, mul_comm (κ : ℂ)]

/-- Fields of `PulseGate` for compilation of one matrix gate to rank-one pulse directions: `free`,
`pulses`. -/
structure PulseGate (A B : Type) [Fintype A] [Fintype B] where
  /-- `PulseGate.free` has type `Ket A →ₗᵢ[ℂ] Ket B`. -/
  free : Ket A →ₗᵢ[ℂ] Ket B
  /-- `PulseGate.pulses` has type `Pulse.SimpleTrain (Ket B)`. -/
  pulses : Pulse.SimpleTrain (Ket B)

/-- `PulseGate.ideal` is given by `Pulse.run (Pulse.expand p.pulses) x (p.free v)`. -/
def PulseGate.ideal (p : PulseGate A B) (x : ℝ) (v : Ket A) : Ket B :=
  Pulse.run (Pulse.expand p.pulses) x (p.free v)

/-- `PulseGate.energy` is given by `Pulse.energy (Pulse.expand p.pulses) (p.free v)`. -/
def PulseGate.energy (p : PulseGate A B) (v : Ket A) : ℝ :=
  Pulse.energy (Pulse.expand p.pulses) (p.free v)

/-- Fields of `PulseGate.Implements` for compilation of one matrix gate to rank-one pulse
directions: `reference`, `response`, `cost`. -/
structure PulseGate.Implements (p : PulseGate A B) (κ : ℝ) (U : ℂ → Matrix B A ℂ) : Prop where
  /-- `PulseGate.Implements.reference` has type `∀ v, p.free v = act (U 1) v`. -/
  reference : ∀ v, p.free v = act (U 1) v
  /-- `PulseGate.Implements.response` has type `∀ x v, p.ideal x v = act (U (cayley κ x)) v`. -/
  response : ∀ x v, p.ideal x v = act (U (cayley κ x)) v
  /-- `PulseGate.Implements.cost` has type `∀ v, p.energy v = 2 * κ * (⟪act (U 1) v, act (slope
  U) v⟫_ℂ).re`. -/
  cost : ∀ v, p.energy v = 2 * κ * (⟪act (U 1) v, act (slope U) v⟫_ℂ).re

theorem PulseGate.Implements.charge [Fintype E] {p : PulseGate A B}
    (h : p.Implements κ U) (ξ : Matrix A E ℂ) :
    ∑ e, p.energy (ketColumn ξ e) = gateCost κ U ξ := by
  rw [gateCost_sum]
  exact sum_congr rfl (fun _ _ => h.cost _)

theorem compile_gate [DecidableEq A] (hk : 0 < κ)
    (hr : ∀ i j, DiskRational (fun z => U z i j))
    (hi : ∀ z : ℂ, ‖z‖ = 1 → Isometric (U z)) :
    ∃ p : PulseGate A B, p.Implements κ U := by
  obtain ⟨n, Q, P, hdeg, hp, hq, he⟩ := common_denominator hr
  let V := fun z v => act (value P z) v
  have hact (z : ℂ) (hz : Q.eval z ≠ 0) (v : Ket A) :
      (Q.eval z)⁻¹ • V z v = act (U z) v := by rw [he z hz, act_smul]
  have hgram (z : ℂ) (hz : ‖z‖ = 1) (v w : Ket A) :
      ⟪(Q.eval z)⁻¹ • V z v, (Q.eval z)⁻¹ • V z w⟫_ℂ = ⟪v,w⟫_ℂ := by
    rw [hact z (hq z hz.le), hact z (hq z hz.le)]
    exact act_isometric (hi z hz) _ _
  obtain ⟨L, t, _, hl, ht, hc⟩ :=
    Pulse.factor_disk hk Q V hdeg hq (fun v => act_polynomial P hp v) hgram
  obtain ⟨l, hl', he'⟩ := Pulse.simple_train t
  have h1 := hq 1 (by simp)
  have href (v : Ket A) : L v = act (U 1) v := (hl v).trans (hact 1 h1 v)
  refine ⟨⟨L,l⟩, href, ?_, ?_⟩
  · intro x v
    have hx := hq _ (cayley_norm hk x).le
    change Pulse.run (Pulse.expand l) x (L v) = _
    rw [hl', ← Pulse.diskRun_cayley hk, ← pulse_coordinate, ← ht _ hx, hact _ hx]
  · intro v
    have hs : HasSlope U (slope U) :=
      fun i j => ((hr i j).analytic (z := 1) (by simp)).differentiableAt.hasDerivAt
    have hh : (fun z => (Q.eval z)⁻¹ • V z v) =ᶠ[𝓝 1] fun z => act (U z) v := by
      filter_upwards [Q.continuous.continuousAt.eventually_ne h1] with z hz
      exact hact z hz v
    have hh' := hc v
    rw [hh.deriv_eq, (act_slope hs v).deriv, href] at hh'
    change Pulse.energy (Pulse.expand l) (L v) = _
    rw [he', href]
    simpa using congrArg Complex.re hh'

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
