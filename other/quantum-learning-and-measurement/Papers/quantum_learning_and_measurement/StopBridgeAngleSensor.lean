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

public import Papers.quantum_learning_and_measurement.StopBridgeBorel

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}


open Real

theorem gate_add (x y : ℝ) : Repeat.gate.U (x+y) = Repeat.gate.U x * Repeat.gate.U y := by
  let e := ContinuousLinearMap.id ℝ ℝ
  change PhaseGate.evolution e (x+y) = PhaseGate.evolution e x * PhaseGate.evolution e y
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PhaseGate.evolution,PhaseGate.proj,map_add,Complex.exp_add,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.one_apply,Matrix.single_apply]

theorem gate_origin : Repeat.gate.U 0 = 1 := by
  change PhaseGate.evolution (ContinuousLinearMap.id ℝ ℝ) 0 = 1
  simp [PhaseGate.evolution]

theorem correction (a x : ℝ) : Repeat.gate.U (x-a) = Repeat.gate.U (-a) * Repeat.gate.U x := by
  rw [← gate_add,sub_eq_add_neg,add_comm]

theorem gate_periodic : Function.Periodic Repeat.gate.U (2*π) := by
  have he : PhaseGate.angle (ContinuousLinearMap.id ℝ ℝ) (2*π) =
      -(2 * (π : ℂ) * Complex.I) := by
    change -Complex.I * ↑(2*π : ℝ) = _
    push_cast
    ring
  have ht : Repeat.gate.U (2*π) = 1 := by
    change PhaseGate.evolution (ContinuousLinearMap.id ℝ ℝ) (2*π) = 1
    simp [PhaseGate.evolution,he,Complex.exp_neg,Complex.exp_two_pi_mul_I]
  intro x
  rw [gate_add,ht,mul_one]

/-- `around` in the companion construction. -/
def around (a : ℝ) : Gate ℝ where
  space := Repeat.gate.space
  finite := inferInstance
  dec := inferInstance
  inhabited := inferInstance
  U x := Repeat.gate.U (a+x)
  W := Repeat.gate.U a • Repeat.gate.W
  unitary x := Repeat.gate.unitary _
  tangent := by
    simp_rw [gate_add]
    exact Repeat.gate.tangent.const_mul _

theorem around_generator (a x : ℝ) : (around a).G x = Repeat.gate.G x := by
  change Complex.I • ((Repeat.gate.U (a+0))ᴴ * (Repeat.gate.U a * Repeat.gate.W x)) =
    Complex.I • ((Repeat.gate.U 0)ᴴ * Repeat.gate.W x)
  rw [add_zero,← Matrix.mul_assoc,Repeat.gate.unitary,gate_origin,conjTranspose_one]

lemma spread_eq [DecidableEq Ω] [Nonempty Ω] {A B : Mat Ω} (ha : A.IsHermitian)
    (hb : B.IsHermitian) (he : A = B) : Unitary.spread ha = Unitary.spread hb := by
  subst B
  rfl

theorem around_width (a x : ℝ) : (around a).width x = |x| := by
  rw [← Repeat.width]
  exact spread_eq ((around a).hermitian x) (Repeat.gate.hermitian x) (around_generator a x)

/-- `centered` is given by `⟨n,hn,G,fun _ => around a⟩`. -/
def centered (a : ℝ) (G : Grid n) (hn : 0 < n) : Block ℝ := ⟨n,hn,G,fun _ => around a⟩

theorem centered_total (a : ℝ) (G : Grid n) (hn : 0 < n) :
    (centered a G hn).total 1 = (Repeat.block G hn).total 1 := by
  funext i
  simp only [Block.total,cumulative,Block.speed,centered,Repeat.block,Repeat.width,around_width]

theorem centered_response (a : ℝ) (G : Grid n) (hn : 0 < n) (q : ℕ → ℝ) :
    StopHull.response n ((centered a G hn).total 1) q ^ 2 = G.J q := by
  rw [centered_total,Repeat.response]

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
