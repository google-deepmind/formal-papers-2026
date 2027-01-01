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

public import Papers.quantum_learning_and_measurement.ReceiverSkyProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# At positive masses the limit equals the ordinary Fisher information
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

variable {A : Type*} [Fintype A]

/-- `fisher` is given by `∑ i, (deriv (fun x => p x i) φ)^2 / p φ i`. -/
def fisher (p : ℝ → A → ℝ) (φ : ℝ) :=
  ∑ i, (deriv (fun x => p x i) φ)^2 / p φ i

lemma one_mass {f : ℝ → ℝ} {φ : ℝ} (h : DifferentiableAt ℝ f φ) (h0 : 0 < f φ) :
    Tendsto (fun t => 4*(Real.sqrt (f (φ+t))-Real.sqrt (f φ))^2 / t^2)
      (𝓝[≠] 0) (𝓝 ((deriv f φ)^2 / f φ)) := by
  have g := ((hasDerivAt_iff_tendsto_slope_zero.mp (h.hasDerivAt.sqrt h0.ne')).pow 2).const_mul
      (4:ℝ)
  rw [show 4*(deriv f φ/(2*Real.sqrt (f φ)))^2 = (deriv f φ)^2 / f φ by
    rw [div_pow,mul_pow,Real.sq_sqrt h0.le]; ring] at g
  refine g.congr' (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul,div_eq_mul_inv,← inv_pow]
  ring

theorem ordinary {p : ℝ → A → ℝ} {φ : ℝ}
    (hd : ∀ i, DifferentiableAt ℝ (fun x => p x i) φ) (hp : ∀ i, 0 < p φ i) :
    Info p φ (fisher p φ) := by
  let s (i : A) (t : ℝ) :=
    4*(Real.sqrt (p (φ+t) i)-Real.sqrt (p φ i))^2 / t^2
  let b (i : A) := (deriv (fun x => p x i) φ)^2 / p φ i
  have t : ∀ i ∈ Finset.univ, Tendsto (s i) (𝓝[≠] 0) (𝓝 (b i)) :=
    fun i _ => one_mass (f:=fun x => p x i) (hd i) (hp i)
  have g := tendsto_finsetSum Finset.univ t
  refine g.congr' (Eventually.of_forall fun x => ?_)
  change (∑ i, s i x) = 4*roots (p (φ+x)) (p φ)/x^2
  rw [roots,Finset.mul_sum,Finset.sum_div]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
