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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionAngle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two distributions of a sensor on any pair of inputs
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


open InnerProductGeometry
variable {A E : Type*} [Fintype A]

/-- `Law` is given by `(∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1`. -/
def Law (p : A → ℝ) := (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1
/-- Abbreviation for `(A → ℝ) × (A → ℝ)`. -/
abbrev Pair (A : Type*) := (A → ℝ) × (A → ℝ)
/-- `Valid` is given by `Law p.1 ∧ Law p.2`. -/
def Valid (p : Pair A) := Law p.1 ∧ Law p.2
/-- `affinity` is given by `∑ k, Real.sqrt (p k) * Real.sqrt (q k)`. -/
def affinity (p q : A → ℝ) := ∑ k, Real.sqrt (p k) * Real.sqrt (q k)
/-- `root` is given by `WithLp.toLp 2 (fun k => Real.sqrt (p k))`. -/
def root (p : A → ℝ) : EuclideanSpace ℝ A := WithLp.toLp 2 (fun k => Real.sqrt (p k))
/-- `clip` is given by `min d (π/2)`. -/
def clip (d : ℝ) := min d (π/2)

variable {p q : A → ℝ}

theorem Law.le_one (h : Law p) (k : A) : p k ≤ 1 := by
  exact (Finset.single_le_sum (f:=p) (fun i _ => h.1 i) (Finset.mem_univ k)).trans_eq h.2

theorem Law.unit (h : Law p) : ‖root p‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [root,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (h.1 _),h.2,
    Real.sqrt_one]

theorem affinity_inner (p q : A → ℝ) :
    affinity p q = ⟪root p,root q⟫ := by
  rw [PiLp.inner_apply]
  simp only [affinity,root,PiLp.toLp_apply,RCLike.inner_apply,conj_trivial,mul_comm]

theorem affinity_le (hp : Law p) (hq : Law q) : affinity p q ≤ 1 := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hp.1 hq.1
  simpa only [affinity,hp.2,hq.2,Real.sqrt_one,one_mul] using h

theorem affinity_nonneg (p q : A → ℝ) : 0 ≤ affinity p q :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fields of `Sensor` for the two distributions of a sensor on any pair of inputs: `law`,
`normalized`, `chord`. -/
structure Sensor (E A : Type*) [NormedAddCommGroup E] [Fintype A] where
  /-- `Sensor.law` has type `E → A → ℝ`. -/
  law : E → A → ℝ
  /-- `Sensor.normalized` has type `∀ x, Law (law x)`. -/
  normalized : ∀ x, Law (law x)
  /-- `Sensor.chord` has type `∀ x y, ‖root (law x) - root (law y)‖ ≤ ‖x-y‖`. -/
  chord : ∀ x y, ‖root (law x) - root (law y)‖ ≤ ‖x-y‖

theorem affinity_bound (R : Sensor E A) (x y : E) :
    Real.cos (clip ‖x-y‖) ≤ affinity (R.law x) (R.law y) := by
  have h : UnitResponse (fun x => root (R.law x)) := ⟨fun x => (R.normalized x).unit,R.chord⟩
  rcases le_total ‖x-y‖ (π/2) with ha|ha
  · rw [clip,min_eq_left ha,affinity_inner]
    have ht := Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _)
      (ha.trans (by linarith [Real.pi_pos])) (angle_bound h x y)
    simpa only [cos_angle,(R.normalized x).unit,(R.normalized y).unit,one_mul,div_one] using ht
  · rw [clip,min_eq_right ha,Real.cos_pi_div_two]
    exact affinity_nonneg _ _

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
