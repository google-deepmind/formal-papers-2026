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

public import Papers.quantum_learning_and_measurement.StopBridgeExpectedPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

variable {L : Mat D → ℝ≥0∞} {k c ε η ρ : ℝ}

variable {B : Bool → Mat (Slots n D)} {P Q : Bool → ℝ}

/-- `confidence` is given by `∀ V, qualifies ε V → law B V true ≤ η`. -/
def confidence (B : Bool → Mat (Slots n D)) (ε η : ℝ) :=
  ∀ V, qualifies ε V → law B V true ≤ η

/-- `radius` is given by `2 * √η * √(1-η)`. -/
def radius (η : ℝ) := 2 * √η * √(1-η)

theorem bernoulli_perfect (ht : P true = 1) (hf : P false = 0) (hq : Q true ≤ η) :
    affinity P Q ≤ √η := by
  simpa only [affinity,Fintype.sum_bool,ht,hf,sqrt_one,sqrt_zero,one_mul,zero_mul,add_zero]
    using sqrt_le_sqrt hq

theorem bernoulli_two (he : 0 < η) (he' : η ≤ 1 / 2) (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (hp' : ∑ i, P i = 1) (hq' : ∑ i, Q i = 1) (hi : P false ≤ η) (hj : Q true ≤ η) :
    affinity P Q ≤ radius η := by
  rw [Fintype.sum_bool] at hp' hq'
  have ha : 0 < 1-η := by linarith
  have hh {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      radius η * (√u * √v) ≤ η*u + (1-η)*v := by
    have h := sq_nonneg (√η * √u - √(1-η) * √v)
    rw [sub_sq,mul_pow,mul_pow,sq_sqrt he.le,sq_sqrt ha.le,sq_sqrt hu,sq_sqrt hv] at h
    unfold radius
    linarith only [h]
  have hr : 0 < radius η := by unfold radius;positivity
  apply le_of_mul_le_mul_left _ hr
  rw [affinity,Fintype.sum_bool,mul_add,← pow_two]
  have hr' : radius η ^ 2 = 4 * η * (1-η) := by
    rw [radius,mul_pow,mul_pow,sq_sqrt he.le,sq_sqrt ha.le];ring
  rw [hr']
  have hd := mul_nonneg (show 0 ≤ 1-2*η by linarith) (show 0 ≤ 2*η-P false-Q true by linarith)
  have hx := congrArg (fun t => η*t) hp'
  have hy := congrArg (fun t => η*t) hq'
  linarith only [hd,hx,hy,hh (hp true) (hq true),hh (hq false) (hp false)]

theorem law_nonneg (ht : JointTester B) (V : Mat D) (i : Bool) :
    0 ≤ law B V i :=
  rp_nonneg (ht.positive i) (copies_psd _ (posSemidef_vecMulVec_self_star _))

theorem confidence.perfect (hc : confidence B ε η) (ht : JointTester B)
    (hn : law B 1 true = 1) : covered B ε (√η) := by
  have h := normalized ht 1 (by simp)
  rw [Fintype.sum_bool,hn] at h
  exact fun V hv => bernoulli_perfect hn (by linarith) (hc V hv)

theorem confidence.two (hc : confidence B ε η) (ht : JointTester B)
    (he : 0 < η) (he' : η ≤ 1 / 2) (hn : law B 1 false ≤ η) :
    covered B ε (radius η) :=
  fun V hv => bernoulli_two he he' (law_nonneg ht _) (law_nonneg ht _)
    (normalized ht 1 (by simp)) (normalized ht V hv.1) hn (hc V hv)

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
