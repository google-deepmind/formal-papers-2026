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

public import Papers.quantum_learning_and_measurement.WordDistancePhase
public import Papers.quantum_learning_and_measurement.ReceiverDecisionLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Squared Hellinger distance of probability vectors
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision
variable {A : Type} [Fintype A] {p q : A → ℝ}

/-- Squared Hellinger distance with range [0,1]. -/
def distSq (p q : A → ℝ) := 1 - affinity p q

theorem dist_range (hp : Law p) (hq : Law q) : distSq p q ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (affinity_le hp hq),sub_le_self _ (affinity_nonneg _ _)⟩

theorem root_sum (hp : Law p) (hq : Law q) :
    ∑ i, (Real.sqrt (q i) - Real.sqrt (p i))^2 = 2 * distSq p q := by
  simp only [sub_sq,Real.sq_sqrt (hp.1 _),Real.sq_sqrt (hq.1 _),Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hp.2,hq.2,distSq,affinity,mul_assoc,← Finset.mul_sum]
  rw [show ∑ i, Real.sqrt (q i) * Real.sqrt (p i) = affinity p q from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  unfold affinity
  ring

theorem coin_square {a b c d : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hcd : c ^ 2 + d ^ 2 = 1) :
    (c^2-a^2)^2 ≤ 2*(1-(a*c+b*d)) := by
  have h1 : (a*d+b*c)^2 ≤ 1 := by
    calc
      _ ≤ (a*d+b*c)^2 + (a*c-b*d)^2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (a^2+b^2)*(c^2+d^2) := by ring
      _ = _ := by rw [hab,hcd,one_mul]
  have he : c^2-a^2=(b*c-a*d)*(a*d+b*c) := by
    linear_combination a^2*hcd - c^2*hab
  rw [he,mul_pow]
  refine (mul_le_of_le_one_right (sq_nonneg _) h1).trans ?_
  have he' : (b*c-a*d)^2+(a*c+b*d)^2=1 := by
    rw [show (b*c-a*d)^2+(a*c+b*d)^2=(a^2+b^2)*(c^2+d^2) by ring,hab,hcd,one_mul]
  linarith only [he',sq_nonneg (1-(a*c+b*d))]

theorem coin {p q : Bool → ℝ} (hp : Law p) (hq : Law q) :
    (q true - p true)^2 ≤ 2 * distSq p q := by
  have h (s : Bool → ℝ) (hs : Law s) :
      Real.sqrt (s true)^2 + Real.sqrt (s false)^2 = 1 := by
    rw [Real.sq_sqrt (hs.1 _),Real.sq_sqrt (hs.1 _)]
    simpa only [Fintype.sum_bool] using hs.2
  simpa only [distSq,affinity,Fintype.sum_bool,Real.sq_sqrt (hp.1 _),
    Real.sq_sqrt (hq.1 _)] using coin_square (h p hp) (h q hq)

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
