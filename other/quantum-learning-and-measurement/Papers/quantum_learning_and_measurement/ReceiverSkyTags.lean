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

public import Papers.quantum_learning_and_measurement.ReceiverSkyChord

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A recorded setting preserves the optimal distance for every pair of phases
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- `tagged` is given by `if e.1 then fraction*p e.2 else (1-fraction)*q e.2`. -/
def tagged {A : Type*} (p q : A → ℝ) (e : Bool × A) : ℝ :=
  if e.1 then fraction*p e.2 else (1-fraction)*q e.2

variable {A : Type*} [Fintype A]

theorem tag_law {p q : A → ℝ} (hp : Law p) (hq : Law q) :
    Law (tagged p q) := by
  have h := fraction_bounds
  constructor
  · rintro ⟨i,a⟩
    cases i
    · exact mul_nonneg (sub_nonneg.mpr h.2) (hq.1 a)
    exact mul_nonneg h.1 (hp.1 a)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [tagged, ite_true, Bool.false_eq_true, ite_false, ← Finset.mul_sum,hp.2,hq.2]
  ring

lemma weighted_roots (p q : A → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    roots (fun a => w*p a) (fun a => w*q a) = w*roots p q := by
  rw [roots,roots,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.sqrt_mul hw,Real.sqrt_mul hw,← mul_sub,mul_pow,Real.sq_sqrt hw]

theorem tagged_roots (p q r s : A → ℝ) :
    roots (tagged p q) (tagged r s) =
      fraction*roots p r+(1-fraction)*roots q s := by
  rw [← weighted_roots p r fraction_bounds.1,
    ← weighted_roots q s (sub_nonneg.mpr fraction_bounds.2)]
  rw [roots,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

/-- `prepared` is given by `fraction*separationSq (first φ) (first ψ) + (1-fraction)*separationSq
(second φ) (second ψ)`. -/
def prepared (φ ψ : ℝ) :=
  fraction*separationSq (first φ) (first ψ) + (1-fraction)*separationSq (second φ) (second ψ)

/-- `observed` is given by `tagged (prob balanced (first φ)) (prob balanced (second φ))`. -/
def observed (φ : ℝ) := tagged (prob balanced (first φ)) (prob balanced (second φ))

theorem observed_law (φ : ℝ) : Law (observed φ) :=
  tag_law (normalized _ _) (normalized _ _)

theorem observed_chord (φ ψ : ℝ) : roots (observed φ) (observed ψ) = prepared φ ψ := by
  rw [observed,observed,tagged_roots,isometry (axis_small φ).1 (axis_small ψ).1,
    isometry (axis_small φ).2 (axis_small ψ).2]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `measured` is given by `tagged (outcome M (rotated (first φ))) (outcome N (rotated (second
φ)))`. -/
def measured (M N : Instrument Qubit H A) (φ : ℝ) :=
  tagged (outcome M (rotated (first φ))) (outcome N (rotated (second φ)))

theorem optimal_chord (M N : Instrument Qubit H A) (φ ψ : ℝ) :
    roots (measured M N φ) (measured M N ψ) ≤ roots (observed φ) (observed ψ) := by
  rw [measured,measured,tagged_roots,observed_chord,prepared]
  exact add_le_add (mul_le_mul_of_nonneg_left (any_reading _ _ _) fraction_bounds.1)
    (mul_le_mul_of_nonneg_left (any_reading _ _ _) (sub_nonneg.mpr fraction_bounds.2))

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
