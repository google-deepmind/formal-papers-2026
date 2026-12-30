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

public import Papers.quantum_learning_and_measurement.ReceiverSkyWrapped

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A universal sensor bound and the linear phase bound at arbitrary strength
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : Set E} {a b : E} {q p : ℝ}

/-- `rangeOf` is given by `infDist (b-a) (N : Set E)`. -/
def rangeOf (a b : E) (N : Submodule ℝ E) := infDist (b-a) (N : Set E)
/-- `win` is given by `(1+Real.sin x)/2`. -/
def win (x : ℝ) := (1+Real.sin x)/2

theorem radial_upper (hq : 0 ≤ q) (ho : q ≤ 1)
    (he : spansErrors A B a b q) (N : Submodule ℝ E)
    (R : Sensor E Bool) (hp : familyGuarantee A B N R p) :
    p ≤ win (clip ((1-q)*rangeOf a b N)) := by
  let x := a + (q/2) • (b-a)
  let y := b - (q/2) • (b-a)
  obtain ⟨hl,hr⟩ := he (q/2) (by rw [abs_of_nonneg (by positivity)])
  have hh : p ≤ odds (y-x) N := by
    apply success_bound (anchored R x)
    intro t ht
    change p ≤ (R.law (x+t) false + R.law (x+(t+(y-x))) true)/2
    rw [show x+(t+(y-x)) = y+t by abel]
    exact hp _ hl _ hr t ht
  have h : y-x = (1-q) • (b-a) := by
    unfold x y
    module
  rw [odds,separation,h,← quotient_distance,map_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ho),quotient_distance] at hh
  exact hh

theorem linear_upper (hq : 0 ≤ q) (ho : q ≤ 1)
    (he : spansErrors A B a b q) (N : Submodule ℝ E)
    (L : Phase E) (M : Readout Bool) (hp : familyGuarantee A B N (coherent L M) p) :
    p ≤ win ((1-q)*clip (rangeOf a b N)) := by
  rcases le_total (rangeOf a b N) (π/2) with h|h
  · have hh : (1-q)*rangeOf a b N ≤ π/2 :=
      (mul_le_of_le_one_left infDist_nonneg (by linarith)).trans h
    have hr := radial_upper hq ho he N _ hp
    rw [clip,min_eq_left hh] at hr
    rwa [clip,min_eq_left h]
  · rw [clip,min_eq_right h]
    exact periodic_ceiling hq ho he N L M hp

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
