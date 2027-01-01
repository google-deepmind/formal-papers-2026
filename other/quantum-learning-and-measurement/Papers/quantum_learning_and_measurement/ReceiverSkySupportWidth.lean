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

public import Papers.quantum_learning_and_measurement.ReceiverSkyMargin

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The usable width along a separating measurement
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : Set E} {a b : E} {q p : ℝ} {N : Submodule ℝ E}

/-- The sets only have to stay inside these projected intervals. -/
def supported (A B : Set E) (a b : E) (N : Submodule ℝ E) (q : ℝ) :=
  ∃ L : Phase E, Rejects L N ∧ L.eval (b-a) = rangeOf a b N ∧
    (∀ x ∈ A, |L.eval (x-a)| ≤ q/2 * rangeOf a b N) ∧
    (∀ y ∈ B, |L.eval (y-b)| ≤ q/2 * rangeOf a b N)

theorem scale_range {D : ℝ} (h : 0 ≤ D) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ c*D = clip D := by
  by_cases e : D = 0
  · exact ⟨0,le_rfl,zero_le_one,by rw [e,clip,zero_mul,min_eq_left (by positivity)]⟩
  have hp := lt_of_le_of_ne h (Ne.symm e)
  exact ⟨clip D / D,div_nonneg (le_min h (by positivity)) h,
      (div_le_one hp).mpr (min_le_left _ _),div_mul_cancel₀ _ e⟩

theorem scale_support (h : supported A B a b N q) :
    let D := clip (rangeOf a b N)
    ∃ L : Phase E, Rejects L N ∧ L.eval (b-a) = D ∧
      (∀ x ∈ A, |L.eval (x-a)| ≤ q/2 * D) ∧
      (∀ y ∈ B, |L.eval (y-b)| ≤ q/2 * D) := by
  intro D
  obtain ⟨L,hl,he,ha,hb⟩ := h
  obtain ⟨c,hc,hu,hf⟩ := scale_range (show 0 ≤ rangeOf a b N from infDist_nonneg)
  let f : Phase E := ⟨c • L.eval,fun x => by
    change |c*L.eval x| ≤ _
    rw [abs_mul,abs_of_nonneg hc]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (L.bound x)⟩
  have hs (x : E) (hx : |L.eval x| ≤ q/2*rangeOf a b N) : |f.eval x| ≤ q/2*D := by
    change |c*L.eval x| ≤ _
    rw [abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left hx hc).trans_eq (by rw [mul_left_comm, hf])
  refine ⟨f,fun x hx => ?_,?_,fun x hx => hs _ (ha x hx),fun y hy => hs _ (hb y hy)⟩
  · change c*L.eval x = 0
    rw [hl x hx,mul_zero]
  · change c*L.eval (b-a) = D
    rw [he,hf]

theorem linear_achieve (ho : q ≤ 1) (h : supported A B a b N q) :
    let p := win ((1-q)*clip (rangeOf a b N))
    ∃ (L : Phase E) (M : Readout Bool),
      (∀ x ∈ A, ∀ z ∈ N, p ≤ (coherent L M).law (x+z) false) ∧
      (∀ y ∈ B, ∀ z ∈ N, p ≤ (coherent L M).law (y+z) true) := by
  intro p
  let D := clip (rangeOf a b N)
  let d := (1-q)*D
  obtain ⟨L,hl,he,ha,hb⟩ := scale_support h
  change L.eval (b-a) = D at he
  rw [map_sub] at he
  have hd : 0 ≤ d := mul_nonneg (by linarith) (angle_range (b-a) N).1
  have hu : D ≤ π/2 := min_le_right _ _
  let s := L.eval a + q/2 * D
  refine ⟨L,thresholdBasis s d,?_,?_⟩
  · intro x hx z hz
    have ht : |L.eval (x-a)| ≤ q/2*D := ha x hx
    rw [map_sub,abs_le] at ht
    rw [coherent_law,map_add,hl z hz,add_zero]
    apply lower_band hd
    · unfold s d; linarith only [ht]
    · unfold s d; linarith only [ht,hu]
  · intro y hy z hz
    have ht : |L.eval (y-b)| ≤ q/2*D := hb y hy
    rw [map_sub,abs_le] at ht
    rw [coherent_law,map_add,hl z hz,add_zero]
    apply upper_band hd
    · unfold s d; linarith only [ht,he]
    · unfold s; linarith only [ht,hu,he]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
