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

public import Papers.quantum_learning_and_measurement.ReceiverSkyFolded

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An upper bound on distinguishing two opposite arcs of a phase
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- `unitProbability` is given by `∀ z : ℂ, ‖z‖ = 1 → 0 ≤ P z ∧ P z ≤ 1`. -/
def unitProbability (P : ℂ → ℝ) := ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ P z ∧ P z ≤ 1

/-- P is the probability of assigning the positive-real arc. Both inputs
may vary independently. The bound is required even on the worst pair. -/
def separatesArcs (a : ℝ) (P : ℂ → ℝ) (p : ℝ) :=
  ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → a ≤ z.re → w.re ≤ -a →
    p ≤ (P z + (1-P w))/2

theorem unit_shadow {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = x := by
  refine ⟨⟨x,Real.sqrt (1-x^2)⟩,?_,rfl⟩
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  change x*x+Real.sqrt (1-x^2)*Real.sqrt (1-x^2) = 1^2
  rw [← pow_two,← pow_two,Real.sq_sqrt (by nlinarith)]
  ring

theorem folded_upper {P : ℂ → ℝ} (hp : unitProbability P) (z : ℂ) (hz : ‖z‖ = 1) :
    folded P z ≤ 1 := by
  have hc := (Complex.norm_conj z).trans hz
  unfold folded
  linarith only [(hp z hz).2,(hp (conj z) hc).2,(hp (-z) ((norm_neg _).trans hz)).1,
    (hp (-(conj z)) ((norm_neg _).trans hc)).1]

theorem folded_lower {a p : ℝ} {P : ℂ → ℝ} (hp : separatesArcs a P p)
    (z : ℂ) (hz : ‖z‖ = 1) (ha : a ≤ z.re) : 2*p-1 ≤ folded P z := by
  have hc := (Complex.norm_conj z).trans hz
  have h (x : ℂ) (hu : ‖x‖ = 1) (ht : a ≤ x.re) :=
    hp x (-x) hu ((norm_neg x).trans hu) ht (by rw [Complex.neg_re]; exact neg_le_neg ht)
  unfold folded
  linarith only [h z hz ha,h (conj z) hc (by rwa [Complex.conj_re])]

theorem arc_upper {P : ℂ → ℝ} {a p : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hb : unitProbability P) (hc : cubeShadow P) (hp : separatesArcs a P p) :
    p ≤ (1+ripple (crest a) a)/2 := by
  obtain ⟨c,d,h⟩ := hc
  have hl (x : ℝ) (hx : a ≤ x) (ht : x ≤ 1) : 2*p-1 ≤ c*x+d*x^3 := by
    obtain ⟨z,hz,he⟩ := unit_shadow (ha.trans hx) ht
    have hm := folded_lower hp z hz (hx.trans_eq he.symm)
    rwa [h z hz,he] at hm
  obtain ⟨_,hc,hc'⟩ := crest_range ha hu
  obtain ⟨z,hz,he⟩ := unit_shadow (ha.trans hc) hc'
  have hm := folded_upper hb z hz
  rw [h z hz,he] at hm
  linarith only [best_cubic ha hu (hl a le_rfl hu) (hl 1 hu le_rfl) hm]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
