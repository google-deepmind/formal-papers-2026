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

public import Papers.quantum_learning_and_measurement.ReceiverSkyReadoutTree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every finite collection of three-call amplitudes obeys the same sharp bound
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

theorem sum_of_shadows {ι : Type*} [Fintype ι] {P : ι → ℂ → ℝ}
    (h : ∀ i, cubeShadow (P i)) : cubeShadow (fun z => ∑ i, P i z) := by
  choose c d e using h
  refine ⟨∑ i, c i,∑ i, d i,?_⟩
  intro z hz
  have hh : folded (fun z => ∑ i, P i z) z = ∑ i, folded (P i) z := by
    simp only [folded,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hh]
  simp only [fun i => e i z hz,Finset.sum_add_distrib,Finset.sum_mul]

/-- Record a path to one answer. Amplitudes need not be normalized on an
individual path. Branch-dependent controls and output spaces are allowed. -/
inductive amplitudePath : (ℂ → ℝ) → Prop
  | linear {E F H K : Type}
      [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      (x : E) (A B : E →ₗ[ℂ] F) (C D : F →ₗ[ℂ] H)
      (U V : H →ₗ[ℂ] K) :
      amplitudePath (queryProbability x A B C D U V)

/-- `threeCallAnswer` is given by `∃ (n : ℕ) (q : Fin n → ℂ → ℝ), (∀ i, amplitudePath (q i)) ∧ ∀ z
: ℂ, ‖z‖=1 → P z = ∑ i, q i z`. -/
def threeCallAnswer (P : ℂ → ℝ) :=
  ∃ (n : ℕ) (q : Fin n → ℂ → ℝ), (∀ i, amplitudePath (q i)) ∧
    ∀ z : ℂ, ‖z‖=1 → P z = ∑ i, q i z

theorem answer_shadow {P : ℂ → ℝ} (hp : threeCallAnswer P) : cubeShadow P := by
  obtain ⟨n,q,hq,he⟩ := hp
  have hh (i : Fin n) : cubeShadow (q i) := by
    have hi := hq i
    generalize q i = r at hi ⊢
    cases hi with
    | linear x A B C D U V => exact query_shadow x A B C D U V
  obtain ⟨c,d,h⟩ := sum_of_shadows hh
  refine ⟨c,d,?_⟩
  intro z hz
  rw [← h z hz]
  have hc := (Complex.norm_conj z).trans hz
  unfold folded
  rw [he z hz,he (-z) ((norm_neg _).trans hz),he _ hc,he _ ((norm_neg _).trans hc)]

theorem qubit_is_answer {P : ℂ → ℝ} (h : hasThreeUses P) : threeCallAnswer P := by
  obtain ⟨x,A,B,C,D,U,V,rfl⟩ := h
  exact ⟨1,fun _ => queryProbability x A B C D U V,
    fun _ => .linear _ _ _ _ _ _ _,fun z _ => by simp⟩

theorem sharp_branch_bound {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (p : ℝ) :
    (∃ P, threeCallAnswer P ∧ unitProbability P ∧ separatesArcs a P p) ↔
    p ≤ 1/2+(a+a^2)/(4*crest a^3) := by
  rw [← corrected_value ha hu]
  constructor
  · rintro ⟨P,hp,hb,hs⟩
    exact arc_upper ha hu hb (answer_shadow hp) hs
  · intro h
    obtain ⟨P,hp,hb,hs⟩ := (third_phase_optimum ha hu p).mpr h
    exact ⟨P,qubit_is_answer hp,hb,hs⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
