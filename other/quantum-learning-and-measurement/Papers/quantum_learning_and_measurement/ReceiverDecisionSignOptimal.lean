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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignProjection

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equality of the minimax and equally likely sign solutions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `signOdds` is given by `(1+Real.sin (separation e N)^2)/2`. -/
def signOdds (e : E) (N : Submodule ℝ E) := (1+Real.sin (separation e N)^2)/2

/-- `randomSign` is given by `(averageSuccess R e x + averageSuccess R (-e) x)/2`. -/
def randomSign (R : Sensor E Bool) (e x : E) :=
  (averageSuccess R e x + averageSuccess R (-e) x)/2

/-- `eitherSign` is given by `min (averageSuccess R e x) (averageSuccess R (-e) x)`. -/
def eitherSign (R : Sensor E Bool) (e x : E) :=
  min (averageSuccess R e x) (averageSuccess R (-e) x)

omit [NormedSpace ℝ E] in
theorem random_identity (R : Sensor E Bool) (e x : E) :
    randomSign R e x = (1+signs R x e)/2 := by
  have hn := (R.normalized x).2
  rw [Fintype.sum_bool] at hn
  simp only [randomSign,averageSuccess,signs,sub_eq_add_neg]
  linarith only [hn]

omit [NormedSpace ℝ E] in
theorem either_le (R : Sensor E Bool) (e x : E) :
    eitherSign R e x ≤ randomSign R e x := by
  unfold eitherSign randomSign
  generalize averageSuccess R e x = a
  generalize averageSuccess R (-e) x = b
  linarith only [min_le_left a b,min_le_right a b]

theorem random_upper {R : Sensor E Bool} {e : E} {N : Submodule ℝ E} {p : ℝ}
    (h : apparatus.{u} R) (hp : ∀ x ∈ N, p ≤ randomSign R e x) :
    p ≤ signOdds e N := by
  have hg (x : E) (hx : x ∈ N) : 2*p-1 ≤ signs R x e := by
    have hh := hp x hx
    rw [random_identity] at hh
    linarith
  unfold signOdds
  linarith only [sign_upper (centered_of_apparatus h) hg]

variable {ι : Type*} [Fintype ι]

theorem both_signs (e : Tape ι) (N : Submodule ℝ (Tape ι)) (p : ℝ) :
    ((∃ R, apparatus.{0} R ∧ ∀ x ∈ N, p ≤ randomSign R e x) ↔ p ≤ signOdds e N) ∧
    ((∃ R, apparatus.{0} R ∧ ∀ x ∈ N, p ≤ eitherSign R e x) ↔ p ≤ signOdds e N) := by
  have h : ∀ R, (∀ x ∈ N, p ≤ eitherSign R e x) → ∀ x ∈ N, p ≤ randomSign R e x :=
    fun R he x hx => (he x hx).trans (either_le R _ _)
  have he (hp : p ≤ signOdds e N) :
      ∃ R, apparatus.{0} R ∧ ∀ x ∈ N, p ≤ eitherSign R e x := by
    obtain ⟨u,hu,hm⟩ := signed_schedule e N
    let R := tideReading hu dark
    refine ⟨R,prescribed hu dark,fun x hx => hp.trans ?_⟩
    obtain ⟨h0,ha,hb⟩ := hm x hx
    have hn := (R.normalized x).2
    rw [Fintype.sum_bool] at hn
    have hf : R.law x false = 1 := by change R.law x true = 0 at h0; linarith
    unfold eitherSign averageSuccess
    rw [hf,← sub_eq_add_neg,ha,hb,min_self]
    exact le_rfl
  constructor
  · constructor
    · rintro ⟨R,hr,hp⟩
      exact random_upper hr hp
    · intro hp
      obtain ⟨R,hr,hh⟩ := he hp
      exact ⟨R,hr,h R hh⟩
  · refine ⟨?_,he⟩
    rintro ⟨R,hr,hp⟩
    exact random_upper hr (h R hp)

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
