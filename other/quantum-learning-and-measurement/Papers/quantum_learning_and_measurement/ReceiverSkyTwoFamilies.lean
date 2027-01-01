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

public import Papers.quantum_learning_and_measurement.ReceiverSkyErrorBall

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An upper bound for two independently uncertain sets of predictions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver
open Family

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set E}

/-- `gaps` is given by `{ e : E | ∃ a ∈ A, ∃ b ∈ B, b - a = e }`. -/
def gaps (A B : Set E) := { e : E | ∃ a ∈ A, ∃ b ∈ B, b - a = e }

omit [NormedSpace ℝ E] in
theorem gaps_nonempty (ha : A.Nonempty) (hb : B.Nonempty) : (gaps A B).Nonempty := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨b-a,a,ha,b,hb,rfl⟩

theorem gaps_convex (ha : Convex ℝ A) (hb : Convex ℝ B) : Convex ℝ (gaps A B) := by
  rintro _ ⟨a,ha',b,hb',rfl⟩ _ ⟨c,hc,d,hd,rfl⟩ s t hs ht hst
  refine ⟨_,ha ha' hc hs ht hst,_,hb hb' hd hs ht hst,?_⟩
  rw [smul_sub,smul_sub]
  abel

/-- `anchored` in an upper bound for two independently uncertain sets of predictions. -/
def anchored (R : Sensor E Bool) (a : E) : Sensor E Bool where
  law x := R.law (a+x)
  normalized x := R.normalized _
  chord x y := by simpa only [add_sub_add_left_eq_sub] using R.chord (a+x) (a+y)

/-- Each alternative can be a family of skies. Only the nuisance x is
required to be the same on the two sides of a comparison. -/
def familyGuarantee (A B : Set E) (N : Submodule ℝ E) (R : Sensor E Bool) (p : ℝ) :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ x ∈ N, p ≤ (R.law (a+x) false + R.law (b+x) true)/2

theorem family_bound (ha : A.Nonempty) (hb : B.Nonempty)
    {N : Submodule ℝ E} (hsmall : Small (gaps A B) N)
    {R : Sensor E Bool} {p : ℝ} (hp : familyGuarantee A B N R p) :
    p ≤ (1+Real.sin (least (gaps A B) N))/2 := by
  have h : 2*p-1-Real.sin (least (gaps A B) N)+least (gaps A B) N ≤ least (gaps A B) N := by
    apply greatest (gaps_nonempty ha hb)
    rintro _ ⟨a,ha',b,hb',rfl⟩
    have hg : b-a ∈ gaps A B := ⟨a,ha',b,hb',rfl⟩
    have hr : ∀ x ∈ N, p ≤ averageSuccess (anchored R a) (b-a) x := by
      intro x hx
      change p ≤ (R.law (a+x) false + R.law (a+(x+(b-a))) true)/2
      rw [show a+(x+(b-a)) = b+x by abel]
      exact hp a ha' b hb' x hx
    have h' := success_bound _ (b-a) N hr
    rw [odds,separation,clip,min_eq_left (hsmall _ hg)] at h'
    linarith only [h',Family.sin_gap _ _ (Family.lower N hg)]
  linarith only [h]
end

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
