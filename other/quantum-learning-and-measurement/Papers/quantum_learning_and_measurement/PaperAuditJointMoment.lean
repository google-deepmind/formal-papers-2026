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

public import Papers.quantum_learning_and_measurement.PaperAuditJointInterior

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Support of normalized reports for nonclosed apparatus families
-/

noncomputable section
namespace QuantumLearning.Several

open StopBridge Reset.Precision Set


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Procedures E} {F : E → ℝ}
    {K : Set (E →L[ℝ] ℝ)} {g : E →L[ℝ] ℝ}
    {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ} {Y : Ω → ℝ}

theorem neg_moments (h : Moments P Y g) : Moments P (fun i => -Y i) (-g) := by
  constructor
  · simp only [neg_mul, Finset.sum_neg_distrib, h.centered, neg_zero]
  · simpa only [second, neg_sq] using h.budget
  · intro v
    simp only [neg_mul, Finset.sum_neg_distrib, h.response]
    rfl

/-- `attainable` is given by `{g : E →L[ℝ] ℝ | realizes B g}`. -/
def attainable (B : Procedures E) := {g : E →L[ℝ] ℝ | realizes B g}

theorem symmetric (B : Procedures E) : ∀ z ∈ attainable B, -z ∈ attainable B := by
  rintro z ⟨Ω,_,P,Y,hb,hl,hm⟩
  exact ⟨_,_,P,_,hb,hl,neg_moments hm⟩

variable [FiniteDimensional ℝ E]

theorem barycenter (hg : g ∈ convexHull ℝ (attainable B)) :
    realizes (Draw B) g := by
  obtain ⟨ι,_,z,w,hc,hz,hw,ht,he⟩ := positive_mixture hg
  rw [dual_dimension] at hc
  choose Ω f P Y hd hl hm using fun i => (show realizes B (z i) from hz i)
  have hw' := fun i => (hw i).le
  have hs := Moments.mix hl hm hw' ht
  rw [he] at hs
  exact ⟨Σ i, Ω i,inferInstance,_,_,.mix hc hw ht hd,Law.mix hl hw' ht,hs⟩

theorem separating_limit
    (hs : ∀ v, ∃ z ∈ attainable B, √(F v) ≤ z v) (hg : ∀ v, g v ≤ √(F v)) :
    g ∈ closure (convexHull ℝ (attainable B)) := by
  by_contra hn
  obtain ⟨l,a,hu,hl⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (attainable B)).closure isClosed_closure hn
  obtain ⟨v,he⟩ := eval_exists l
  obtain ⟨z,hz,hv⟩ := hs v
  have h := (hu z (subset_closure (subset_convexHull ℝ _ hz))).trans hl
  rw [he z,he g] at h
  exact h.not_ge ((hg v).trans hv)

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
