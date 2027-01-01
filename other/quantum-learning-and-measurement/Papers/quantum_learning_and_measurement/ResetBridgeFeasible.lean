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

public import Papers.quantum_learning_and_measurement.ResetBridgeLimitUnique

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A compact box containing every rescaled three-call optimization
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


/-- `deficit` is given by `1-γ.k`. -/
def deficit (γ : Angle) := 1-γ.k
/-- `overlapAt` is given by `1-p-deficit γ*t`. -/
def overlapAt (γ : Angle) (p t : ℝ) := 1-p-deficit γ*t

lemma deficit_nonneg (γ : Angle) : 0 ≤ deficit γ :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma deficit_pos (hg : 0 < γ.θ) : 0 < deficit γ := by
  have hs : 0 < γ.s := Real.sin_pos_of_pos_of_lt_pi hg (by linarith [γ.le,Real.pi_pos])
  exact sub_pos.mpr (by nlinarith only [γ.unit,sq_pos_of_pos hs])

lemma live_overlap (γ : Angle) (p t : ℝ) : γ.k-overlapAt γ p t = p-deficit γ*(1-t) := by
  unfold overlapAt deficit
  ring

/-- Fields of `Domain` for A compact box containing every rescaled three-call optimization:
`prior`, `factor`, `stop`, `live`. -/
structure Domain (γ : Angle) (p t : ℝ) : Prop where
  /-- `Domain.prior` has type `p ∈ Set.Icc (0:ℝ) 1`. -/
  prior : p ∈ Set.Icc (0:ℝ) 1
  /-- `Domain.factor` has type `t ∈ Set.Icc (0:ℝ) 1`. -/
  factor : t ∈ Set.Icc (0:ℝ) 1
  /-- `Domain.stop` has type `deficit γ*t ≤ 1-p`. -/
  stop : deficit γ*t ≤ 1-p
  /-- `Domain.live` has type `deficit γ*(1-t) ≤ p`. -/
  live : deficit γ*(1-t) ≤ p

lemma Domain.legal (h : Domain γ p t) : Legal γ p (overlapAt γ p t) := by
  refine ⟨h.prior.1,h.prior.2,sub_nonneg.mpr h.stop,
    sub_le_self _ (mul_nonneg (deficit_nonneg γ) h.factor.1),?_,?_⟩
  · rw [live_overlap]
    exact sub_nonneg.mpr h.live
  · rw [live_overlap]
    exact sub_le_self _ (mul_nonneg (deficit_nonneg γ) (sub_nonneg.mpr h.factor.2))

theorem Legal.reparametrize (h : Legal γ p s) (hg : 0 < γ.θ) :
    ∃ t, Domain γ p t ∧ s = overlapAt γ p t := by
  let t := (1-p-s)/deficit γ
  have hh := deficit_pos hg
  have he : deficit γ*t = 1-p-s := mul_div_cancel₀ _ hh.ne'
  have hs : s = overlapAt γ p t := by rw [overlapAt,he];ring
  refine ⟨t,⟨⟨h.pos,h.le⟩,⟨div_nonneg (sub_nonneg.mpr h.short) hh.le,?_⟩,?_,?_⟩,hs⟩
  · exact (div_le_one hh).mpr (by unfold deficit;linarith only [h.long])
  · rw [he]
    exact sub_le_self _ h.stop
  · have h' := h.live
    rw [hs,live_overlap] at h'
    exact sub_nonneg.mp h'

/-- Fields of `Candidate` for A compact box containing every rescaled three-call optimization:
`γ`, `positive`, `p`, `t`, `valid`. -/
structure Candidate where
  /-- `Candidate.γ` has type `Angle`. -/
  γ : Angle
  /-- `Candidate.positive` has type `0 < γ.θ`. -/
  positive : 0 < γ.θ
  /-- `Candidate.p` has type `ℝ`. -/
  p : ℝ
  /-- `Candidate.t` has type `ℝ`. -/
  t : ℝ
  /-- `Candidate.valid` has type `Domain γ p t`. -/
  valid : Domain γ p t

namespace Candidate

/-- `value` is given by `result c.γ c.p (overlapAt c.γ c.p c.t) / c.γ.θ`. -/
def value (c : Candidate) :=
  result c.γ c.p (overlapAt c.γ c.p c.t) / c.γ.θ

/-- `best` is given by `result c.γ c.p (overlapAt c.γ c.p c.t) = (tree c.γ).value a false
Tree.prior`. -/
def best (c : Candidate) (a : Bool) :=
  result c.γ c.p (overlapAt c.γ c.p c.t) = (tree c.γ).value a false Tree.prior

lemma upper (c : Candidate) (a : Bool) :
    c.value ≤ (tree c.γ).value a false Tree.prior / c.γ.θ :=
  div_le_div_of_nonneg_right ((maximum c.γ a).2 ⟨_,_,c.valid.legal,rfl⟩) c.positive.le

theorem exists_best (γ : Angle) (h : 0 < γ.θ) (a : Bool) :
    ∃ c : Candidate, c.γ = γ ∧ c.best a := by
  obtain ⟨p,s,hp,he⟩ := (maximum γ a).1
  obtain ⟨t,ht,rfl⟩ := hp.reparametrize h
  exact ⟨⟨γ,h,p,t,ht⟩,rfl,he⟩

end Candidate
end Three
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
