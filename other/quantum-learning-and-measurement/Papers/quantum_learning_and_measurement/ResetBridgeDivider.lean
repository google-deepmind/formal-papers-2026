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

public import Papers.quantum_learning_and_measurement.ResetBridgeCurves

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A differentiable splitting instrument with forced and forbidden labels
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Plane

namespace Curve

lemma coefficient {u v w : ℝ} (h : u ^ 2 = v ^ 2 + w ^ 2) :
    ∃ r s : ℝ, r^2+s^2 = 1 ∧ r*u = v ∧ s*u = w := by
  by_cases hu : u = 0
  · exact ⟨1,0,by norm_num,by rw [hu];nlinarith [sq_nonneg w],by rw [hu];nlinarith [sq_nonneg v]⟩
  exact ⟨v/u,w/u,by rw [div_pow,div_pow,← add_div,← h,div_self (pow_ne_zero _ hu)],
    div_mul_cancel₀ _ hu,div_mul_cancel₀ _ hu⟩

/-- `Conservation` is given by `(∀ t, sq (g.x t) + sq (h.x t) = sq (f.x t)) ∧ (∀ t, sq (g.v t) +
sq (h.v t) = sq (f.v t))`. -/
def Conservation (f g h : Curve) : Prop :=
  (∀ t, sq (g.x t) + sq (h.x t) = sq (f.x t)) ∧
  (∀ t, sq (g.v t) + sq (h.v t) = sq (f.v t))

/-- `rest` in A differentiable splitting instrument with forced and forbidden labels. -/
def rest : Curve where
  x := fun _ => (0,0)
  v := fun _ => (0,0)
  first := fun t => hasDerivAt_const t _
  second := fun t => hasDerivAt_const t _

lemma rest_reaches : rest.Reaches 0 := by simp [Reaches,rest,mirror,Gram.base_zero]

lemma Conservation.left (f : Curve) : Conservation f rest f := by
  simp [Conservation,rest,sq]

lemma Conservation.right (f : Curve) : Conservation f f rest := by
  simp [Conservation,rest,sq]

lemma Reaches.split {G P Q : Gram} {f : Curve} (h : f.Reaches G) (hs : G.Split P Q) :
    ∃ g k, g.Reaches P ∧ k.Reaches Q ∧ Conservation f g k := by
  have hx : G.base.1^2 = P.base.1^2 + Q.base.1^2 := by
    rw [G.coordinates.1,P.coordinates.1,Q.coordinates.1,Gram.weight_split hs,hs.cross]
    ring
  have hy : G.base.2^2 = P.base.2^2 + Q.base.2^2 := by
    rw [G.coordinates.2,P.coordinates.2,Q.coordinates.2,Gram.weight_split hs,hs.cross]
    ring
  obtain ⟨r,s,hr,hx1,hx2⟩ := coefficient hx
  obtain ⟨u,v,hu,hy1,hy2⟩ := coefficient hy
  refine ⟨_,_,h.damp (r := (r,u)) hx1 hy1,h.damp (r := (s,v)) hx2 hy2,?_,?_⟩
  · intro t
    simp only [Curve.damp,sq]
    linear_combination (f.x t).1^2 * hr + (f.x t).2^2 * hu
  · intro t
    simp only [Curve.damp,sq]
    linear_combination (f.v t).1^2 * hr + (f.v t).2^2 * hu

end Curve
end Plane

open Plane

theorem Plan.divide {m : Menu} (p : m.Path) (j : Fin m.L) {f : Curve}
    (h : f.Reaches ((p.live j.castSucc).step (m.γ j))) :
    ∃ g k, g.Reaches (p.stop j) ∧ k.Reaches (p.live j.succ) ∧ Curve.Conservation f g k ∧
      (¬ m.allowed j → g = Curve.rest) ∧ (Final m.allowed j → k = Curve.rest) := by
  by_cases ha : m.allowed j
  · by_cases hf : Final m.allowed j
    · have hz := p.exhausted j.succ (fun i hi => hf.2 i (Fin.succ_le_castSucc_iff.mp hi))
      refine ⟨f,Curve.rest,?_,hz.symm ▸ Curve.rest_reaches,Curve.Conservation.right _,
        fun nh => (nh ha).elim,fun _ => rfl⟩
      rwa [← (p.split j).no_right hz]
    obtain ⟨g,k,hg,hk,he⟩ := h.split (p.split j)
    exact ⟨g,k,hg,hk,he,fun nh => (nh ha).elim,fun hh => (hf hh).elim⟩
  have hz := p.forbidden j ha
  exact ⟨Curve.rest,f,hz.symm ▸ Curve.rest_reaches,by rwa [← (p.split j).no_left hz],
    Curve.Conservation.left _,fun _ => rfl,fun hh => (ha hh.1).elim⟩

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
