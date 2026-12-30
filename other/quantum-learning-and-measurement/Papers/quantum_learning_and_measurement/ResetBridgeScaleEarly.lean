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

public import Papers.quantum_learning_and_measurement.ResetBridgeScaleAngle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The first radicand and the untruncated continuation
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


open Filter Topology
namespace Candidate

variable {α : Type*} {F : Filter α} {f : α → Candidate}


/-- `earlySq` is given by `((1-c.p)^2-(c.γ.ks 2*overlapAt c.γ c.p c.t)^2)/c.γ.θ^2`. -/
def earlySq (c : Candidate) :=
  ((1-c.p)^2-(c.γ.ks 2*overlapAt c.γ c.p c.t)^2)/c.γ.θ^2

/-- `detSq` is given by `(c.p^2-(c.p-deficit c.γ*(1-c.t))^2)/c.γ.θ^2`. -/
def detSq (c : Candidate) :=
  (c.p^2-(c.p-deficit c.γ*(1-c.t))^2)/c.γ.θ^2

/-- `raw` is given by `(c.p-deficit c.γ*(1-c.t))*c.γ.k - Real.sqrt (c.p^2-(c.p-deficit
c.γ*(1-c.t))^2)*c.γ.s`. -/
def raw (c : Candidate) :=
  (c.p-deficit c.γ*(1-c.t))*c.γ.k -
    Real.sqrt (c.p^2-(c.p-deficit c.γ*(1-c.t))^2)*c.γ.s

/-- `rawCost` is given by `(c.p-c.raw)/c.γ.θ^2`. -/
def rawCost (c : Candidate) := (c.p-c.raw)/c.γ.θ^2

lemma early_identity (c : Candidate) :
    c.earlySq = (1-c.p)^2*((1-(c.γ.ks 2)^2)/c.γ.θ^2) +
      (c.γ.ks 2)^2*(deficit c.γ/c.γ.θ^2)*c.t*
        (2*(1-c.p)-deficit c.γ*c.t) := by
  unfold earlySq overlapAt
  ring

lemma det_identity (c : Candidate) :
    c.detSq = (deficit c.γ/c.γ.θ^2)*(1-c.t)*(2*c.p-deficit c.γ*(1-c.t)) := by
  unfold detSq
  ring

lemma raw_identity (c : Candidate) :
    c.rawCost = (deficit c.γ/c.γ.θ^2)*(c.p+(1-c.t)*c.γ.k) +
      c.γ.s/c.γ.θ*Real.sqrt c.detSq := by
  have hp := c.positive
  rw [rawCost,raw,detSq,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hp.le,deficit]
  ring

variable (h : shrinks F f) (hp : Tendsto (fun i => (f i).p) F (𝓝 p))
  (ht : Tendsto (fun i => (f i).t) F (𝓝 t))
include h hp ht

theorem early_limit : Tendsto (fun i => (f i).earlySq) F (𝓝 (4*(1-p)^2+(1-p)*t)) := by
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub hp
  have h₂ := ((double_cosine h).pow 2).mul (quadratic_deficit h)
  have h₃ := ((tendsto_const_nhds (x := (2:ℝ))).mul h₁).sub ((small_deficit h).mul ht)
  have he := ((h₁.pow 2).mul (double_sine h)).add ((h₂.mul ht).mul h₃)
  rw [show (1-p)^2*4+1^2*(1/2)*t*(2*(1-p)-0*t) = 4*(1-p)^2+(1-p)*t by ring] at he
  exact he.congr' (Eventually.of_forall fun i => (early_identity (f i)).symm)

lemma det_limit : Tendsto (fun i => (f i).detSq) F (𝓝 (p*(1-t))) := by
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  have he := ((quadratic_deficit h).mul h₁).mul
    (((tendsto_const_nhds (x := (2:ℝ))).mul hp).sub ((small_deficit h).mul h₁))
  rw [show 1/2*(1-t)*(2*p-0*(1-t)) = p*(1-t) by ring] at he
  exact he.congr' (Eventually.of_forall fun i => (det_identity (f i)).symm)

/-- `target` is given by `(Real.sqrt p + Real.sqrt (1-t))^2 / 2`. -/
def target (p t : ℝ) := (Real.sqrt p + Real.sqrt (1-t))^2 / 2

theorem raw_limit (h₀ : 0 ≤ p) (h₁ : t ≤ 1) :
    Tendsto (fun i => (f i).rawCost) F (𝓝 (target p t)) := by
  have he := ((quadratic_deficit h).mul (hp.add
    (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul (cosine h)))).add
      ((sine_ratio h).mul (det_limit h hp ht).sqrt)
  have hh : 1/2*(p+(1-t)*1)+1*Real.sqrt (p*(1-t)) = target p t := by
    rw [target,Real.sqrt_mul h₀,add_sq,Real.sq_sqrt h₀,Real.sq_sqrt (sub_nonneg.mpr h₁)]
    ring
  rw [hh] at he
  exact he.congr' (Eventually.of_forall fun i => (raw_identity (f i)).symm)

end Candidate
end Three
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
