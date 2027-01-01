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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantUniform

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
open Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
/-- `quotient` is given by `t⁻¹ * (f t - f 0)`. -/
def quotient (f : ℝ → ℝ) (t : ℝ) := t⁻¹ * (f t - f 0)

theorem slope_limit {f : ℝ → ℝ} {b : ℝ} :
    HasDerivAt f b 0 ↔ Tendsto (quotient f) punctured (𝓝 b) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,smul_eq_mul]
  rfl

theorem Uniform.equicontinuous (h : Uniform B₀ v) (hb : Honest B₀) (hs : S.Finite)
    (he : 0 < ε) :
    ∀ᶠ p in pair, ∀ {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ},
      Local B₀ S P → ∀ y, dist (quotient (observe v P y) p.1) (quotient (observe v P y) p.2) < ε :=
          by
  obtain ⟨r,hr,hk⟩ := h.prices hb hs
  let δ := min 1 (ε / (2*r))
  have hd : 0 < δ := by unfold δ;positivity
  have hr' : δ * r < ε := by
    have hh : δ * (2*r) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [he,hh]
  filter_upwards [hk δ hd (min_le_left _ _)] with p hp
  obtain ⟨hh,c,hc,hq,hen⟩ := hp
  intro Ω _ P hl y
  rw [Real.dist_eq]
  exact (variation hl hen hc hh hq y).trans_lt hr'

theorem Uniform.diff (h : Uniform B₀ v) (hb : Honest B₀) (hs : S.Finite)
    (hl : Local B₀ S P) (y : Ω) : DifferentiableAt ℝ (observe v P y) 0 := by
  have hc : Cauchy (Filter.map (quotient (observe v P y)) punctured) := by
    refine cauchy_map_iff.mpr ⟨inferInstance,Metric.uniformity_basis_dist.tendsto_right_iff.mpr ?_⟩
    intro ε he
    filter_upwards [h.equicontinuous hb hs he] with p hp
    exact hp hl y
  obtain ⟨b,hb⟩ := CompleteSpace.complete hc
  exact (slope_limit (b:=b) |>.mpr hb).differentiableAt

theorem Uniform.tangent (h : Uniform B₀ v) (hb : Honest B₀) (hs : S.Finite)
    (he : 0 < ε) :
    ∀ᶠ t in punctured, ∀ {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ},
      Local B₀ S P → ∀ y, dist (quotient (observe v P y) t) (deriv (observe v P y) 0) ≤ ε := by
  obtain ⟨p,hp,q,hq,hpq⟩ := eventually_prod_iff.mp (h.equicontinuous hb hs he)
  filter_upwards [hp] with t ht
  intro Ω _ P hl y
  have hx := slope_limit.mp (h.diff hb hs hl y).hasDerivAt
  refine le_of_tendsto (tendsto_const_nhds.dist hx) ?_
  filter_upwards [hq] with u hu
  exact (hpq ht hu hl y).le

end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
