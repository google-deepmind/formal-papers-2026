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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantContinuity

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
namespace Menu
open WordFamily Exclusive
variable [FiniteDimensional ℝ E] {m : Menu E} {s₀ : Segment E} {σ : I → Segment E}
variable {i : I}

variable {T V : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : T → ℝ → V}
/-- `gradient` is given by `t⁻¹ • (F t - F 0)`. -/
def gradient (F : ℝ → V) (t : ℝ) := t⁻¹ • (F t - F 0)

theorem mean {F G : ℝ → V} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ Metric.ball (0 : ℝ) r, HasDerivAt F (G z) z)
    (hg : ∀ z ∈ Metric.ball (0 : ℝ) r, ‖G z - G 0‖ ≤ ε)
    (ht : t ∈ Metric.ball (0 : ℝ) r) (hne : t ≠ 0) :
    ‖gradient F t - G 0‖ ≤ ε := by
  let H : ℝ → V := fun x => F x - x • G 0
  have hd (z : ℝ) (hz : z ∈ Metric.ball (0:ℝ) r) :
      HasDerivWithinAt H (G z - G 0) (Metric.ball (0:ℝ) r) z := by
    have hh : HasDerivAt (fun x : ℝ => x • G 0) (G 0) z := by
      simpa using (hasDerivAt_id' z).smul_const (G 0)
    exact ((hf z hz).sub hh).hasDerivWithinAt
  have hb := (convex_ball (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le hd hg
    (Metric.mem_ball_self hr) ht
  have he : gradient F t - G 0 = t⁻¹ • (H t - H 0) := by
    rw [gradient]
    apply (eq_inv_smul_iff₀ hne).mpr
    rw [smul_sub,smul_inv_smul₀ hne]
    simp only [H,zero_smul,sub_zero]
    abel
  rw [he,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hne),mul_comm]
  rwa [sub_zero] at hb

omit [Nonempty T] in
theorem SmoothFamily.estimate (h : SmoothFamily f g) (he : 0 < ε) :
    ∀ᶠ t in punctured, ∀ w, ‖gradient (f w) t - g w 0‖ ≤ ε := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (h.diff.and (uniform_near h.slope he))
  have ht : ∀ᶠ t in punctured, t ∈ Metric.ball 0 r :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr)
  have hn : ∀ᶠ t in punctured, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [ht,hn] with t ht hn
  exact fun w => mean (G:=g w) hr (fun _ hz => (hs hz).1 w)
    (fun _ hz => (hs hz).2 w) ht hn

end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
