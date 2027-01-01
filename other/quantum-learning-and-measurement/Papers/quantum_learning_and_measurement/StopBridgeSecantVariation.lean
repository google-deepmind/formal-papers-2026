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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantEnvelope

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
/-- Abbreviation for `𝓝[≠] (0:ℝ)`. -/
abbrev punctured := 𝓝[≠] (0:ℝ)
/-- Abbreviation for `punctured ×ˢ punctured`. -/
abbrev pair := punctured ×ˢ punctured

theorem near (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ p in pair, Close p.1 p.2 δ := by
  have he : ∀ᶠ t in punctured, t ≠ 0 ∧ |t| ≤ δ := by
    have hs : ∀ᶠ t in punctured, t ≠ 0 := self_mem_nhdsWithin
    have hb : ∀ᶠ t in punctured, t ∈ Metric.ball 0 δ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hd)
    filter_upwards [hs,hb] with t ht h
    exact ⟨ht,by simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp h).le⟩
  filter_upwards [he.prod_mk he] with p hp
  exact ⟨hd,hd',hp.1.1,hp.2.1,hp.1.2,hp.2.2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem physical (h : Declared.Physical C₀ S P₀) (hc : envelope C₀ c t u δ)
    (h₀ : ∀ i, 0 ≤ c i) (hd : Close t u δ)
    (hr : ∀ l ∈ S, charge c l ≤ r) (y : Ω) : spread (P₀ y) t u ≤ δ*r := by
  obtain ⟨α,_,_,Z,hz,ht,hp⟩ := h
  have hh := bound hp hc h₀ hd zero_le_one (Contact.constant hd.pos.le hz)
    (fun l hl => by rw [one_mul];exact hr l hl) y
  simpa only [ht,Complex.one_re,mul_one] using hh


omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem finite_sample {ρ : J → E} {X : E → Mat α} (h : Protocol B₀ Ω S X P) :
    Protocol (sampled B₀ ρ) Ω S (X ∘ ρ) (fun y => P y ∘ ρ) := by
  induction h with
  | measure _ hl hh => exact .measure _ hl hh
  | process hc _ ih => exact .process hc ih
  | step i hy _ ih => exact .step i ⟨_,hy,rfl⟩ ih

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem finite_physical (h : Declared.Physical B₀ S P) (ρ : J → E) :
    Declared.Physical (sampled B₀ ρ) S (fun y => P y ∘ ρ) := by
  obtain ⟨α,_,_,Z,hz,ht,hp⟩ := h
  exact ⟨α,_,_,Z,hz,ht,finite_sample hp⟩

theorem variation (h : Local B₀ S P) (hc : envelope (sampled B₀ (sample v t u)) c t u δ)
    (h₀ : ∀ i, 0 ≤ c i) (hd : Close t u δ)
    (hr : ∀ l ∈ S, charge c l ≤ r) (y : Ω) :
    |t⁻¹ * (observe v P y t - observe v P y 0) - u⁻¹ * (observe v P y u - observe v P y 0)| ≤
      δ*r := by
  obtain ⟨Q,hQ,he⟩ := h Time (sample v t u)
  have hh := physical (finite_physical hQ (sample v t u)) hc h₀ hd hr y
  have hh' : Q y ∘ sample v t u = P y ∘ sample v t u := funext (he y)
  rw [hh'] at hh
  simpa only [spread,slope,Function.comp_apply,sample,observe,line,zero_smul,smul_eq_mul] using hh

end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
