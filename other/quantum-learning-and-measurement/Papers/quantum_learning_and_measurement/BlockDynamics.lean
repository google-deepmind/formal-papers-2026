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

public import Papers.quantum_learning_and_measurement.BlockCubature
public import Papers.quantum_learning_and_measurement.BlockPolynomial
public import Papers.quantum_learning_and_measurement.BlockWeighted

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Laboratories with general measurable branches

At each instrument the reference measure is arbitrary. The squares of
the Kraus densities integrate to the identity. A node has a remaining
sample budget n and a count k of calls made since the last reset. The
terminal value ranges over an arbitrary measurable output space. Trees
are well-founded and the depth need not be uniformly bounded.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory
namespace Last

variable {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M]
  {r k n : ℕ} {Ω : Type v} [MeasurableSpace Ω]
  {ρ : Mat (B × P) → Mat M} {p : Source B P → Set Ω → ℝ}

/-- Event-valued experiment semantics. Only measurable events are used. -/
inductive Dynamics (r : ℕ) :
    {M : Type u} → [Fintype M] → [DecidableEq M] →
    ℕ → ℕ → (Mat (B × P) → Mat M) → (Source B P → Set Ω → ℝ) → Prop
  | emit {M : Type u} [Fintype M] [DecidableEq M] {k n : ℕ} {ρ : Mat (B × P) → Mat M}
      (y : Ω) :
      Dynamics r k n ρ (fun X s => s.indicator (fun _ => (Matrix.trace (ρ X.val)).re) y)
  | final {R : Type u} [Fintype R] [DecidableEq R] {k n : ℕ}
      {ρ : Mat (B × P) → Mat (P × R)} {p : Source B P → Set Ω → ℝ}
      (room : k < r)
      (next : Dynamics r (k + 1) n (fun X => channel X (ρ X)) p) :
      Dynamics r k (n + 1) ρ p
  | reset {M N : Type u} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] {k n : ℕ}
      {ρ : Mat (B × P) → Mat M} (σ : Mat N) (hp : 0 ≤ σ) (ht : Matrix.trace σ = 1)
      {p : Source B P → Set Ω → ℝ}
      (next : Dynamics r 0 n (fun _ => σ) p) :
      Dynamics r k n ρ (fun X s => (Matrix.trace (ρ X.val)).re * p X s)
  | branch {M N G : Type u} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
      [Fintype G] {k n : ℕ} {ρ : Mat (B × P) → Mat M}
      {I : Type v} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
      (K : I → G → Matrix N M ℂ)
      (hi : Integrable (fun i => ∑ g, (K i g)ᴴ * K i g) μ)
      (ht : ∫ i, ∑ g, (K i g)ᴴ * K i g ∂μ = 1)
      {q : I → Source B P → Set Ω → ℝ}
      (hq : ∀ X s, MeasurableSet s → Integrable (fun i => q i X s) μ)
      (next : ∀ i, Dynamics r k n (fun X => instrument (K i) (ρ X)) (q i)) :
      Dynamics r k n ρ (fun X s => ∫ i, q i X s ∂μ)

namespace Dynamics

theorem nonneg (h : Dynamics r k n ρ p) (X : Source B P) (hp : 0 ≤ ρ X.val) (s : Set Ω) :
    0 ≤ p X s := by
  induction h with
  | emit y =>
    exact Set.indicator_nonneg (fun _ _ =>
      (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp hp).trace_nonneg).1) _
  | final room next ih => exact ih (channel_positive X.property.1 hp)
  | reset σ hs ht next ih =>
    exact mul_nonneg
      (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp hp).trace_nonneg).1 (ih hs)
  | branch μ K hi ht hq next ih =>
    exact integral_nonneg fun i => ih i (instrument_positive (K i) hp)

theorem mono (h : Dynamics r k n ρ p) (X : Source B P) (hp : 0 ≤ ρ X.val)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) (hle : s ⊆ t) :
    p X s ≤ p X t := by
  induction h with
  | emit y =>
    exact Set.indicator_le_indicator_of_subset hle (fun _ =>
      (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp hp).trace_nonneg).1) _
  | final room next ih => exact ih (channel_positive X.property.1 hp)
  | reset σ hh h₀ next ih =>
    exact mul_le_mul_of_nonneg_left (ih hh)
      (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp hp).trace_nonneg).1
  | branch μ K hi h₀ hq next ih =>
    exact integral_mono (hq X s hs) (hq X t ht) fun i => ih i (instrument_positive (K i) hp)

end Dynamics
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
