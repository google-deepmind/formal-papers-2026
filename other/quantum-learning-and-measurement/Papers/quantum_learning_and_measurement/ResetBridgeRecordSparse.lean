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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordKernel

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}

omit [Nonempty n] in
omit [Fintype J] [Fintype n] in
theorem Kernel.sparse [Finite J] [Finite n] (h : Kernel V μ G c) {q : Y → J → ℝ}
    (hq : ∀ j, Integrable (fun y => q y j) μ) :
    ∃ (m : ℕ) (f : Fin m → Y) (w : Fin m → ℝ),
      Packet V (restrictLaw G f w) (c ∘ f) ∧
      ∀ j, ∑ i, w i * q (f i) j = ∫ y, q y j ∂μ := by
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite n
  classical
  obtain ⟨ι,_,F,hF⟩ := span_tests V
  let g := fun y => Sum.elim (fun b : Fin k → ι => G (F ∘ b) y) (q y)
  have hg (i) : Integrable (fun y => g y i) μ := by
    cases i with
    | inl b => exact (h.law (F ∘ b) (fun j => hF.1 _)).2.1
    | inr j => exact hq j
  obtain ⟨m,f,w,hw,_,he⟩ := Block.Cubature.simultaneous (integrable_const (0:ℝ)) (q := g) hg
  refine ⟨m,f,w,h.packet hw hF (fun b => ?_),fun j => he (.inr j)⟩
  exact (he (.inl b)).trans (h.law _ (fun j => hF.1 _)).2.2

omit [Nonempty n] [IsProbabilityMeasure μ] in
theorem kernel_of_positive {H : Y → Mat (Fin k → n)} (hi : Integrable H μ)
    (hp : ∀ y, (H y).PosSemidef) (ht :
        _root_.Papers.quantum_learning_and_measurement.Phase.normalized V (∫ y, H y ∂μ))
    (hc : ∀ y, c y ≤ k)
    (hs : ∀ T S, (∀ i, proc V (T i)) → (∀ i, proc V (S i)) →
      ∀ y, (∀ i : Fin k, i.val < c y → T i = S i) →
        responses H T y = responses H S y) : Kernel V μ (responses H) c := by
  refine ⟨fun T hT => ⟨fun y => rp_nonneg (hp y) (tensor_psd _ (fun i => (hT i).1)), ?_⟩,
    fun y T m => response_slot _ T m,hc,hs⟩
  let L := (pairMap (tensor T)).toContinuousLinearMap
  have he : responses H T = fun y => L (H y) := funext fun _ => rp_comm _ _
  rw [he]
  refine ⟨L.integrable_comp hi,?_⟩
  rw [L.integral_comp_comm hi]
  change rp (tensor T) (∫ y, H y ∂μ) = 1
  rw [rp_comm,rp,ht T hT,Complex.one_re]

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
