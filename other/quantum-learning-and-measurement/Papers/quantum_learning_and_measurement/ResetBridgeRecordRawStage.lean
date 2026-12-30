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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordBinding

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
open scoped ENNReal

variable {T : Type} [MeasurableSpace T] {p : Mat n → Measure T} {d : T → Model V}

namespace RawTest

variable (M : RawTest V k Y)

/-- `lawAt` is given by `M.law.reference.withDensity (fun y => ENNReal.ofReal (responses M.clean T
y))`. -/
def lawAt (T : Batch n k) :=
  M.law.reference.withDensity (fun y => ENNReal.ofReal (responses M.clean T y))

omit [Nonempty n] in
theorem lawAt_apply {T : Batch n k} (ht : ∀ i, proc V (T i)) {s : Set Y} (hs : MeasurableSet s) :
    M.lawAt T s = ENNReal.ofReal (rp (M.op s) (tensor T)) := by
  obtain ⟨hg,hi,_⟩ := M.kernel.law T ht
  rw [lawAt,withDensity_apply _ hs,← M.recover T hs,
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Filter.Eventually.of_forall hg)]

omit [Nonempty n] in
theorem lawAt_prob {T : Batch n k} (ht : ∀ i, proc V (T i)) :
    IsProbabilityMeasure (M.lawAt T) := by
  rw [isProbabilityMeasure_iff,M.lawAt_apply ht MeasurableSet.univ,rp,M.total T ht,
    Complex.one_re,ENNReal.ofReal_one]

omit [Nonempty n] in
theorem law_unique (p : Mat n → Measure Y)
    (hp : ∀ X, proc V X → ∀ s, MeasurableSet s →
      p X s = ENNReal.ofReal (rp (M.op s) (copies k X))) (hx : proc V X) :
    p X = M.lawAt (same k X) := by
  ext s hs
  rw [hp X hx _ hs,M.lawAt_apply (T := same k X) (fun _ => hx) hs]
  rfl

omit [Nonempty n] in
theorem learner (hk : k ≤ R) (hc : ∀ y, M.used y ≤ N)
    (K : Mat n → ProbabilityTheory.Kernel Y T)
    (hn : ∀ y, Learner V R T (N - M.used y) (fun X => K X y)) :
    Learner V R T N (fun X => (M.lawAt (same k X)).bind (K X)) :=
  M.kernel.learner hk hc K hn

omit [Nonempty n] in
theorem actual (p : Mat n → Measure Y)
    (hp : ∀ X, proc V X → ∀ s, MeasurableSet s →
      p X s = ENNReal.ofReal (rp (M.op s) (copies k X)))
    (hk : k ≤ R) (hc : ∀ y, M.used y ≤ N)
    (K : Mat n → ProbabilityTheory.Kernel Y T)
    (hn : ∀ y, Learner V R T (N - M.used y) (fun X => K X y)) :
    Learner V R T N (fun X => (p X).bind (K X)) := by
  refine .record hk M.kernel hc ?_ hn
  intro X hx _ hs
  rw [M.law_unique p hp hx]
  obtain ⟨hg,hi,_⟩ := M.kernel.law (same k X) (fun _ => hx)
  exact bind_real hg hi (K X) (fun y => (hn y).prob hx) hs

end RawTest

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
