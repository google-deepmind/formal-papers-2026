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

public import Papers.quantum_learning_and_measurement.ResetBridgeReuseBlock
public import Papers.quantum_learning_and_measurement.ResetBridgeLocalize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The class of downstream experiments and reparametrization by a local curve
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

open scoped Kronecker
open Precision

variable {α ι Ω : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype Ω]
  {L : Set (List ℕ)} {l : List ℕ} {P : Ω → Mat n → ℝ}


/-- `Downstream` is given by `Laboratory V id L P`. -/
def Downstream (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (P : Ω → Mat n → ℝ) :=
  Laboratory V id L P

/-- `Paths` is given by `∀ l ∈ L, (∀ i ∈ l, 0 < i) ∧ weight b l ≤ w`. -/
def Paths (b : ℕ) (L : Set (List ℕ)) (w : ℝ) :=
  ∀ l ∈ L, (∀ i ∈ l, 0 < i) ∧ weight b l ≤ w

theorem Paths.permits (h : Paths b L w) (hl : l ∈ L) : (l.sum:ℝ) ≤ w :=
  (weight_ge b l).trans (h _ hl).2

omit [Nonempty n] in
theorem restrict {U : Mat n → Mat α} (h : Declared.Protocol (blocks V id) Ω L U P)
    (f : ℝ → Mat n) :
    Declared.Protocol (blocks V f) Ω L (U ∘ f) (fun y => P y ∘ f) := by
  induction h with
  | measure _ hl hh => exact .measure _ hl hh
  | process hc _ ih => exact .process hc ih
  | step i hy _ ih =>
    obtain ⟨C,ht,rfl⟩ := hy
    exact .step i ⟨C,ht,rfl⟩ ih

omit [Nonempty n] in
theorem Downstream.restrict (h : Downstream V L P) (f : ℝ → Mat n) :
    Laboratory V f L (fun y => P y ∘ f) := by
  obtain ⟨α,_,_,Z,hz,ht,hP⟩ := h
  exact ⟨α,inferInstance,inferInstance,Z,hz,ht,Reuse.restrict hP f⟩

omit [Nonempty n] in
theorem protocol_diff {U : Mat n → Mat α} (h : Declared.Protocol (blocks V id) Ω L U P)
    {f : ℝ → Mat n} (hf : HasDerivAt f D t) (hu : DifferentiableAt ℝ (U ∘ f) t)
    (y : Ω) : DifferentiableAt ℝ (P y ∘ f) t := by
  induction h with
  | @measure α _ _ _ X H _ _ =>
    exact (hasDerivAt_rp hu.hasDerivAt (H y)).differentiableAt
  | @process α ι _ _ _ A _ _ C S X P hc _ ih =>
    exact (HasDerivAt.fun_sum fun i _ => (ih i
      ((C i).map.toContinuousLinearMap.differentiableAt.comp t hu)).hasDerivAt).differentiableAt
  | step i hy _ ih =>
    obtain ⟨C,_,rfl⟩ := hy
    have hC := C.map.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (copies_derivative hf i)
    exact ih (Archive.tensor_derivative hu.hasDerivAt hC).differentiableAt

omit [Nonempty n] in
theorem Downstream.continuous (h : Downstream V L P) (X Y : Mat n) (y : Ω) :
    Continuous (P y ∘ blend X Y) := by
  obtain ⟨_,_,_,_,_,_,hP⟩ := h
  exact continuous_iff_continuousAt.mpr fun s =>
    (protocol_diff hP (Archive.blend_derivative X Y s) (differentiableAt_const _) y).continuousAt

end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
