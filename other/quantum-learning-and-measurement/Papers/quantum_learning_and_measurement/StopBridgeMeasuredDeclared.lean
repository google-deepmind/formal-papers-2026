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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredPaths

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
namespace Schedules
open QuantumLearning.Reset.Precision
variable {I : Type} {Q : I → Submodule ℝ (E → ℝ)} {S : Set (List I)} {i : I}
  {B : Declared.Blocks I E} [DecidableEq α]
/-- Each possible fresh output is normalized and lies in a fixed space
of scalar functions for its declared label. -/
structure Model (B : Declared.Blocks I E) (Q : I → Submodule ℝ (E → ℝ)) : Prop where
  /-- `Model.rank` has type `∀ i, (Q i).FG`. -/
  rank : ∀ i, (Q i).FG
  /-- `Model.valid` in the companion construction. -/
  valid : ∀ i {β : Type} [Fintype β] [DecidableEq β] {Y : E → Mat β}, B i β Y →
    (∀ x, (Y x).PosSemidef) ∧ (∀ x, (Y x).trace = 1) ∧ Contains (Q i) Y

theorem response (h : Declared.Protocol B Ω S X P) (hm : Model B Q)
    (hx : Contains W X) (y : Ω) : P y ∈ along Q W S := by
  induction h generalizing W with
  | measure Z hl hh => exact terminal Q W hl (hx.read _)
  | @process α J _ _ _ A _ _ C t X P hc _ ih =>
    change (fun x => ∑ i, P i y x) ∈ _
    rw [show (fun x => ∑ i, P i y x) = ∑ i, P i y by funext x; rw [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun i _ => ih i (hx.push (C i))
  | step i hy _ ih => exact advance Q W _ i (ih (hx.tensor (hm.valid i hy).2.2))

theorem scale (h : Declared.Protocol B Ω S X P) (k : ℝ) :
    Declared.Protocol B Ω S (fun x => k • X x) (fun y x => k * P y x) := by
  induction h with
  | @measure α _ _ S X H hl hh =>
    have he : (fun y x => k * rp (H y) (X x)) =
        (fun y x => rp (H y) (k • X x)) :=
      funext fun y => funext fun x => (map_smul (pairMap (H y)) k (X x)).symm
    rw [he]
    exact .measure _ hl hh
  | process hc _ ih =>
    rw [marginal_scale]
    refine .process hc fun i => ?_
    rw [push_scale]
    exact ih i
  | step i hy _ ih =>
    refine .step i hy ?_
    simp only [smul_kronecker]
    exact ih

theorem distribution (h : Declared.Protocol B Ω S X P)
    (hm : Model B Q) (hx : ∀ x, (X x).PosSemidef) : Distribution X P := by
  induction h with
  | measure _ hl hh => exact Distribution.read hh hx
  | @process α J _ _ _ A _ _ C t X P hc _ ih =>
    exact Distribution.process hc fun i => ih i fun x => (C i).push_psd (hx x)
  | step i hy _ ih =>
    obtain ⟨hp,ht,_⟩ := hm.valid i hy
    exact Distribution.preset ht (ih fun x => (hx x).kronecker (hp x))

end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
