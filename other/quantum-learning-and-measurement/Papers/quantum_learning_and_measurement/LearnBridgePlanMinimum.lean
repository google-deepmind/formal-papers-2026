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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanMeasured

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A measurable finite-record choice of the minimizing positive masses
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

namespace Book
variable (R : Book ι M G)

open scoped Classical in
/-- Abbreviation for `Mesh.mesh M R.s R.δ`. -/
abbrev lattice := Mesh.mesh M R.s R.δ

open scoped Classical in
/-- `criterion` is given by `∑ l : Fin (R.J+1), ∑ a : Project.Index l.val, Gate.gap (R.guess (w l)
a) (fun i : Dark.Index ι => Mesh.coefficient X i.2.1 i.2.2 (signed a.val i.1)) ^ p`. -/
def criterion (p : ℕ) (w : R.Record) (X : Mesh.Grid R.lattice ι) :=
  ∑ l : Fin (R.J + 1), ∑ a : Project.Index l.val,
    Gate.gap (R.guess (w l) a) (fun i : Dark.Index ι =>
      Mesh.coefficient X i.2.1 i.2.2 (signed a.val i.1)) ^ p

open scoped Classical in
theorem continuous_criterion (p : ℕ) (w : R.Record) :
    Continuous (R.criterion p w) := by
  unfold criterion Gate.gap Original.size
  simp only [Pi.sub_apply]
  refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => ?_
  exact (Continuous.sqrt (continuous_finsetSum _ fun _ _ =>
    ((continuous_const.sub (Mesh.continuous_coefficient _ _ _ _)).norm).pow _)).pow _

open scoped Classical in
theorem criterion_eq (p : ℕ) (w : R.Record) {X : Mesh.Grid R.lattice ι}
    (hx : X ∈ Mesh.feasible _ ι M R.s) :
    R.criterion p w X = R.score (Mesh.realization hx).val p w := by
  have he (n : ℤ) : target (Mesh.realization hx).val n =
      (fun i : Dark.Index ι => Mesh.coefficient X i.2.1 i.2.2 (signed n i.1)) := by
    funext i
    exact Mesh.mode_eq hx _ _ _
  simp only [criterion,score,residual,he]

open scoped Classical in
/-- `solution` is given by `Mesh.realization (Mesh.minimize hm R.s (R.continuous_criterion p
w)).choose_spec.1`. -/
def solution (hm : 0 ≤ M) (p : ℕ) (w : R.Record) : Model ι M R.s :=
  Mesh.realization (Mesh.minimize hm R.s (R.continuous_criterion p w)).choose_spec.1

open scoped Classical in
theorem supported (hm : 0 ≤ M) (p : ℕ) (w : R.Record) :
    ∀ᵐ x ∂(R.solution hm p w).val.ν, x ∈ R.lattice :=
  Mesh.supported _

open scoped Classical in
theorem minimal (hm : 0 ≤ M) (p : ℕ) (w : R.Record) {X : Mesh.Grid R.lattice ι}
    (hx : X ∈ Mesh.feasible _ ι M R.s) :
    R.score (R.solution hm p w).val p w ≤ R.score (Mesh.realization hx).val p w := by
  rw [solution,← criterion_eq,← criterion_eq]
  exact (Mesh.minimize hm R.s (R.continuous_criterion p w)).choose_spec.2 X hx


end Book

end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
