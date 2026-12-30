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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshSearch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace measure of an arbitrary finite family of Gram factors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum

variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

variable (X : Grid A ι)

open scoped Classical in
/-- `law` is given by `∑ a : A, ENNReal.ofReal (energy (X a)) • Measure.dirac a.val`. -/
def law : Measure ℝ :=
  ∑ a : A, ENNReal.ofReal (energy (X a)) • Measure.dirac a.val

open scoped Classical in
theorem discrete : DiscreteLaw (law X) := by
  let b := (Fintype.equivFin (↥A)).symm
  refine ⟨_,fun i => (b i).val,fun i => energy (X (b i)),fun _ => energy_nn _,?_⟩
  exact (b.sum_comp (fun a : A => ENNReal.ofReal (energy (X a)) • Measure.dirac a.val)).symm

open scoped Classical in
instance finite : IsFiniteMeasure (law X) where
  measure_univ_lt_top := by
    unfold law
    rw [sum_apply]
    exact ENNReal.sum_lt_top.mpr fun _ _ => by simp

open scoped Classical in
theorem integrate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) :
    (∫ x, f x ∂law X) = ∑ a : A, energy (X a) • f a.val := by
  unfold law
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  exact sum_congr rfl fun _ _ => by
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (energy_nn _)]

open scoped Classical in
theorem ae {f : ℝ → Prop} (hf : ∀ a, 0 < energy (X a) → f a.val) :
    ∀ᵐ w ∂law X, f w := by
  rw [ae_iff,law,sum_apply]
  refine sum_eq_zero fun a _ => ?_
  rcases eq_or_lt_of_le (energy_nn (X a)) with he|hp
  · simp [← he]
  simp [Measure.dirac_apply,hf a hp]

open scoped Classical in
theorem mass (s : ℝ) : (law X).real Set.univ ≤ burden s X := by
  have hv := integrate X (fun _ => (1:ℝ))
  simp only [integral_const,smul_eq_mul,mul_one] at hv
  exact hv.le.trans (energy_le X s)

open scoped Classical in
theorem moment (s : ℝ) : (∫ w, profile s w ∂law X) = burden s X := by
  rw [integrate]
  exact sum_congr rfl fun _ _ => mul_comm _ _


end Mesh
end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
