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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshCollect

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rounding any positive spectrum preserves the weighted trace constraint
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

open scoped Classical in
/-- `roundedKernel` is given by `clipped R h (fun a w => wave (-a) t * P.entry i j w)`. -/
def roundedKernel (P : Spectrum ι M) (R h : ℝ) (i j : ι) (t : ℝ) :=
  clipped R h (fun a w => wave (-a) t * P.entry i j w)

open scoped Classical in
theorem roundedKernel_int (P : Spectrum ι M) (R : ℝ) (hh : 0 < h) (i j : ι) (t : ℝ) :
    Integrable (roundedKernel P R h i j t) P.ν :=
  clipped_int hh _ fun _ => (P.entry_int i j).const_mul _

open scoped Classical in
theorem round (hp : Moment P s) (hs : 0 < s) (R : ℝ) (hh : 0 < h) :
    ∃ X ∈ feasible (sites R h) ι M s,
      ∀ i j t, covariance X i j t = ∫ w, roundedKernel P R h i j t w ∂P.ν := by
  choose X hx he using fun a : sites R h => block P (cell R h a.val)
  refine ⟨X,?_,?_⟩
  · change (∑ a : sites R h, profile s a.val * energy (X a)) ≤ _
    have hf (x : ℝ) : Integrable (fun _ => profile s x) P.ν := integrable_const _
    have hm (a : sites R h) : profile s a.val * energy (X a) =
        ∫ _ in cell R h a.val, profile s a.val ∂P.ν := by
      rw [hx,setIntegral_const,smul_eq_mul,mul_comm]
    simp_rw [hm]
    rw [collect hh R hf]
    refine (integral_mono (clipped_int hh R hf) hp.integrable ?_).trans hp.bound
    intro w
    unfold clipped
    split
    · exact snap_profile hh hs _
    exact zero_le_one.trans (profile_one s w)
  intro i j t
  unfold covariance roundedKernel
  simp_rw [he,← integral_const_mul]
  exact collect hh R (fun a => (P.entry_int i j).const_mul (wave (-a) t))


end Mesh
end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
