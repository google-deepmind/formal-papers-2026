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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshAccuracy
public import Papers.quantum_learning_and_measurement.LearnBridgeFitTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact fourth-power minimization on a prescribed frequency mesh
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

variable {S : Finset ℤ} (F : Table S ι)

open scoped Classical in
/-- `fourth` is given by `∑ n : S, ∑ i, ∑ j, ‖F n i j - coefficient X i j n‖^4`. -/
def fourth (X : Grid A ι) :=
  ∑ n : S, ∑ i, ∑ j, ‖F n i j - coefficient X i j n‖^4

open scoped Classical in
theorem fourth_continuous (A : Finset ℝ) : Continuous (fourth (A := A) F) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ =>
      ((continuous_const.sub (continuous_coefficient _ _ _ _)).norm).pow _

open scoped Classical in
theorem fourth_eq {X : Grid A ι} (hx : X ∈ feasible A ι M s) :
    fourth F X = F.residual (realization hx).val := by
  simp only [fourth,Table.residual,mode_eq]

open scoped Classical in
/-- `fit` is given by `realization (minimize hm s (fourth_continuous F (mesh M s
δ))).choose_spec.1`. -/
def fit (hm : 0 ≤ M) (s δ : ℝ) : Model ι M s :=
  realization (minimize hm s (fourth_continuous F (mesh M s δ))).choose_spec.1

open scoped Classical in
theorem fit_supported (hm : 0 ≤ M) (s δ : ℝ) :
    ∀ᵐ w ∂(fit F hm s δ).val.ν, w ∈ mesh M s δ :=
  supported _

open scoped Classical in
theorem fit_minimal (hm : 0 ≤ M) {X : Grid (mesh M s δ) ι}
    (hx : X ∈ feasible _ ι M s) :
    F.residual (fit F hm s δ).val ≤ F.residual (realization hx).val := by
  rw [fit,← fourth_eq,← fourth_eq]
  exact (minimize hm s (fourth_continuous F (mesh M s δ))).choose_spec.2 X hx

open scoped Classical in
theorem sum_close (h : P.Close Q 4 δ) (S : Finset ℤ) :
    ∑ n : S, ∑ i, ∑ j, ‖P.mode i j n - Q.mode i j n‖^4 ≤
      (Fintype.card ι:ℝ)^2 * δ^4 := by
  rw [sum_comm]
  refine le_trans (b := ∑ _ : ι, ∑ _ : ι, δ^4) (sum_le_sum fun i _ => ?_) ?_
  · rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    simpa only [← sum_coe_sort S] using h i j S
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact (by ring : (Fintype.card ι:ℝ) * (Fintype.card ι * δ^4) = (Fintype.card ι:ℝ)^2 * δ^4).le

open scoped Classical in
theorem transfer (h : P.Close Q 4 δ) :
    F.residual Q ≤ 8 * (F.residual P + (Fintype.card ι:ℝ)^2 * δ^4) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_close h S))
    (by norm_num : (0:ℝ) ≤ 8))
  simp only [Table.residual,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun n _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [norm_sub_rev (F n i j) (P.mode i j n)]
  exact Table.sub_four (F n i j) (Q.mode i j n) (P.mode i j n)


end Mesh
end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
