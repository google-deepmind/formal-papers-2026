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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshFourth
public import Papers.quantum_learning_and_measurement.LearnBridgeFockEquivalence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Tail and operational error of the prescribed least fourth-power fit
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

variable {S : Finset ℤ}

open scoped Classical in
/-- `penalty` is given by `C + 8 * (C + (Fintype.card ι:ℝ)^2)`. -/
def penalty (ι : Type) [Fintype ι] (C : ℝ) :=
  C + 8 * (C + (Fintype.card ι:ℝ)^2)

open scoped Classical in
theorem penalty_nn (ι : Type) [Fintype ι] (hc : 0 ≤ C) : 0 ≤ penalty ι C := by
  unfold penalty
  positivity

open scoped Classical in
theorem fit_inside (F : Table S ι) (hm : 0 ≤ M) (hp : Moment P s)
    (hs : 0 < s) (hd : 0 < δ) (hc : 0 ≤ C) (hl : F.residual P ≤ C * δ ^ 4) (i j : ι) :
    ∑ n ∈ S, ‖P.mode i j n - (fit F hm s δ).val.mode i j n‖^4 ≤
      16 * (penalty ι C * δ^4) := by
  obtain ⟨X,hx,_,he⟩ := approximate hp hs hd
  have hv := (fit_minimal F hm hx).trans ((transfer F (he 4 (by decide))).trans
    (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) (by norm_num : (0:ℝ) ≤ 8)))
  refine (F.distance P _ i j).trans ((mul_le_mul_of_nonneg_left (add_le_add hl hv)
    (by norm_num : (0:ℝ) ≤ 8)).trans ?_)
  have hz := mul_nonneg (penalty_nn ι hc) (pow_nonneg hd.le 4)
  unfold penalty at *
  linarith

variable (F : Table (frame J) ι)

open scoped Classical in
theorem fit_close (hm : 0 ≤ M) (hp : Moment P s) (hs : 0 < s)
    (hd : Design (order s) δ J) (hc : 0 ≤ C) (he : F.residual P ≤ C * δ ^ 4) :
    P.Close (fit F hm s δ).val 4 (factor M s (penalty ι C) * δ) := by
  let Q := fit F hm s δ
  intro i j S
  let g := fun n => ‖P.mode i j n - Q.val.mode i j n‖^4
  have h₁ : ∑ n ∈ S ∩ frame J, g n ≤ 16*(penalty ι C*δ^4) :=
    (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := S))
      (fun _ _ _ => by unfold g; positivity)).trans (fit_inside F hm hp hs hd.accuracy hc he i j)
  have h₂ : ∑ n ∈ S \ frame J, g n ≤ 16*(32*M*geom (order s))^4 * δ^4 :=
    outside_pair hp Q.prop.1 hs hd (fun _ hn => (mem_sdiff.mp hn).2) i j
  change ∑ n ∈ S, g n ≤ _
  rw [← sum_inter_add_sum_sdiff S (frame J),mul_pow]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (factor_bound _ _ (penalty_nn ι hc)) (by positivity)

open scoped Classical in
theorem predict (G : ℝ) (hm : 0 ≤ M) (hp : Moment P s) (hs : 0 < s)
    (hd : Design (order s) δ J) (hc : 0 ≤ C) (he : F.residual P ≤ C * δ ^ 4) :
    Wick.During.distance G P (fit F hm s δ).val ≤ Table.charge M G s (penalty ι C) * δ := by
  have hx := hd.accuracy
  have hf := zero_le_one.trans (factor_one M s (penalty_nn ι hc))
  refine (Wick.During.operational_four (D := id) G (fit_close F hm hp hs hd hc he)
      (by decide) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hx.le


end Mesh
end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
