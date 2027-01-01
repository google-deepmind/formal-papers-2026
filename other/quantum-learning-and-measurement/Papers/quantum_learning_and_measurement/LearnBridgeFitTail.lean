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

public import Papers.quantum_learning_and_measurement.LearnBridgeModeFit
public import Papers.quantum_learning_and_measurement.LearnBridgeBandCutoff
public import Papers.quantum_learning_and_measurement.LearnBridgeWickMetric

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Accuracy of the finite-line fit for the complete sequence and every bounded receiver
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Bands

variable {j J K : ℕ} {σ B A L ε δ C : ℝ} {S : Finset ℤ}
  {P Q : Spectrum ι M}



open scoped Classical in
theorem Moment.outside (h : Moment P s) (hs : 0 < s)
    (hd : Design (order s) δ J) (hS : ∀ n ∈ S, n ∉ frame J) (i j : ι) :
    ∑ n ∈ S, ‖P.mode i j n‖^4 ≤ (32*M*geom (order s))^4 * δ^4 := by
  have hM := P.nonneg
  have hp := geom_pos hd.positive
  have hk := dyad_pos J (order s)
  refine ((h.group hs).tail_four hd.positive (by positivity) J hS i j).trans ?_
  rw [← mul_pow,div_eq_mul_one_div]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hd.tail (by positivity)) _

open scoped Classical in
theorem outside_pair (h : Moment P s) (hq : Moment Q s) (hs : 0 < s)
    (hd : Design (order s) δ J) (hS : ∀ n ∈ S, n ∉ frame J) (i j : ι) :
    ∑ n ∈ S, ‖P.mode i j n - Q.mode i j n‖^4 ≤
      16*(32*M*geom (order s))^4 * δ^4 := by
  refine (sum_le_sum fun n _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4).trans
      (Samples.add_four _ _)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  linarith [h.outside hs hd hS i j,hq.outside hs hd hS i j]

open scoped Classical in
/-- `factor` is given by `1 + 16*(C + (32*M*geom (order s))^4)`. -/
def factor (M s C : ℝ) := 1 + 16*(C + (32*M*geom (order s))^4)

open scoped Classical in
theorem factor_one (M s : ℝ) (hC : 0 ≤ C) : 1 ≤ factor M s C :=
  le_add_of_nonneg_right (by positivity)

open scoped Classical in
theorem factor_bound (M s : ℝ) (hC : 0 ≤ C) :
    16*C + 16*(32*M*geom (order s))^4 ≤ (factor M s C)^4 := by
  have h := factor_one M s hC
  refine le_trans (b := factor M s C) ?_ (le_self_pow₀ h (by decide))
  unfold factor
  linarith

namespace Table

variable (F : Table (frame J) ι)

open scoped Classical in
theorem close (hM : 0 ≤ M) (h : Moment P s) (hs : 0 < s)
    (hd : Design (order s) δ J) (hC : 0 ≤ C) (he : F.residual P ≤ C * δ ^ 4) :
    P.Close (F.fit hM s (C*δ^4)).val 4 (factor M s C * δ) := by
  let Q := F.fit hM s (C*δ^4)
  intro i j S
  let g := fun n => ‖P.mode i j n - Q.val.mode i j n‖^4
  have h₁ : ∑ n ∈ S ∩ frame J, g n ≤ 16*(C*δ^4) :=
    (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := S))
      (fun i _ _ => by unfold g; positivity)).trans (F.fit_distance hM h he i j)
  have h₂ : ∑ n ∈ S \ frame J, g n ≤ 16*(32*M*geom (order s))^4 * δ^4 :=
    outside_pair h Q.prop.1 hs hd (fun _ hn => (mem_sdiff.mp hn).2) i j
  change ∑ n ∈ S, g n ≤ _
  rw [← sum_inter_add_sum_sdiff S (frame J),mul_pow]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (factor_bound _ _ hC) (by positivity)

open scoped Classical in
/-- `charge` is given by `1 + Wick.Receiver.scale 4 M G * factor M s C`. -/
def charge (M G s C : ℝ) := 1 + Wick.Receiver.scale 4 M G * factor M s C

open scoped Classical in
theorem charge_one (M G s : ℝ) (hC : 0 ≤ C) : 1 ≤ charge M G s C :=
  le_add_of_nonneg_right (mul_nonneg (Wick.Receiver.scale_nonneg _ _ (by decide))
    (zero_le_one.trans (factor_one _ _ hC)))

open scoped Classical in
theorem accuracy (G : ℝ) (hM : 0 ≤ M) (h : Moment P s) (hs : 0 < s)
    (hd : Design (order s) δ J) (hC : 0 ≤ C) (he : F.residual P ≤ C * δ ^ 4) :
    Wick.metric G P (F.fit hM s (C*δ^4)).val ≤ charge M G s C * δ := by
  have hx := hd.accuracy
  have hf := zero_le_one.trans (factor_one M s hC)
  refine (Wick.metric_four G (F.close hM h hs hd hC he) (by decide) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hx.le


end Table
end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
