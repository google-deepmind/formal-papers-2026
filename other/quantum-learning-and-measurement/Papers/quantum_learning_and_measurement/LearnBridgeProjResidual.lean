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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The full leakage estimate including the first band and rough moment classes
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

open scoped Classical in
/-- `residual` is given by `field P ℓ - project s (field P ℓ)`. -/
def residual (s : ℝ) (P : Spectrum ι M) (ℓ : ℕ) : Index ℓ → Feature ι :=
  field P ℓ - project s (field P ℓ)

open scoped Classical in
theorem residual_bound (F H : Index ℓ → Feature ι) (hh : ∀ a, project s H a = H a) :
    ∑ i, ‖F i - project s F i‖ ≤ (1+4*amplification s) * ∑ a, ‖(F-H) a‖ := by
  have he (i : Index ℓ) : F i - project s F i = (F-H) i - project s (F-H) i := by
    rw [project_sub,Pi.sub_apply,Pi.sub_apply,hh]
    abel
  simp_rw [he]
  refine (sum_le_sum fun i _ => norm_sub_le _ _).trans ?_
  rw [sum_add_distrib,add_mul,one_mul]
  exact add_le_add le_rfl (project_total s _)

open scoped Classical in
theorem guess [Nonempty ι] (hp : Moment P s) (hs : 0 < s) (ℓ : ℕ) :
    ∃ H : Index ℓ → Feature ι, (∀ a, project s H a = H a) ∧
      (
        ∑ i, ‖(field P ℓ-H) i‖ ≤ (32*M + Leak.scale ι M s) / dyad ℓ s) := by
  have hm := P.nonneg
  have hc := Leak.scale_nonneg ι hm s
  have hb := dyad_pos ℓ s
  by_cases h : Active s ℓ
  · refine ⟨fun a => Leak.stencil P s a.val,?_,?_⟩
    · intro a
      exact project_stencil hp h a
    have he : ∀ n, ‖target P n - Leak.stencil P s n‖ ≤
        near (target P n) (Leak.stencil P s n) :=
      fun n => le_mul_of_one_le_left (norm_nonneg _) (traceFactor_one ι)
    refine (sum_le_sum fun i _ => he i.val).trans ?_
    refine (subsum ℓ (fun n => near (target P n) (Leak.stencil P s n))
      (fun _ => near_pos _ _)).trans ((Leak.band hp hs h.2).trans ?_)
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hb.le
  refine ⟨0,fun a => project_zero h _ a,?_⟩
  rw [sub_zero]
  have he : dyad ℓ (Bands.order s) = dyad ℓ s := by
    by_cases hv : 1 < s
    · have : ℓ = 0 := Classical.byContradiction fun hℓ => h ⟨hv,hℓ⟩
      rw [this,dyad_zero,dyad_zero]
    rw [Bands.order,min_eq_left (not_lt.mp hv)]
  refine (field_norm hp hs ℓ).trans ?_
  rw [he]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hc) hb.le

open scoped Classical in
/-- `residualCost` is given by `Original.dimension ι * (1+4*amplification s) * (32*M + Leak.scale
ι M s)`. -/
def residualCost (ι : Type) [Fintype ι] (M s : ℝ) :=
  Original.dimension ι * (1+4*amplification s) * (32*M + Leak.scale ι M s)

open scoped Classical in
theorem leak [Nonempty ι] (hp : Moment P s) (hs : 0 < s) (ℓ : ℕ) :
    ∑ a, Original.size (residual s P ℓ a) ≤ residualCost ι M s / dyad ℓ s := by
  obtain ⟨H,hh,he⟩ := guess hp hs ℓ
  have hd : 0 ≤ Original.dimension ι := Real.sqrt_nonneg _
  have ha := amp_nn s
  refine (sum_le_sum fun a _ => Original.size_upper (residual s P ℓ a)).trans ?_
  rw [← mul_sum,residualCost,mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((residual_bound (field P ℓ) H hh).trans
    (mul_le_mul_of_nonneg_left he (by positivity))) hd


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
