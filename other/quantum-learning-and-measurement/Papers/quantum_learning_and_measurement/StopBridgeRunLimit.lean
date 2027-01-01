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

public import Papers.quantum_learning_and_measurement.StopBridgeRunError

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

namespace Timing

variable {α u v a b : ℝ} {k g s j : ℕ} {ls : List ℕ}
open Filter Topology

variable {M : ℕ → ℕ} {L : ℕ → List ℕ} {U : ℕ → ℝ} {B : ℕ} {t : ℝ}

theorem log_limit (hm : Tendsto M atTop atTop) :
    Tendsto (fun n => Real.log (M n+1:ℝ) / M n) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => (M n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hm)
  have hg := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hh
  simpa only [Function.comp_def,one_mul,pow_one,add_neg_cancel_right] using hg

theorem walk_limit (hα : 0 < α) (h1 : α ≤ 1) (hm : Tendsto M atTop atTop)
    (hu : ∀ᶠ n in atTop, 0 ≤ U n)
    (hl : ∀ᶠ n in atTop, (L n).length ≤ M n)
    (hb : ∀ᶠ n in atTop, ∀ j ∈ L n, j ≤ B)
    (ht : Tendsto (fun n => (U n + α * calls (L n)) / M n) atTop (𝓝 t)) :
    Tendsto (fun n => walk α (U n) (L n) / M n) atTop (𝓝 t) := by
  have hz := ht.add ((log_limit hm).const_mul (2*(B+1:ℝ)^2/α))
  rw [mul_zero,add_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hz ?_ ?_
  · filter_upwards [hu] with n hn
    exact div_le_div_of_nonneg_right (walk_lower hα.le h1 hn _) (by positivity)
  filter_upwards [hu,hl,hb] with n hn hlen hbound
  rw [← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ((walk_error hα h1 hn hbound).trans ?_) (by positivity)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by gcongr)) (by positivity)) _

/-- `fraction` is given by `precision p ks / ((p:ℝ)*((ks.length:ℝ)+1)^2)`. -/
def fraction (p : ℕ) (ks : List ℕ) :=
  precision p ks / ((p:ℝ)*((ks.length:ℝ)+1)^2)

theorem fraction_map (hp : 0 < p) (hk : k ≤ p) (hl : ls ≠ []) :
    fraction p (cuts p k ls) = (walk (ratio p k) 0 ls / calls ls)^2 := by
  have hh : ((cuts p k ls).length:ℝ)+1 = calls ls := by
    exact_mod_cast cuts_length hl p k
  rw [fraction,mapped hp hk hl,hh,div_pow,mul_div_mul_left _ _ (by positivity)]

theorem bounded_limit (hk : 0 < k) (hp : k ≤ p)
    (hm : Tendsto (fun n => calls (L n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, ∀ j ∈ L n, j ≤ B) :
    Tendsto (fun n => fraction p (cuts p k (L n))) atTop (𝓝 ((k:ℝ)/p)) := by
  have hp' := hk.trans_le hp
  have ht : Tendsto (fun n => ((0:ℝ) + ratio p k*calls (L n)) / calls (L n))
      atTop (𝓝 (ratio p k)) := by
    apply Filter.EventuallyEq.tendsto
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    rw [zero_add,mul_div_cancel_right₀ _ (by positivity)]
  have hw := walk_limit (ratio_pos hp' hk) (ratio_le hp' hp) hm
    (Eventually.of_forall (fun _ => le_rfl))
    (Eventually.of_forall (fun _ => Nat.le_add_left _ _)) hb ht
  have hn := hw.pow 2
  rw [show ratio p k^2 = (k:ℝ)/p from Real.sq_sqrt (by positivity)] at hn
  apply hn.congr'
  filter_upwards [hm.eventually_gt_atTop 0] with n hn'
  have he : L n ≠ [] := by
    intro he
    simp [he,calls] at hn'
  exact (fraction_map hp' hp he).symm

end Timing
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
