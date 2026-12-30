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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateChoice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Conditional risk with the exact threshold minimum and the inverse square band weight
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0 : ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}
variable {steps : Fin (L + 1) → ℕ}

variable {X : Type} [Fintype X]

open scoped Classical in
/-- `factor` is given by `reportCost ι C + rejectionCost ι (large T ι v) p`. -/
def factor (T : Tuning M G) (ι : Type) [Fintype ι] (v C : ℝ) (p : ℕ) :=
  reportCost ι C + rejectionCost ι (large T ι v) p

open scoped Classical in
theorem factor_nn (T : Tuning M G) (ι : Type) [Fintype ι] (hv : 1 ≤ v)
    (hc : 0 ≤ C) (p : ℕ) : 0 ≤ factor T ι v C p :=
  add_nonneg (reportCost_nn ι hc)
    (rejectionCost_nn ι (by linarith [large_ge T ι hv]) p)

open scoped Classical in
theorem minimum (ht : 0 < t) (u : ℝ) (hp : 1 ≤ p) :
    t^p * fraction t u = min (t^p) (t^(p-1) * u) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [fraction,mul_min_of_nonneg _ _ (by positivity),mul_one,
    pow_succ,mul_assoc _ t (u/t),mul_div_cancel₀ _ ht.ne',Nat.succ_sub_one]

variable [Nonempty ι]

open scoped Classical in
theorem risk (T : Tuning M G) (hb : Valid B t h x N steps)
    (hg : Geometry P n U v h) (V : Feature ι) (hp : 1 ≤ p) (hc : 0 ≤ C) (ha : 0 ≤ a)
    (H : Law X) (f : X → Feature ι)
    (hf : H.avg (fun y => gap (f y) (target P n) ^ p) ≤ C * t ^ p + a) :
    (screen B T P n steps).avg (fun w =>
      H.avg (fun y => gap (decide B T v t V w (f y)) (target P n)^p)) ≤
      factor T ι v C p * (t^p / x^2 +
        min (t^p) (t^(p-1) * gap (target P n) U) + gap V U ^ p + a) := by
  simp_rw [decision,Law.add,Law.right]
  have ht := hb.accuracy
  have hh := (mul_le_mul_of_nonneg_left hf ((screen B T P n steps).nonneg
    fun w => mark_pos (final B T v t V w))).trans (reporting T hb hg V p hc ha)
  have he := dropped T hb hg V hp
  refine (add_le_add hh he).trans ?_
  rw [factor,add_mul,← minimum ht _ hp]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (rejectionCost_nn ι (by linarith [large_ge T ι hg.lower]) p))
  rw [add_assoc (t^p/x^2)]
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right ha)


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
