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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkProxy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Screening a small residual, uniformly down to zero background
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

variable {D : ℝ}

open scoped Classical in
/-- Fields of `Budget` for screening a small residual, uniformly down to zero background:
`accuracy`, `baseline`, `unit`, `order`, `linear`, `noise`, `log`, `leak`. -/
structure Budget (B : BinaryDevice) (h t R D : ℝ) (k : ℕ) : Prop where
  /-- `Budget.accuracy` has type `0 < t`. -/
  accuracy : 0 < t
  /-- `Budget.baseline` has type `0 ≤ h`. -/
  baseline : 0 ≤ h
  /-- `Budget.unit` has type `1 ≤ D`. -/
  unit : 1 ≤ D
  /-- `Budget.order` has type `D ≤ R`. -/
  order : D ≤ R
  /-- `Budget.linear` has type `D ≤ k*B.κ*t`. -/
  linear : D ≤ k*B.κ*t
  /-- `Budget.noise` has type `R*B.ρ ≤ k*B.κ*t^2`. -/
  noise : R*B.ρ ≤ k*B.κ*t^2
  /-- `Budget.log` has type `0 < B.ρ → R ≤ k*B.κ*t*rateLog t B.ρ`. -/
  log : 0 < B.ρ → R ≤ k*B.κ*t*rateLog t B.ρ
  /-- `Budget.leak` has type `0 < h → R*(t+h) ≤ k*B.κ*t^2`. -/
  leak : 0 < h → R*(t+h) ≤ k*B.κ*t^2

open scoped Classical in
theorem Budget.trials (hb : Budget B h t R D k) : 1 ≤ k*B.κ*t := hb.unit.trans hb.linear

open scoped Classical in
theorem Budget.pos (hb : Budget B h t R D k) : 0 < k := by
  rcases k.eq_zero_or_pos with hk | hk
  · have := hb.trials
    norm_num [hk] at this
  exact hk

open scoped Classical in
theorem Budget.rate_pos (hb : Budget B h t R D k) : 0 < R :=
  zero_lt_one.trans_le (hb.unit.trans hb.order)

open scoped Classical in
theorem Proxy.small (hp : Proxy B A q w p) (hb : Budget B h t R D k)
    (hu : 0 ≤ u) (hu' : u ≤ t) (hq : q ≤ h + u) :
    (shots B p k).avg (fun z => mark (2*(4*A*t) < w*|reading B z - p.val|)) ≤
      2 * (Real.exp (-R) + u/t) := by
  have ht := hb.accuracy
  have hA := zero_lt_one.trans_le hp.one
  have h1 := hp.one
  have hR := hb.rate_pos
  have hm : 0 < k*B.κ*t := zero_lt_one.trans_le hb.trials
  rcases hb.baseline.eq_or_lt with hh | hh
  · rw [← hh,zero_add] at hq
    rcases hp.rare with ⟨hw,hp⟩ | hw
    · obtain ⟨x,hx,hρ,hu'',he⟩ := tilt ht B.rho_nonneg hu hR.le hb.trials hb.log
      simp_rw [hw,one_mul]
      refine (reading_tail k hx ?_).trans ?_
      · have he' := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx)
        have h₀ := mul_le_mul_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_left hq hA.le)) he'
        linarith [mul_le_mul_of_nonneg_left hu'' hA.le,
          mul_le_mul_of_nonneg_right h1 ht.le]
      gcongr
      refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) he
      linarith [mul_le_mul_of_nonneg_right h1
        (mul_nonneg hm.le hx),mul_nonneg hm.le hx]
    have he (z : Outcomes k) : w*|reading B z - p.val| ≤ 2*(4*A*t) := by
      refine (mul_le_of_le_one_right hp.nonneg (reading_one B p z)).trans (hw.trans ?_)
      linarith [mul_le_mul_of_nonneg_left (hq.trans hu') hA.le,mul_pos hA ht]
    simp_rw [mark_no (not_lt_of_ge (he _)),Law.const]
    positivity
  refine (hp.quadratic ht hR.le hb.trials ?_ ?_).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg hu ht.le)) (by norm_num))
  · apply le_of_mul_le_mul_right _ ht
    linarith [hb.leak hh,mul_pos hR hh]
  linarith [hb.leak hh,hb.noise,mul_le_mul_of_nonneg_left
    (hq.trans (add_le_add_right hu' h)) hR.le]


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
