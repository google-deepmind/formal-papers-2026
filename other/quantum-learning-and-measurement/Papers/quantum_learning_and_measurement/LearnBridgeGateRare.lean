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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Small-signal probability combining the logarithmic tilt and weighted tails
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

open scoped Classical in
theorem lift_proxy (hp : Proxy B C q w r) (hc : 1 ≤ v) (hq : q ≤ v * u) :
    Proxy B (C*v) u w r := by
  have hv := zero_lt_one.trans_le hc
  have hC := zero_lt_one.trans_le hp.one
  refine ⟨one_le_mul_of_one_le_of_one_le hp.one hc,hp.nonneg,
    hp.weight.trans (le_mul_of_one_le_right hC.le hc),?_,?_⟩
  · refine hp.variance.trans ?_
    rw [mul_assoc,mul_add v]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (le_mul_of_one_le_left B.rho_nonneg hc) hq) hC.le
  rw [mul_assoc]
  have he := mul_le_mul_of_nonneg_left hq hC.le
  exact hp.rare.imp (fun h => ⟨h.1,h.2.trans he⟩) (fun h => h.trans he)

open scoped Classical in
theorem rare (hp : Proxy B C q w r) (hb : Budget B h t R D k)
    (hu : 0 ≤ u) (hu' : u ≤ t) (hq : q ≤ h + u) (ho : h = 0 → w = 1) :
    (shots B r k).avg (fun z => mark (2*(4*C*t) < w*|raw B z - r.val|)) ≤
      2 * (Real.exp (-R) + u/t) := by
  have ht := hb.accuracy
  have hA := zero_lt_one.trans_le hp.one
  have h1 := hp.one
  have hR := hb.rate_pos
  have hm : 0 < k*B.κ*t := zero_lt_one.trans_le hb.trials
  rcases hb.baseline.eq_or_lt with hh | hh
  · rw [← hh,zero_add] at hq
    have hw := ho hh.symm
    have hr : r.val ≤ C*q := hp.rare.elim And.right (fun h => r.property.2.trans (hw ▸ h))
    obtain ⟨x,hx,hρ,hu'',he⟩ := tilt ht B.rho_nonneg hu hR.le hb.trials hb.log
    simp_rw [hw,one_mul]
    refine (raw_tail hb.pos hx ?_).trans ?_
    · have he' := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx)
      have h₀ := mul_le_mul_of_nonneg_right (hr.trans (mul_le_mul_of_nonneg_left hq hA.le)) he'
      linarith [mul_le_mul_of_nonneg_left hu'' hA.le,mul_le_mul_of_nonneg_right h1 ht.le]
    gcongr
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) he
    linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hm.le hx),mul_nonneg hm.le hx]
  refine (quadratic hp ht hR.le hb.trials ?_ ?_).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg hu ht.le)) (by norm_num))
  · apply le_of_mul_le_mul_right _ ht
    linarith [hb.leak hh,mul_pos hR hh]
  linarith [hb.leak hh,hb.noise,mul_le_mul_of_nonneg_left
    (hq.trans (add_le_add_right hu' h)) hR.le]


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
