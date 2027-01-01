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

public import Papers.quantum_learning_and_measurement.LearnBridgeEscapeBand

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovery of local mass from one measured mode
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
variable {X : Type*} {P : X → Spectrum ι M} {a b d ε : ℝ}

open Spectrum

theorem nearest_band (w : ℝ) : ∃ n : ℤ, |w-Real.pi*n| ≤ Real.pi/2 := by
  let n := round (w/Real.pi)
  refine ⟨n,?_⟩
  have h := mul_le_mul_of_nonneg_left (abs_sub_round (w/Real.pi)) Real.pi_pos.le
  rw [← abs_of_pos Real.pi_pos,← abs_mul,abs_of_pos Real.pi_pos,mul_sub,
    mul_div_cancel₀ _ Real.pi_pos.ne'] at h
  exact h.trans_eq (by ring)

theorem Spectrum.local_power (P : Spectrum ι M)
    (h : ∀ x, |x| ≤ 1 + Real.pi / 2 → d ≤ taper x) (hn : |w - Real.pi * n| ≤ Real.pi / 2) :
    P.ν.real (Set.Icc (w-1) (w+1)) * d ≤ P.power n := by
  let S := Set.Icc (w-1) (w+1)
  have hs : MeasurableSet S := measurableSet_Icc
  have he (u : ℝ) : S.indicator (fun _ => d) u ≤ weight n u := by
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
      apply h
      obtain ⟨hl,hr⟩ := hu
      obtain ⟨ha,hb⟩ := abs_le.mp hn
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [Set.indicator_of_notMem hu]
    exact weight_pos _ _
  have hi : Integrable (S.indicator (fun _ => d)) P.ν := (integrable_const _).indicator hs
  have hh := integral_mono hi (P.weight_int n) he
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul] at hh
  exact hh

theorem PowerTail.escape (h : PowerTail P) : Escape P 1 := by
  intro ε he
  obtain ⟨d,hd,hb⟩ := taper_local
  obtain ⟨S,hs⟩ := h _ (mul_pos he hd)
  let L := ∑ n ∈ S, |Real.pi*(n:ℝ)|
  have hl : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨L+Real.pi,by positivity,fun x w hw => ?_⟩
  obtain ⟨n,hn⟩ := nearest_band w
  have hnot : n ∉ S := by
    intro hh
    have hh' : |Real.pi*(n:ℝ)| ≤ L :=
      single_le_sum (f := fun n : ℤ => |Real.pi*(n:ℝ)|) (fun _ _ => abs_nonneg _) hh
    have h' := abs_add_le (w-Real.pi*n) (Real.pi*n)
    rw [sub_add_cancel] at h'
    linarith [Real.pi_pos]
  exact le_of_mul_le_mul_right (((P x).local_power hb hn).trans (hs n hnot x)) hd

theorem escape_modes (P : X → Spectrum ι M) (ha : 0 < a) : Escape P a ↔ PowerTail P :=
  ⟨fun h => h.power ha,fun h => h.escape.change zero_lt_one ha⟩


end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
