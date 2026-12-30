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

public import Papers.quantum_learning_and_measurement.KerrEllipse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing a valid latitude turning point from the initial data
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology


/-- `polar` is given by `(1-u) * (q-A*u) - l^2*u`. -/
def polar (A l q u : ℝ) := (1-u) * (q-A*u) - l^2*u

variable {A l q w : ℝ}

theorem turn_end (hw : w ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q) (hz : A * w ≤ q)
    (l : ℝ) : ∃ v ∈ Icc w 1, A*v ≤ q ∧ polar A l q v ≤ 0 := by
  rcases le_or_gt A q with h|h
  · refine ⟨1,⟨hw.2,le_rfl⟩,by simpa using h,?_⟩
    simp [polar,sq_nonneg]
  · have p : 0 < A := hq.trans_lt h
    have e : A*(q/A) = q := mul_div_cancel₀ _ p.ne'
    refine ⟨q/A,⟨(le_div_iff₀ p).mpr (by rwa [mul_comm]), (div_le_one p).mpr h.le⟩,e.le,?_⟩
    rw [polar,e,sub_self,mul_zero]
    exact sub_nonpos.mpr (mul_nonneg (sq_nonneg _) (div_nonneg hq p.le))

theorem turning (hw : w ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q) (hz : A * w ≤ q)
    (h : 0 ≤ polar A l q w) :
    ∃ B ∈ Icc w 1, A*B ≤ q ∧ polar A l q B = 0 := by
  obtain ⟨v,⟨le,b⟩,k,j⟩ := turn_end hw hq hz l
  obtain ⟨B,⟨u,u'⟩,g⟩ := intermediate_value_Icc' le
    (show ContinuousOn (polar A l q) (Icc w v) by unfold polar; fun_prop)
    (show (0:ℝ) ∈ Icc (polar A l q v) (polar A l q w) from ⟨j,h⟩)
  refine ⟨B,⟨u,u'.trans b⟩,?_,g⟩
  rcases le_total 0 A with ap|an
  · exact (mul_le_mul_of_nonneg_left u' ap).trans k
  · exact (mul_le_mul_of_nonpos_left u an).trans hz

theorem factor_polar {B : ℝ} (hb : B ∈ Ioc (0 : ℝ) 1) (hq : 0 ≤ q) (hz : A * B ≤ q)
    (h : polar A l q B = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ 0 ≤ C-A*B ∧ ∀ u, polar A l q u = (B-u)*(C-A*u) := by
  have b := hb.1
  refine ⟨q/B,div_nonneg hq b.le,?_,?_⟩
  · exact sub_nonneg.mpr (hz.trans (le_div_iff₀ b |>.mpr (mul_le_of_le_one_right hq hb.2)))
  · intro u
    unfold polar at *
    field_simp
    linear_combination u*h

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
