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

public import Papers.quantum_learning_and_measurement.LearnBridgeWindowParseval

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Orthogonal trigonometric projections on the lag interval
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dual
namespace Window

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℕ} {a b M d u : ℝ} {F U : ℝ → ℂ} {f g : ℝ → E}
    {q r : ℤ → ℂ} {s : Finset ℤ}

/-- `poly` is given by `∑ i ∈ s, q i * tone i t`. -/
def poly (q : ℤ → ℂ) (s : Finset ℤ) (t : ℝ) := ∑ i ∈ s, q i * tone i t

theorem poly_continuous (q : ℤ → ℂ) (s : Finset ℤ) : Continuous (poly q s) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (wave_continuous _)

theorem poly_limit (q : ℤ → ℂ) (s : Finset ℤ) (t : ℝ) :
    ‖poly q s t‖ ≤ ∑ i ∈ s, ‖q i‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,tone_norm,mul_one]

theorem poly_bounded (q : ℤ → ℂ) (s : Finset ℤ) : Bounded (poly q s) :=
  ⟨(poly_continuous _ _).measurable,_,fun t _ => poly_limit q s t⟩

theorem tone_bounded (i : ℤ) : Bounded (tone i) :=
  ⟨(wave_continuous _).measurable,1,fun t _ => (tone_norm i t).le⟩

theorem Bounded.sub (h : Bounded F) (k : Bounded U) : Bounded (F-U) := by
  obtain ⟨m,hm⟩ := h.limited
  obtain ⟨n,hn⟩ := k.limited
  exact ⟨h.measurable.sub k.measurable,m+n,fun t ht =>
    (norm_sub_le _ _).trans (add_le_add (hm t ht) (hn t ht))⟩

theorem frequency_sub (h : Bounded F) (k : Bounded U) (i : ℤ) :
    frequency (F-U) i = frequency F i - frequency U i := by
  simp only [frequency,Pi.sub_apply,mul_sub,integral_sub (h.modulated _) (k.modulated _),smul_sub]

theorem frequency_poly (q : ℤ → ℂ) (s : Finset ℤ) (i : ℤ) :
    frequency (poly q s) i = if i ∈ s then q i else 0 := by
  have he (t : ℝ) : tone (-i) t * poly q s t = ∑ j ∈ s, q j * (tone (-i) t * tone j t) := by
    rw [poly,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [frequency]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => ((tone_bounded j).modulated (-i)).const_mul _),smul_sum]
  have hh (j : ℤ) := frequency_tone j i
  simp_rw [integral_const_mul,← mul_smul_comm]
  simp only [frequency] at hh
  simp_rw [hh]
  simp


end Window
end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
