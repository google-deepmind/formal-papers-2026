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

public import Papers.quantum_learning_and_measurement.LearnBridgeBandMass

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Dyadic weights, forward and reversed geometric sums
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

/-- `dyad` is given by `(size j)^u`. -/
def dyad (j : ℕ) (u : ℝ) := (size j)^u

theorem dyad_pos (j : ℕ) (u : ℝ) : 0 < dyad j u :=
  Real.rpow_pos_of_pos (size_pos _) _

theorem dyad_one (j : ℕ) : dyad j 1 = size j := Real.rpow_one _
theorem dyad_zero (u : ℝ) : dyad 0 u = 1 := by rw [dyad,size_zero,Real.one_rpow]

theorem dyad_lower (j : ℕ) (hs : 0 ≤ s) : 1 ≤ dyad j s :=
  Real.one_le_rpow (size_one j) hs

theorem dyad_mono (hj : j ≤ J) (hs : 0 ≤ s) : dyad j s ≤ dyad J s :=
  Real.rpow_le_rpow (size_pos _).le (size_mono hj) hs

theorem dyad_exp (j : ℕ) (h : s ≤ t) : dyad j s ≤ dyad j t :=
  Real.rpow_le_rpow_of_exponent_le (size_one _) h

theorem dyad_power (j : ℕ) (s : ℝ) : dyad j s = ((2:ℝ)^s)^j := by
  rw [dyad,size,← Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

theorem dyad_mul (j J : ℕ) (s : ℝ) : dyad (j+J) s = dyad j s * dyad J s := by
  simp only [dyad_power,pow_add]

theorem dyad_add (j : ℕ) (s t : ℝ) : dyad j (s+t) = dyad j s * dyad j t :=
  Real.rpow_add (size_pos _) _ _

theorem dyad_sub (j : ℕ) (s t : ℝ) : dyad j (s-t) = dyad j s / dyad j t :=
  Real.rpow_sub (size_pos _) _ _

theorem dyad_neg (j : ℕ) (s : ℝ) : dyad j (-s) = 1 / dyad j s := by
  rw [one_div,dyad,dyad,Real.rpow_neg (size_pos j).le]

theorem dyad_fraction (hj : j ≤ J) (s : ℝ) :
    dyad j s / dyad J s = 1 / dyad (J-j) s := by
  rw [div_eq_div_iff (dyad_pos _ _).ne' (dyad_pos _ _).ne',one_mul,← dyad_mul,
    Nat.add_sub_cancel' hj]

theorem dyad_ratio (hj : j ≤ J) (hs : σ ≤ 1) :
    size j * dyad J σ ≤ size J * dyad j σ := by
  have h := dyad_mono hj (sub_nonneg.mpr hs)
  rw [dyad_sub,dyad_sub,dyad_one,dyad_one,div_le_div_iff₀ (dyad_pos _ _) (dyad_pos _ _)] at h
  exact h

/-- `geom` is given by `(1-(2:ℝ)^(-s))⁻¹`. -/
def geom (s : ℝ) := (1-(2:ℝ)^(-s))⁻¹

theorem geom_pos (hs : 0 < s) : 0 < geom s :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)))

theorem geom_sum (J : ℕ) (hs : 0 < s) :
    ∑ j ∈ range J, 1/dyad j s ≤ geom s := by
  have hh := hasSum_geometric_of_lt_one (by positivity : (0:ℝ) ≤ 2^(-s))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs))
  simp_rw [← dyad_neg,dyad_power]
  exact (hh.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hh.tsum_eq

theorem geom_reverse (J : ℕ) (hs : 0 < s) :
    ∑ j ∈ range (J+1), dyad j s / dyad J s ≤ geom s := by
  refine le_trans ?_ (geom_sum (J+1) hs)
  rw [← sum_range_reflect (fun j => 1/dyad j s) (J+1)]
  exact le_of_eq (sum_congr rfl fun j hj => dyad_fraction (Nat.le_of_lt_succ (mem_range.mp hj)) _)


end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
