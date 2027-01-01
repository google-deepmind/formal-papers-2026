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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkMarkup

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rescaling the fixed price and the spectral search price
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

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

open Lines.Visible (darkPrice fixedBonus overhead overhead_nonneg)

open scoped Classical in
/-- `fixedMarkup` is given by `(1 + (1 + Real.log (cutoffRatio s A)) / Real.log 2) * A^2`. -/
def fixedMarkup (s A : ℝ) := (1 + (1 + Real.log (cutoffRatio s A)) / Real.log 2) * A^2

open scoped Classical in
/-- `scanMarkup` is given by `cutoffRatio s A * A * noiseMarkup s A`. -/
def scanMarkup (s A : ℝ) := cutoffRatio s A * A * noiseMarkup s A

open scoped Classical in
theorem fixedMarkup_pos (hs : 0 < s) (hA : 1 ≤ A) : 0 < fixedMarkup s A := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have := Real.log_nonneg (cutoffRatio_ge hs hA)
  have := zero_lt_one.trans_le hA
  unfold fixedMarkup
  positivity

open scoped Classical in
theorem scanMarkup_pos (hs : 0 < s) (hA : 1 ≤ A) : 0 < scanMarkup s A :=
  mul_pos (mul_pos (zero_lt_one.trans_le (cutoffRatio_ge hs hA))
    (zero_lt_one.trans_le hA)) (zero_lt_one.trans_le (noiseMarkup_ge hs hA))

open scoped Classical in
theorem adjusted_scan (B : BinaryDevice) (r : ℕ) (hd : Cover s δ J)
    (hA : 1 ≤ A) (he : ε = A * δ) (he' : ε ≤ 1) :
    scanVolume B δ J r ≤
      scanMarkup s A * (extent s ε / ε * (1 + overhead B.ρ ε (extent s ε) (r+1))) := by
  have ha := zero_lt_one.trans_le hA
  have hδ := hd.accuracy
  have hs := hd.positive
  have hε : 0 < ε := by rw [he]; positivity
  have hx := zero_lt_one.trans_le (Info.depth_one (r+1) (search_size J).le)
  have hq := fog_nonneg hδ B.rho_nonneg
  have hb := (Lines.extent_one hs hε he')
  have hu := mul_pos (zero_lt_one.trans_le (cutoffRatio_ge hs hA)) (zero_lt_one.trans_le hb)
  have hw : size J ≤ cutoffRatio s A * extent s ε := by
    linarith [band_width hd hA he,size_pos J]
  refine (mul_le_mul hw (div_le_div_of_nonneg_right
    (adjusted_search B r hd hA he he') hδ.le) (by positivity) hu.le).trans_eq ?_
  rw [scanMarkup,he]
  field_simp

open scoped Classical in
theorem log_width (hd : Cover s δ J) (hA : 1 ≤ A) (he : ε = A * δ) (he' : ε ≤ 1) :
    (J:ℝ) + 1 ≤ (1 + Real.log (cutoffRatio s A))/Real.log 2 * (1 + Real.log (extent s ε)) := by
  have hs := hd.positive
  have hε : 0 < ε := by rw [he]; exact mul_pos (zero_lt_one.trans_le hA) hd.accuracy
  have hw := zero_lt_one.trans_le (Lines.extent_one hs hε he')
  have hx := zero_lt_one.trans (search_size J)
  have hh := zero_lt_one.trans_le (cutoffRatio_ge hs hA)
  have h₁ := Real.log_le_log hx (band_width hd hA he)
  rw [Real.log_mul (by norm_num) (size_pos J).ne',size,Real.log_pow,
    Real.log_mul hh.ne' hw.ne'] at h₁
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith [mul_nonneg (Real.log_nonneg (cutoffRatio_ge hs hA))
    (Real.log_nonneg (Lines.extent_one hs hε he'))]

open scoped Classical in
theorem adjusted_fixed (r : ℕ) (hd : Cover s δ J)
    (hA : 1 ≤ A) (he : ε = A * δ) (he' : ε ≤ 1) :
    1/δ^2 + bonus s δ J r ≤
      fixedMarkup s A * ((1 + fixedBonus s (extent s ε) (r+1))/ε^2) := by
  have hδ := hd.accuracy
  have hs := hd.positive
  have ha := zero_lt_one.trans_le hA
  have heq : A^2/ε^2 = 1/δ^2 := by rw [he]; field_simp
  have hε : 0 < ε := by rw [he]; positivity
  have hl := Real.log_nonneg (Lines.extent_one hs hε he')
  have ht := Real.log_nonneg (cutoffRatio_ge hs hA)
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [fixedMarkup,show ∀ y z : ℝ, z * A^2 * (y/ε^2) = z*y / δ^2 by
    intro y z; rw [← mul_div_assoc,mul_right_comm,mul_div_assoc,heq]; ring]
  by_cases h : s = 1 ∧ r = 0
  · have he' := log_width hd hA he he'
    rw [bonus,fixedBonus,ite_eq_left h,ite_eq_left (show s = 1 ∧ r+1=1 from ⟨h.1,by omega⟩)]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hn : ¬(s = 1 ∧ r + 1 = 1) := fun hh => h ⟨hh.1,by omega⟩
  rw [bonus,fixedBonus,ite_eq_right h,ite_eq_right hn,add_zero,add_zero,mul_one]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
