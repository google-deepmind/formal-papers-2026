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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkGross

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summation of the entire fixed-reporting term, including the critical exponent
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

open scoped Classical in
theorem extra_price (B : BinaryDevice) (r : ℕ) (hd : Cover s δ J) :
    ∑ ℓ ∈ range (J+1), size ℓ * extra s δ r ℓ ≤ gross B s δ J r * premium s := by
  have hδ := hd.accuracy
  rcases lt_trichotomy s 1 with hs | hs | hs
  · simp_rw [extra_split hs.ne]
    rw [premium,ite_eq_right hs.ne,abs_of_neg (by linarith : s-1 < 0),neg_sub]
    have ha : 0 < 1-s := by linarith
    have hb := dyad_pos J (1-s)
    refine le_trans (le_of_eq ?_)
      (mul_le_mul (gross_search B r hd) (geom_reverse J ha) ?_ (gross_pos B s hδ J r).le)
    · rw [mul_sum]
      exact sum_congr rfl fun ℓ _ => by field_simp
    exact sum_nonneg fun _ _ => div_nonneg (dyad_pos _ _).le hb.le
  · subst s
    have hh := gross_pos B 1 hδ J r
    by_cases hr : r = 0
    · have hu (ℓ : ℕ) : size ℓ * extra 1 δ r ℓ = 1/δ^2 := by
        have := size_pos ℓ
        simp [extra,hr,dyad_one]
        field_simp
      simp_rw [hu]
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,premium,ite_eq_left rfl,mul_one,
        gross,bonus,ite_eq_left (And.intro rfl hr)]
      exact le_add_of_nonneg_of_le (basicFee_pos B hδ J r).le (le_of_eq (by ring))
    simp [extra,hr,premium,hh.le]
  simp_rw [extra_split hs.ne']
  rw [premium,ite_eq_right hs.ne',abs_of_pos (sub_pos.mpr hs)]
  have ha := sub_pos.mpr hs
  refine le_trans (le_of_eq ?_)
    (mul_le_mul (gross_floor B s hδ J r) (geom_sum (J+1) ha) ?_ (gross_pos B s hδ J r).le)
  · rw [mul_sum]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [show (1:ℝ)-s = -(s-1) by ring,dyad_neg]
    ring
  exact sum_nonneg fun _ _ => (one_div_pos.mpr (dyad_pos _ _)).le

open scoped Classical in
theorem extra_total (B : BinaryDevice) (r : ℕ) (hd : Cover s δ J) :
    ∑ n ∈ frame J, extra s δ r (Bands.level n) ≤ 4 * (gross B s δ J r * premium s) := by
  rw [frame_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (extra_price B r hd) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun ℓ _ => ?_
  rw [sum_congr (s₁ := shell ℓ) rfl (fun n hn => congrArg (extra s δ r) (shell_level hn)),
    sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shell_card ℓ) (extra_nonneg _ _ _ _)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
