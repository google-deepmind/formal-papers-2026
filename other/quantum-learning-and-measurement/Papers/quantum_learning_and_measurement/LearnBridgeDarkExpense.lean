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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkOutput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reporting charges at a single frequency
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

namespace Issue
variable [Nonempty ι]

open scoped Classical in
/-- `ticket` is given by `2 * (1+2*(width ι:ℝ)) + 4 * width ι * liftFactor T ι * (1+T.amp^2)`. -/
def ticket (T : Tuning M G) (ι : Type) [Fintype ι] :=
  2 * (1+2*(width ι:ℝ)) + 4 * width ι * liftFactor T ι * (1+T.amp^2)

open scoped Classical in
theorem ticket_ge (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] :
    2*(width ι:ℝ) ≤ ticket T ι := by
  have := liftFactor_pos T ι
  unfold ticket
  linarith [show 0 ≤ 4 * width ι * liftFactor T ι * (1+T.amp^2) by positivity,
    Nat.cast_nonneg (α := ℝ) (width ι)]

open scoped Classical in
theorem ticket_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] :
    0 < ticket T ι := by
  have := liftFactor_pos T ι
  unfold ticket
  positivity

omit [Nonempty ι] in
open scoped Classical in
theorem variable_fee (P : Spectrum ι M) (n : ℤ) (B : BinaryDevice) {z : ℝ}
    (ht : 0 < t) (hz : 0 ≤ z) (hb : z ≤ 2 * (1 / t))
    (ha : 1 / t + (B.ρ + P.both n) / t ^ 2 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    z * (1 + d * (2 + c * z * (B.ρ + b^2*P.both n))) ≤
    (2 * (1+2*d) + 4*d*c*(1+b^2)) * a := by
  have hv := P.both_nonneg n
  have hr := B.rho_nonneg
  have he : B.ρ + b^2*P.both n ≤ (1+b^2)*(B.ρ+P.both n) := by
    nlinarith [mul_nonneg (sq_nonneg b) hr]
  have h₁ : z ≤ 2*a := hb.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity)).trans ha) zero_le_two)
  have h₂ : z^2 * (B.ρ + b^2*P.both n) ≤ 4*(1+b^2)*a := by
    refine (mul_le_mul (pow_le_pow_left₀ hz hb 2) he (by positivity) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (by positivity)).trans ha) (by positivity))
    exact le_of_eq (by ring)
  rw [add_mul]
  convert add_le_add (mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ 1+2*d)) (mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ d*c)) using 1 <;> ring

omit [Nonempty ι] in
open scoped Classical in
theorem fee_lower (B : BinaryDevice) (P : Spectrum ι M) (s : ℝ)
    (hδ : 0 < δ) (K J r : ℕ) (hn : n ∈ shell ℓ) :
    let t := resolution s δ K J ℓ
    bill B M s δ t r ℓ ≤ reportFee B P s δ K J r n ∧
    1/t + (B.ρ + P.both n)/t^2 ≤ reportFee B P s δ K J r n := by
  have he := extra_nonneg s δ r ℓ
  have ht := resolution_pos s hδ K J ℓ
  have hf := startup_fog B ht (search_size J).le r
  have hv := div_nonneg (P.both_nonneg n) (sq_nonneg (resolution s δ K J ℓ))
  have hh := div_nonneg (haze_nonneg P.nonneg ℓ) (sq_nonneg (resolution s δ K J ℓ))
  simp only [reportFee,shell_level hn,bill,add_div]
  constructor <;> linarith

open scoped Classical in
theorem order_price (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (r : ℕ) (hd : Layout s δ K J) (hl : ℓ ≤ J) (hn : n ∈ shell ℓ) :
    let D := order B T ι s δ (resolution s δ K J ℓ) r ℓ
    (D.law B T P n).avg (fun y => B.κ * (D.price y:ℝ)) ≤
      ticket T ι * reportFee B P s δ K J r n := by
  let t := resolution s δ K J ℓ
  have hδ := hd.frame.accuracy
  have ht := resolution_pos s hδ K J ℓ
  have ht' : 1 ≤ 1/t := (le_div_iff₀ ht).mpr (by simpa using resolution_unit hd.frame hl K)
  obtain ⟨h₁,h₂⟩ := fee_lower B P s hδ K J r hn
  generalize he : order B T ι s δ (resolution s δ K J ℓ) r ℓ = D
  rw [order] at he
  by_cases h : s = 1 ∧ r ≠ 0
  · rw [ite_eq_left h] at he
    subst D
    dsimp only
    have hk : 0 < taps B (1/t) := by
      have hp := zero_lt_one.trans_le (ht'.trans (taps_ge B _))
      exact_mod_cast pos_of_mul_pos_left hp B.contrast.le
    exact (adaptive_used B T P n hk).trans
      (variable_fee P n B ht (mul_nonneg (Nat.cast_nonneg _) B.contrast.le)
        (taps_le B ht') h₂ (liftFactor_pos _ _).le (Nat.cast_nonneg _))
  rw [ite_eq_right h] at he
  subst D
  dsimp only
  have hg := ht'.trans (bill_lower B P.nonneg s δ t r ℓ)
  rw [fixed_used]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ticket_ge _ _)
    (reportFee_pos B P s hδ K J r n).le)
  rw [mul_assoc,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((taps_le B hg).trans
    (mul_le_mul_of_nonneg_left h₁ zero_le_two)) (Nat.cast_nonneg _)


end Issue
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
