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

public import Papers.quantum_learning_and_measurement.LearnBridgeNoisyMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact order of the batch premium for a fixed nonzero background
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Operational
open Info ProductTest Calibration Bands Spectrum Wick

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {D : X → Spectrum ι M} {G ε p β : ℝ} {B : BinaryDevice}
    {r N k : ℕ} {i : ι} {P : Spectrum ι M}
open Lines
open Lines.Visible (Restricted Hit)
open Dark (Hardware Achievable mark)
open Lines.Visible (darkPrice)
open Dark (unlimitedPrice)
open Lines.Visible (fixedBonus overhead fullPrice freePrice)
variable {ρ A C L : ℝ}

open scoped Classical in
theorem extent_tends (hs : 0 < s) :
    Tendsto (fun ε => extent s ε) (𝓝[>] (0:ℝ)) atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [extent_large hs (zero_lt_one.trans_le (le_max_left (1:ℝ) a))] with ε h
  exact (le_max_right _ _).trans h

open scoped Classical in
theorem depth_tends (hs : 0 < s) (r : ℕ) :
    Tendsto (fun ε => depth r (extent s ε)) (𝓝[>] (0:ℝ)) atTop := by
  induction r with
  | zero => exact extent_tends hs
  | succ r ih =>
    exact tendsto_atTop_mono (fun ε => le_max_right _ _) (Real.tendsto_log_atTop.comp ih)

open scoped Classical in
theorem fixed_bonus (s : ℝ) (hL : 1 ≤ L) (r : ℕ) :
    0 ≤ fixedBonus s L r ∧ fixedBonus s L r ≤ depth r L := by
  unfold fixedBonus
  split
  · rename_i h
    rw [h.2]
    exact ⟨Real.log_nonneg hL,le_max_right _ _⟩
  exact ⟨le_rfl,zero_le_one.trans (depth_one _ hL)⟩

open scoped Classical in
/-- `premium` is given by `depth r (extent s ε) * (ρ * (extent s ε / ε^2))`. -/
def premium (s ε ρ : ℝ) (r : ℕ) :=
  depth r (extent s ε) * (ρ * (extent s ε / ε^2))

open scoped Classical in
theorem premium_bounds (he : 0 < ε) (hL : 1 ≤ extent s ε) (ha : ε ≤ ρ)
    (hb : 1 ≤ ρ * extent s ε) (r : ℕ) :
    premium s ε ρ r ≤ darkPrice s ε ρ r ∧
    darkPrice s ε ρ r ≤ 5 * premium s ε ρ r := by
  let L := extent s ε
  let d := depth r L
  have hρ := he.trans_le ha
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hd : 1 ≤ d := depth_one r hL
  have hd' := zero_lt_one.trans_le hd
  have hf := fixed_bonus s hL r
  have ho := Visible.reciprocal hρ.le he
  have hu : d * (ρ/ε) ≤ overhead ρ ε L r ∧
      overhead ρ ε L r ≤ 2 * (d * (ρ/ε)) := by
    rw [overhead,← mul_one_div d]
    exact ⟨mul_le_mul_of_nonneg_left ho.1 hd'.le,
      (mul_le_mul_of_nonneg_left (ho.2.trans (show 1+ρ/ε ≤ 2*(ρ/ε) by
        linarith [(one_le_div he).mpr ha])) hd'.le).trans_eq (by ring)⟩
  have h₁ := mul_le_mul_of_nonneg_left hu.1 (div_pos hl he).le
  have h₂ := mul_le_mul_of_nonneg_left hu.2 (div_pos hl he).le
  have h₃ : 1 + fixedBonus s L r ≤ 2 * (d*(ρ*L)) := by
    have h := le_mul_of_one_le_right hd'.le hb
    linarith only [hd,h,hf.2]
  have h₄ := div_le_div_of_nonneg_right h₃ (sq_nonneg ε)
  have h₅ := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hd
    ((one_le_div he).mpr ha)) (div_pos hl he).le
  have h₆ := div_nonneg (add_nonneg zero_le_one hf.1) (sq_nonneg ε)
  change d*(ρ*(L/ε^2)) ≤ (1+fixedBonus s L r)/ε^2 + L/ε*(1+overhead ρ ε L r) ∧
    _ ≤ 5*(d*(ρ*(L/ε^2)))
  unfold darkPrice
  change _ ∧ (1+fixedBonus s L r)/ε^2 + L/ε*(1+overhead ρ ε L r) ≤ _
  have hl' := div_pos hl he
  simp only [div_eq_mul_inv,← inv_pow] at h₁ h₂ h₄ h₅ h₆ hl' ⊢
  constructor <;> linarith only [h₁,h₂,h₄,h₅,h₆,hl']


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
