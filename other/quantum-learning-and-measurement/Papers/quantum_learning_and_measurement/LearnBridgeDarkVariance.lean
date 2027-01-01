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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkSparse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Predetermined sample sizes pay separately for the background and local power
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

open scoped Classical in
theorem incident (hs : 0 < s) (hn : n ∈ shell ℓ) (w : ℝ) :
    weight n w ≤ 4/(size ℓ)^2 + weight n w * profile s w / dyad ℓ s := by
  have hw := weight_pos n w
  have hp := zero_le_one.trans (profile_one s w)
  have hd := dyad_pos ℓ s
  by_cases h : ℓ = 0
  · rw [h,size_zero]
    have := dyad_pos 0 s
    exact (weight_le n w).trans ((by norm_num : (1:ℝ) ≤ 4/1^2).trans
      (le_add_of_nonneg_right (by positivity)))
  rcases le_total |w| (size ℓ) with hl | hl
  · exact (low_weight h hn hl).trans (le_add_of_nonneg_right (by positivity))
  have he : dyad ℓ s ≤ profile s w :=
    (Real.rpow_le_rpow (size_pos _).le hl hs.le).trans (le_add_of_nonneg_left zero_le_one)
  exact le_add_of_nonneg_of_le (by positivity)
    ((le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left he hw))

open scoped Classical in
theorem far_bound (hp : Moment P s) (hs : 0 < s) (hn : n ∈ shell ℓ) :
    P.power n ≤ 4*M/(size ℓ)^2 + localPower P s n / dyad ℓ s := by
  have hi := (localPower_int hp n).div_const (dyad ℓ s)
  have hh := integrable_const (4/(size ℓ)^2) (μ := P.ν)
  refine (integral_mono (P.weight_int n) (hh.add hi) (incident hs hn)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hh hi,integral_const,smul_eq_mul,integral_div]
  exact add_le_add ((mul_le_mul_of_nonneg_right P.mass
    (by positivity : 0 ≤ 4/(size ℓ)^2)).trans_eq (by ring)) le_rfl

open scoped Classical in
/-- `haze` is given by `8*M/(size ℓ)^2`. -/
def haze (M : ℝ) (ℓ : ℕ) := 8*M/(size ℓ)^2

open scoped Classical in
theorem haze_nonneg (hm : 0 ≤ M) (ℓ : ℕ) : 0 ≤ haze M ℓ := by unfold haze; positivity

open scoped Classical in
theorem local_bound (hp : Moment P s) (hs : 0 < s) (hn : n ∈ shell ℓ) :
    P.both n ≤ haze M ℓ + reserve P s n / dyad ℓ s := by
  refine (add_le_add (far_bound hp hs hn) (far_bound hp hs (shell_negative.mpr hn))).trans_eq ?_
  unfold haze reserve
  ring

open scoped Classical in
theorem fixed_variance (hp : Moment P s) (hs : 0 < s) (hn : n ∈ shell ℓ)
    (h₀ : B.ρ + haze M ℓ ≤ k * B.κ * t ^ 2)
    (h₁ : 1 / dyad ℓ s ≤ k * B.κ * δ ^ 2) :
    B.ρ+P.both n ≤ k*B.κ*t^2 + k*B.κ*δ^2*reserve P s n := by
  have he := mul_le_mul_of_nonneg_right h₁ (reserve_nonneg P s n)
  rw [one_div,inv_mul_eq_div] at he
  linarith [local_bound hp hs hn]


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
