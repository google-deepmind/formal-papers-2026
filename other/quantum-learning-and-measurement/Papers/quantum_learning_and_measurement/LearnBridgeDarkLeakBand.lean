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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkLeakIntegral

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Inverse-square leakage and a summable remainder on each nonzero dyadic band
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

namespace Leak

open scoped Classical in
/-- `scale` is given by `traceFactor ι * (4*cap s*M + 4*M)`. -/
def scale (ι : Type) [Fintype ι] (M s : ℝ) := traceFactor ι * (4*cap s*M + 4*M)

open scoped Classical in
theorem scale_nonneg (ι : Type) [Fintype ι] (hM : 0 ≤ M) (s : ℝ) :
    0 ≤ scale ι M s := by
  have := cap_pos s
  unfold scale traceFactor
  positivity

open scoped Classical in
theorem amplitude (hp : Moment P s) (hs : 0 < s) (h : 1 ≤ b) (hn : b ≤ |(n : ℝ)|) :
    radius (stencil P s n) ≤ scale ι M s / b^2 := by
  have ht : 0 ≤ traceFactor ι := by unfold traceFactor; positivity
  have := cap_pos s
  have hm := P.nonneg
  refine (mul_le_mul_of_nonneg_left (stencil_bound hp hs h hn) ht).trans ?_
  rw [div_mul_eq_mul_div,← mul_div_assoc,scale]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [mul_nonneg (cap_pos s).le hm]) ht) (sq_nonneg _)

open scoped Classical in
theorem stencil_error (hp : Moment P s) (hs : 0 < s) (hℓ : ℓ ≠ 0) (hn : n ∈ shell ℓ) :
    near (target P n) (stencil P s n) ≤ traceFactor ι *
      ((cap s / size ℓ * M + reserve P s n) / dyad ℓ s) := by
  have := P.nonneg
  have := cap_pos s
  have := size_pos ℓ
  have := reserve_nonneg P s n
  have := dyad_pos ℓ s
  refine mul_le_mul_of_nonneg_left ?_ (by unfold traceFactor; positivity)
  refine (pi_norm_le_iff_of_nonneg (by positivity :
    0 ≤ (cap s / size ℓ * M + reserve P s n) / dyad ℓ s)).mpr fun i => ?_
  exact (coefficient_error hp hs hℓ (signed_shell hn i.1) _ _).trans
    (div_le_div_of_nonneg_right (add_le_add le_rfl (signed_power P s n i.1)) (dyad_pos _ _).le)

open scoped Classical in
theorem band (hp : Moment P s) (hs : 0 < s) (hℓ : ℓ ≠ 0) :
    ∑ n ∈ shell ℓ, near (target P n) (stencil P s n) ≤ scale ι M s / dyad ℓ s := by
  have := P.nonneg
  have := cap_pos s
  have hb := size_pos ℓ
  refine (sum_le_sum fun _ hn => stencil_error hp hs hℓ hn).trans ?_
  rw [← mul_sum,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,scale,← mul_div_assoc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add ?_ (reserve_sum hp _)) (by unfold traceFactor; positivity)) (dyad_pos _ _).le
  refine (mul_le_mul_of_nonneg_right (shell_card ℓ)
    (by positivity : 0 ≤ cap s / size ℓ * M)).trans_eq ?_
  field_simp


end Leak
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
