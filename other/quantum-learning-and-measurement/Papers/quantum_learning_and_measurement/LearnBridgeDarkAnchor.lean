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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkBaseline

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extrapolated error under a single lower-band constraint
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

open scoped Classical in
/-- `anchorFactor` is given by `Leak.transferFactor s * (2 * (Leak.scale ι M s + A))`. -/
def anchorFactor (ι : Type) [Fintype ι] (M s A : ℝ) :=
  Leak.transferFactor s * (2 * (Leak.scale ι M s + A))

open scoped Classical in
theorem anchorFactor_nonneg (ι : Type) [Fintype ι] (hm : 0 ≤ M) (s : ℝ) (ha : 0 ≤ A) :
    0 ≤ anchorFactor ι M s A :=
  mul_nonneg (Leak.transferFactor_nonneg _) (mul_nonneg zero_le_two
    (add_nonneg (Leak.scale_nonneg _ hm _) ha))

open scoped Classical in
theorem anchor_band (hp : Moment P s) (hq : Moment Q s) (hd : Layout s δ K J)
    (hP : Anchor P s δ A K F) (hQ : Anchor Q s δ A K F) (hs : 1 < s) :
    ∑ n ∈ shell K, near (Leak.stencil P s n) (Leak.stencil Q s n) ≤
      2 * (Leak.scale ι M s + A) * (size K * fine s δ K) := by
  refine (Leak.shell_close hp hq hd.frame.positive hd.positive F (hP hs) (hQ hs)).trans ?_
  rw [div_eq_mul_one_div]
  linarith [mul_le_mul_of_nonneg_left hd.anchor (Leak.scale_nonneg ι P.nonneg s)]

open scoped Classical in
theorem extrapolated (hp : Moment P s) (hq : Moment Q s) (hd : Layout s δ K J)
    (hP : Anchor P s δ A K F) (hQ : Anchor Q s δ A K F) (hA : 0 ≤ A)
    (ha : Active s K ℓ) (hn : n ∈ shell ℓ) :
    near (base P s n) (base Q s n) ≤ anchorFactor ι M s A * fine s δ ℓ := by
  have hs := hd.frame.positive
  have hδ := hd.frame.accuracy
  have hc := anchorFactor_nonneg ι P.nonneg s hA
  unfold base
  split
  · rename_i h
    have hK := ha.resolve_left h.not_ge
    have hn' := shell_frequency (Nat.ne_of_gt ((Nat.zero_le K).trans_lt hK)) hn
    have ht := Leak.extrapolate hp hq h hd.tiles ((size_mono hK.le).trans hn')
    have hb := anchor_band hp hq hd hP hQ h
    have hz := size_pos K
    have hℓ := size_pos ℓ
    have ha' := Leak.transferFactor_nonneg s
    have hK' := fine_pos s hδ K
    apply le_of_mul_le_mul_left _ hz
    refine ht.trans (le_trans (b := Leak.transferFactor s * (size K / size ℓ)^2 *
        (2 * (Leak.scale ι M s + A) * (size K * fine s δ K))) ?_ ?_)
    · have := Leak.scale_nonneg ι P.nonneg s
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (div_nonneg hz.le (abs_nonneg _)) (div_le_div_of_nonneg_left hz.le hℓ hn') 2) ha')
        hb (sum_nonneg fun _ _ => near_pos _ _) (by positivity)
    refine le_trans (b := size K * (anchorFactor ι M s A * ((size K / size ℓ)^2 *
      fine s δ K))) (le_of_eq (by unfold anchorFactor; ring)) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fine_trans hs hδ hK.le) hc) hz.le
  rw [near_self]
  exact mul_nonneg hc (fine_pos s hδ ℓ).le


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
