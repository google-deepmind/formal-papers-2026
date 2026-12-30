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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkAnchor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extrapolating to arbitrary finite subsets outside the measurement frame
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
theorem beyond {f : ℤ → ℝ} (hS : ∀ n ∈ S, n ∉ frame J)
    (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ N, (∑ ℓ ∈ range N, ∑ n ∈ shell (J + 1 + ℓ), f n) ≤ C) :
    ∑ n ∈ S, f n ≤ C := by
  obtain ⟨N,hN,h⟩ := encloses S J
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le hN
  have hs : S ⊆ frame (J+N) \ frame J := fun n hn => mem_sdiff.mpr ⟨h hn,hS n hn⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => hf n)).trans ?_
  rw [frame_diff]
  exact hg _

open scoped Classical in
theorem residual_tail (hp : Moment P s) (hd : Layout s δ K J)
    (hS : ∀ n ∈ S, n ∉ frame J) :
    ∑ n ∈ S, residual P s n ≤ bandFactor ι M s * geom s * δ := by
  have hc := bandFactor_nonneg ι P.nonneg s
  have hs := hd.frame.positive
  refine beyond hS (residual_nonneg P s) fun N => ?_
  have ha (ℓ : ℕ) : Active s K (J+1+ℓ) := Or.inr (by have := hd.le; omega)
  refine (sum_le_sum (s := range N) fun ℓ _ => residual_band hp hs (ha ℓ)).trans ?_
  rw [geom_tail]
  refine (mul_le_mul_of_nonneg_left (geom_sum N hs)
    (div_nonneg hc (dyad_pos _ _).le)).trans ?_
  rw [← mul_div_right_comm,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (dyad_pos J s)
    (dyad_mono (Nat.le_succ _) hs.le)).trans hd.frame.tail)
      (mul_nonneg hc (geom_pos hs).le)

open scoped Classical in
theorem shell_extrapolated (hp : Moment P s) (hq : Moment Q s) (hd : Layout s δ K J)
    (hP : Anchor P s δ A K F) (hQ : Anchor Q s δ A K F) (hA : 0 ≤ A)
    (he : Exponent s p₀) (ha : Active s K ℓ) :
    ∑ n ∈ shell ℓ, near (base P s n) (base Q s n)^p₀ ≤
      4 * anchorFactor ι M s A ^ p₀ * δ^p₀ * (1/dyad ℓ 1) := by
  have hc := anchorFactor_nonneg ι P.nonneg s hA
  have hf := fine_pos s hd.frame.accuracy ℓ
  refine (sum_le_sum fun n hn => pow_le_pow_left₀ (near_pos _ _)
    (extrapolated hp hq hd hP hQ hA ha hn) p₀).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_right (shell_card ℓ)
    (by positivity : 0 ≤ anchorFactor ι M s A ^ p₀ * fine s δ ℓ ^ p₀)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (he.fine_weight hd.frame.accuracy ℓ)
    (by positivity : (0:ℝ) ≤ 4 * anchorFactor ι M s A ^ p₀)
  linarith

open scoped Classical in
theorem base_tail (hp : Moment P s) (hq : Moment Q s) (hd : Layout s δ K J)
    (hP : Anchor P s δ A K F) (hQ : Anchor Q s δ A K F) (hA : 0 ≤ A)
    (he : Exponent s p₀) (hS : ∀ n ∈ S, n ∉ frame J) :
    ∑ n ∈ S, near (base P s n) (base Q s n)^p₀ ≤
      4 * anchorFactor ι M s A ^ p₀ * δ^p₀ * geom 1 := by
  have hc := anchorFactor_nonneg ι P.nonneg s hA
  have hδ := hd.frame.accuracy
  refine beyond hS (fun _ => pow_nonneg (near_pos _ _) _) fun N => ?_
  have ha (ℓ : ℕ) : Active s K (J+1+ℓ) := Or.inr (by have := hd.le; omega)
  refine (sum_le_sum fun ℓ _ => shell_extrapolated hp hq hd hP hQ hA he (ha ℓ)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (geom_sum N zero_lt_one)) (by positivity)
  exact sum_le_sum fun ℓ _ => one_div_le_one_div_of_le (dyad_pos _ _)
    (dyad_mono (by omega) zero_le_one)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
