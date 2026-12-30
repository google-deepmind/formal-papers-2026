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

public import Papers.quantum_learning_and_measurement.CombFactorProjection
public import Papers.quantum_learning_and_measurement.CombFactorMoment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A minimal polynomial factor has no extra interior kernel

For any vector in the kernel at an interior point, project onto that
vector and reflect the corresponding zero. This preserves the boundary
Gram matrix and decreases the moment by a sum of squares. At a minimum,
the vector must lie in the kernel at every point.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology ComplexConjugate

variable {I R S : Type} [Fintype R] {L : ℕ}
    {P : Matrix R R ℂ} {q u : ℕ → Matrix I R ℂ} {a : ℂ}

theorem series_mul (L : ℕ) (q : ℕ → Matrix I R ℂ) (z : ℂ) (B : Matrix R S ℂ) :
    series L q z * B = series L (fun n => q n * B) z := by
  simp only [series, Matrix.sum_mul, Matrix.smul_mul]

omit [Fintype R] in
theorem series_zero (L : ℕ) (z : ℂ) : series L (fun _ => (0 : Matrix I R ℂ)) z = 0 := by
  simp [series]

theorem reflect_right (h : ∀ n, q n * P = q n) (a : ℂ) (L n : ℕ) :
    reflect L q a n * P = reflect L q a n := by
  simp only [reflect, tail, Matrix.sub_mul, Matrix.sum_mul, Matrix.smul_mul, h]

theorem split_gram (hp : Pᴴ = P) (hx : ∀ n, u n * P = 0) (hy : ∀ n, q n * P = q n)
    (L : ℕ) (z : ℂ) :
    series L (fun n => u n + q n) z * (series L (fun n => u n + q n) z)ᴴ =
      series L u z * (series L u z)ᴴ + series L q z * (series L q z)ᴴ := by
  rw [series_add]
  exact orthogonal_gram hp (by simp only [series_mul, hx, series_zero])
    (by simp only [series_mul, hy])

variable [Fintype I]

theorem split_moment (hp : Pᴴ = P) (hx : ∀ n, u n * P = 0) (hy : ∀ n, q n * P = q n)
    (L : ℕ) :
    moment L (fun n => u n + q n) = moment L u + moment L q := by
  unfold moment
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  rw [orthogonal_norm hp (hx n) (hy n), mul_add]

theorem moment_difference (L : ℕ) (q : ℕ → Matrix I R ℂ) (a : ℂ) :
    moment L q - moment L (reflect L q a) =
      (1 - ‖a‖^2) * ∑ n ∈ range L, ‖tail L q a n‖^2 := by
  have ht := telescope L (fun n => ‖tail L q a n‖^2) (by simp [tail_end])
  unfold moment
  rw [← sum_sub_distrib, ← ht, Finset.mul_sum]
  refine sum_congr rfl (fun n hn => ?_)
  rw [← mul_sub, reflected_norm (mem_range.mp hn) a]
  ring

theorem moment_rigidity (ha : ‖a‖ < 1)
    (hm : moment L q ≤ moment L (reflect L q a)) (hz : series L q a = 0) :
    ∀ z, series L q z = 0 := by
  have hp : 0 < 1 - ‖a‖^2 := by nlinarith [norm_nonneg a]
  have he := sub_nonpos.mpr hm
  rw [moment_difference] at he
  have hs := nonpos_of_mul_nonpos_right he hp
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    (le_antisymm hs (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have ht : ∀ n < L, tail L q a (n+1) = 0 := by
    intro n hn
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn) with h | h
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 _ (mem_range.mpr h)))
    · rw [show n + 1 = L from h, tail_end]
  intro z
  rw [series_factor hz, series_congr ht, series_zero, smul_zero]

variable {M : ℂ → Matrix I I ℂ}

theorem minimizer_kernel (h : Represents L q M)
    (hm : ∀ r : ℕ → Matrix I R ℂ, Represents L r M → moment L q ≤ moment L r)
    (ha : ‖a‖ < 1) {x : R → ℂ} (hx : series L q a *ᵥ x = 0) (z : ℂ) :
    series L q z *ᵥ x = 0 := by
  by_cases h0 : x = 0
  · rw [h0, Matrix.mulVec_zero]
  obtain ⟨P, hp, hpp, hz, hpx⟩ := kernel_projection h0 hx
  let v := fun n => q n * P
  let w := fun n => q n - v n
  have hv : ∀ n, v n * P = v n := fun n => by unfold v; rw [Matrix.mul_assoc, hpp]
  have hw : ∀ n, w n * P = 0 :=
    fun n => by unfold w; rw [Matrix.sub_mul, hv]; exact sub_self _
  have hq : (fun n => w n + v n) = q := funext fun n => sub_add_cancel _ _
  have ha' : series L v a = 0 := by rw [series_mul] at hz; exact hz
  have hr := reflect_right hv a L
  have he : Represents L (fun n => w n + reflect L v a n) M := by
    intro ζ hζ
    rw [split_gram hp hw hr, reflected_gram ha' ζ hζ, ← split_gram hp hw hv, hq]
    exact h ζ hζ
  have ht := hm _ he
  have hm' := split_moment hp hw hv L
  rw [hq] at hm'
  rw [hm', split_moment hp hw hr] at ht
  have hv0 := moment_rigidity ha (le_of_add_le_add_left ht) ha' z
  rw [← hpx, Matrix.mulVec_mulVec, series_mul, show series L (fun n => q n * P) z = 0 from hv0,
    Matrix.zero_mulVec]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
