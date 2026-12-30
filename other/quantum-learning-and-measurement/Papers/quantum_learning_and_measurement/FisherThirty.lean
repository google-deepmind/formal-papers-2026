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

public import Papers.quantum_learning_and_measurement.FisherUpper
public import Papers.quantum_learning_and_measurement.PhaseFisherPath

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two one-copy programs for finite-budget quantum metrology
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable [Nonempty n] {M : ℕ}

omit [DecidableEq k] in
theorem upper_exact (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hz : ∀ F, tester V F → rp F D = 0) (M : ℕ) :
    jAll V M X D ≤ (547/100)^2 * max (M*jOne V X D) (R V M X D ^ 2) := by
  have h := residual_upper hv hx hX had (le_refl 0) (fun _ hf => by simp [hz _ hf]) M
  rw [mul_zero,add_zero] at h
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (jAll_nonneg hv hx hX had M),mul_pow] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hj := jOne_nonneg hv hX had.choose_spec
  rcases le_total (Real.sqrt (M*jOne V X D)) (R V M X D) with ht|ht
  · rw [max_eq_right ht]
    exact le_max_right _ _
  rw [max_eq_left ht,Real.sq_sqrt (by positivity)]
  exact le_max_left _ _

omit [DecidableEq k] in
theorem upper_thirty (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hz : ∀ F, tester V F → rp F D = 0) (M : ℕ) :
    jAll V M X D ≤ 30 * max (M*jStar V X D) (R V M X D ^ 2) := by
  have hj := jOne_nonneg hv hX had.choose_spec
  apply design_slack (by positivity) (sq_nonneg _) _ (upper_exact hv hx hX had hz M)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (regular_fraction hv hX had) (Nat.cast_nonneg _)

variable {f : ℝ → Mat n} {l t r : ℝ}

/-- A two-sided comparison on any differentiable path of valid processes.
The center is the supremum computed from actual outcome probabilities.
At a rank change, use the same positive-probability convention on all three terms. -/
theorem two_programs (hv : traceless V) (ht : t ∈ Set.Ioo l r)
    (hp : ∀ x ∈ Set.Ioo l r, proc V (f x)) (hf : HasDerivAt f D t) (hm : 1 ≤ M) :
    let J := sSup {j | ∃ (q : ℕ) (H : Fin q → Mat (Fin M → n)),
      (∀ i, (H i).PosSemidef) ∧ normalized V (∑ i, H i) ∧ j = lawInformation H f t}
    max (M*jOne V (f t) D) (R V M (f t) D ^ 2) ≤ J ∧
      J ≤ 30 * max (M*jStar V (f t) D) (R V M (f t) D ^ 2) := by
  have hx := hp t ht
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hx.1.nonneg
  rw [star_eq_conjTranspose] at hU
  obtain ⟨_,_,_,_,hz,had⟩ := curve_data ht hp hf hU
  dsimp only
  rw [lawValues_eq V M hx.1 hf]
  exact ⟨metrology_lower hv hx hU had hm,upper_thirty hv hx hU had hz M⟩

/-- Both experiments are finite. Choosing the larger certified score
works without searching through many-copy measurements. -/
theorem attained_thirty (hv : traceless V) (ht : t ∈ Set.Ioo l r)
    (hp : ∀ x ∈ Set.Ioo l r, proc V (f x)) (hf : HasDerivAt f D t) (hm : 1 ≤ M) :
    ∃ (G : n → Mat n) (H K : Mat (Fin M → n)),
      (∀ i, (G i).PosSemidef) ∧ tester V (∑ i, G i) ∧ testerFloor n ≤ ∑ i, G i ∧
      (∀ y, (independent M G y).PosSemidef) ∧ normalized V (∑ y, independent M G y) ∧
      joint V H K ∧ lawInformation (independent M G) f t = M*jStar V (f t) D ∧
      (R V M (f t) D)^2 ≤ lawInformation (bitEffects H K) f t ∧
      jAll V M (f t) D ≤ 30 *
        (if (R V M (f t) D)^2 ≤ M*jStar V (f t) D then lawInformation (independent M G) f t
          else lawInformation (bitEffects H K) f t) := by
  obtain ⟨G,H,K,hg,htest,hfloor,hi,hn,hj,he,_,hfi,_⟩ :=
    attained_curve_designs hv ht hp hf hm
  refine ⟨G,H,K,hg,htest,hfloor,hi,hn,hj,he,hfi,?_⟩
  have h := (two_programs hv ht hp hf hm).2
  rw [lawValues_eq V M (hp t ht).1 hf] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  split
  next hle => rw [he,max_eq_left hle]
  next hgt => rw [max_eq_right (le_of_not_ge hgt)]; exact hfi

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
