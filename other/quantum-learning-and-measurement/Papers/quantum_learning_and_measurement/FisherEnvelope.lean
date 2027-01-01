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

public import Papers.quantum_learning_and_measurement.FisherMaximum
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Solving the amplitude recurrence and bounding the observed information

The maximum of the amplitude norms up to the given budget satisfies a
single quadratic inequality. Its nonnegative root is also a maximum of
affine expressions indexed by q in [0,1]. The finite-outcome bound is
valid at singular processes and for derivatives changing the total mass.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {a b β r x y q : ℝ} {M : ℕ}

/-- The quadratic estimate for any nonnegative sequence satisfying the
one-step bound. No monotonicity of the sequence is necessary. -/
theorem solve_recurrence {f : ℕ → ℝ} (h0 : f 0 = 0) (hf : ∀ l, 0 ≤ f l)
    (hb : 0 ≤ b) (hs : ∀ l : ℕ, f (l+1) ^ 2 ≤
      (l+1 : ℝ) * a ^ 2 + 2 * (l+1 : ℝ) * b * f l + (l+1 : ℝ) * l * b ^ 2)
    (m : ℕ) :
    f m ≤ m * b + Real.sqrt (m * a ^ 2 + 2 * (m : ℝ) ^ 2 * b ^ 2) := by
  have hm : m ∈ Finset.range (m+1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  obtain ⟨l,hl,hmax⟩ := Finset.exists_max_image _ f ⟨m,hm⟩
  refine (hmax m hm).trans ?_
  cases l with
  | zero => rw [h0]; positivity
  | succ l =>
    have hlm : l+1 ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have hl' : l ≤ m := (Nat.le_succ l).trans hlm
    have h₁ : (l : ℝ) + 1 ≤ m := by exact_mod_cast hlm
    have h₂ : (l : ℝ) ≤ m := Nat.cast_le.mpr hl'
    have h₃ := hmax l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl'))
    have h₄ : f (l+1) ^ 2 ≤ (m : ℝ) * a ^ 2 +
        2 * m * b * f (l+1) + (m : ℝ) * m * b ^ 2 := by
      refine (hs l).trans ?_
      have hn := hf l
      gcongr
    apply sub_le_iff_le_add'.mp
    apply Real.le_sqrt_of_sq_le
    linarith only [h₄]

lemma ellipse_upper (x y : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    q * x + Real.sqrt (2 * (1 - q ^ 2)) * y ≤ Real.sqrt (x ^ 2 + 2 * y ^ 2) := by
  have hn : 0 ≤ 2 * (1 - q ^ 2) := by
    linarith only [pow_le_pow_left₀ hq.1 hq.2 2]
  have he := Real.sq_sqrt hn
  apply Real.le_sqrt_of_sq_le
  linarith only [sq_nonneg (Real.sqrt (2 * (1 - q ^ 2)) * x - 2 * q * y),
    congrArg (fun z => z * x ^ 2) he, congrArg (fun z => z * y ^ 2) he]

lemma ellipse_attain (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1,
      q * x + Real.sqrt (2 * (1 - q ^ 2)) * y = Real.sqrt (x ^ 2 + 2 * y ^ 2) := by
  let z := Real.sqrt (x ^ 2 + 2 * y ^ 2)
  have he : z ^ 2 = x ^ 2 + 2 * y ^ 2 := Real.sq_sqrt (by positivity)
  rcases (show 0 ≤ z from Real.sqrt_nonneg _).eq_or_lt with hz | hz
  · have hx' : x = 0 := by nlinarith [sq_nonneg y]
    have hy' : y = 0 := by nlinarith
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [hx',hy']⟩
  have hq : x / z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx hz.le,(div_le_one hz).mpr
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity)))⟩
  have hr : Real.sqrt (2 * (1 - (x/z) ^ 2)) = 2*y/z := by
    apply (Real.sqrt_eq_iff_eq_sq (by linarith only [pow_le_pow_left₀ hq.1 hq.2 2])
      (by positivity)).mpr
    field_simp
    linarith only [he]
  refine ⟨x/z,hq,?_⟩
  rw [hr]
  change x / z * x + 2*y/z * y = z
  field_simp
  linarith only [he]

/-- Exact support functions, including the point a = b = 0. -/
theorem envelope_greatest (ha : 0 ≤ a) (hb : 0 ≤ b) (M : ℕ) :
    IsGreatest ((fun q : ℝ =>
        q * Real.sqrt M * a + (1 + Real.sqrt (2 * (1 - q ^ 2))) * M * b) ''
        Set.Icc (0 : ℝ) 1)
      (M * b + Real.sqrt (M * a ^ 2 + 2 * (M : ℝ) ^ 2 * b ^ 2)) := by
  have he : (Real.sqrt M * a) ^ 2 + 2 * ((M : ℝ)*b) ^ 2 =
      M * a ^ 2 + 2 * (M : ℝ) ^ 2 * b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow]
    ring
  constructor
  · obtain ⟨q,hq,h⟩ := ellipse_attain (x := Real.sqrt M * a) (y := M * b)
      (by positivity) (by positivity)
    rw [he] at h
    refine ⟨q,hq,?_⟩
    dsimp only
    linarith only [h]
  · rintro _ ⟨q,hq,rfl⟩
    have h := ellipse_upper (Real.sqrt M * a) (M * b) hq
    rw [he] at h
    dsimp only
    linarith only [h]

variable {n k Ω : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype k] [Fintype Ω] {V : Submodule ℝ (Mat n)} {U W : Matrix n k ℂ}
  {X D : Mat n} {H : Ω → Mat (Fin M → n)}

theorem amplitude_envelope (hv : traceless V) (hx : proc V (U * Uᴴ))
    (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2)
    (hb : 0 ≤ b) (he : visible V (W * Uᴴ) b) (M : ℕ) :
    maxAmplitude V M U W ≤ M * b + Real.sqrt (M * a ^ 2 + 2 * (M : ℝ) ^ 2 * b ^ 2) :=
  solve_recurrence (f := fun l => maxAmplitude V l U W) (amplitude_zero hv _ _)
    (fun l => maxAmplitude_nonneg hv l _ _) hb (amplitude_rec hv hx hau hb he) M

theorem fisher_le_amplitude (hv : traceless V)
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hH : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    Real.sqrt (fisher H X D) ≤ 2 * maxAmplitude V M U W := by
  have hm := maxAmplitude_nonneg hv M U W
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(fisher_le_energy hX hD hH).trans ?_⟩
  linarith only [amplitude_bound hv M U W _ (effects_psd hH) ht]

/-- Fisher information of any finite joint experiment at any admissible
amplitude derivative. A zero-probability branch contributes zero. -/
theorem fisher_envelope (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (_ha : 0 ≤ a) (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2)
    (hb : ∀ F, tester V F → |(Wᴴ * F * U).trace.im| ≤ β)
    (hr : ∀ F, tester V F → |rp F D| ≤ 2 * r)
    (hH : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    Real.sqrt (fisher H X D) ≤
      2 * (M * (β+r) + Real.sqrt (M * a ^ 2 + 2 * (M : ℝ) ^ 2 * (β+r) ^ 2)) := by
  obtain ⟨hs,he⟩ := gauge_visible hv hD hb hr
  have h := amplitude_envelope hv (hX ▸ hx) hau hs he M
  exact (fisher_le_amplitude hv hX hD hH ht).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))

/-- The envelope has one maximizing q, shared by all joint effects. -/
theorem uniform_envelope_q (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (ha : 0 ≤ a) (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2)
    (hb : ∀ F, tester V F → |(Wᴴ * F * U).trace.im| ≤ β)
    (hr : ∀ F, tester V F → |rp F D| ≤ 2 * r) (M : ℕ) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, maxAmplitude V M U W ≤
      q * Real.sqrt M * a + (1 + Real.sqrt (2 * (1 - q ^ 2))) * M * (β+r) := by
  obtain ⟨hs,he⟩ := gauge_visible hv hD hb hr
  obtain ⟨q,hq,h⟩ := (envelope_greatest ha hs M).1
  exact ⟨q,hq,(amplitude_envelope hv (hX ▸ hx) hau hs he M).trans_eq h.symm⟩

/-- Support form of the upper bound for a specified finite experiment. -/
theorem fisher_envelope_q (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (ha : 0 ≤ a) (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2)
    (hb : ∀ F, tester V F → |(Wᴴ * F * U).trace.im| ≤ β)
    (hr : ∀ F, tester V F → |rp F D| ≤ 2 * r)
    (hH : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (fisher H X D) ≤
      2 * (q * Real.sqrt M * a + (1 + Real.sqrt (2 * (1 - q ^ 2))) * M * (β+r)) := by
  obtain ⟨q,hq,h⟩ := uniform_envelope_q hv hx hX hD ha hau hb hr M
  exact ⟨q,hq,(fisher_le_amplitude hv hX hD hH ht).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))⟩


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
