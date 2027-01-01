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

public import Papers.quantum_learning_and_measurement.WordBinaryPolynomial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Upper bound for the family of permissible words

The same polynomial bound applies after summing over all words.
The vanishing score case follows by rescaling with any larger positive
number, without dividing by a possibly vanishing word probability.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.WordBinary
open WordFamily

variable {ι Ω : Type} {n : ι → Type} [Fintype Ω] [∀ i, Fintype (n i)]
  [DecidableEq ι] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n} {X Y : ∀ i, Mat (n i)} {κ : ℝ}
  {H : ∀ w, Bool → Mat (Row n (slots w))}

theorem advantage_le_one (h : Test slots S H) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i)) :
    |accept slots H Y - accept slots H X| ≤ 1 := by
  obtain ⟨x₀, x₁⟩ := accept_mem h hx
  obtain ⟨y₀, y₁⟩ := accept_mem h hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem focal (h : Test slots S H) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i)) (hk : 0 < κ) (z : ℂ) :
    let A := outcome slots H X Y κ true
    let B := outcome slots H X Y κ false
    (A - B).eval z + 1 = 2 * A.eval z ∧ (A - B).eval z - 1 = -(2 * B.eval z) := by
  have hs := congrArg (Polynomial.eval z) (outcome_sum h hx hy hk)
  rw [Polynomial.eval_add, Polynomial.eval_one] at hs
  dsimp only
  rw [Polynomial.eval_sub, ← hs]
  constructor <;> ring

section Positive

variable [∀ i, Nonempty (n i)]

theorem ellipse (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    (hk : 0 < κ) (hm : ∀ w, wordK S X Y (slots w) ≤ κ) (z : ℂ) (hz : ‖z‖ < 1) :
    let P := outcome slots H X Y κ true - outcome slots H X Y κ false
    ‖P.eval z + 1‖ + ‖P.eval z - 1‖ ≤ 2 * √2 := by
  obtain ⟨e, f⟩ := focal h hx hy hk z
  dsimp only
  rw [e, f, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, ← mul_add]
  exact mul_le_mul_of_nonneg_left (outcome_disk h hv hx hy hk hm hz) (by norm_num)

theorem positive_upper (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    (hk : 0 < κ) (hm : ∀ w, wordK S X Y (slots w) ≤ κ) :
    |accept slots H Y - accept slots H X| ≤ 21/32 * κ := by
  let P := outcome slots H X Y κ true - outcome slots H X Y κ false
  have he (z : ℂ) : P.eval z = 2 * (outcome slots H X Y κ true).eval z - 1 :=
    eq_sub_of_add_eq (focal h hx hy hk z).1
  obtain ⟨h₀,h₁⟩ := endpoints h hx hy hk
  have hid : ‖(P.eval ((κ : ℂ) / 2) - P.eval (-((κ : ℂ) / 2))) / 2‖ =
      |accept slots H Y - accept slots H X| := by
    rw [he, he, h₀, h₁]
    rw [show (2 * (accept slots H Y : ℂ) - 1 - (2 * (accept slots H X : ℂ) - 1)) / 2 =
      ((accept slots H Y - accept slots H X : ℝ) : ℂ) by rw [Complex.ofReal_sub]; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hp := PhaseUpper.signed_polynomial P (ellipse h hv hx hy hk hm) κ hk.le
  rw [hid] at hp
  exact (hp (advantage_le_one h hx hy)).1

end Positive

variable [Nonempty Ω]

/-- `maxK` is given by `Finset.univ.sup' Finset.univ_nonempty (fun w => wordK S X Y (slots w))`.
-/
def maxK (slots : Ω → Finset ι) (S : Stream.Spaces n) (X Y : ∀ i, Mat (n i)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w => wordK S X Y (slots w))

omit [DecidableEq ι] in
theorem wordK_le (slots : Ω → Finset ι) (S : Stream.Spaces n)
    (X Y : ∀ i, Mat (n i)) (w : Ω) : wordK S X Y (slots w) ≤ maxK slots S X Y :=
  Finset.le_sup' (fun w => wordK S X Y (slots w)) (Finset.mem_univ w)

omit [DecidableEq ι] in
theorem maxK_eq (slots : Ω → Finset ι) (S : Stream.Spaces n) (X Y : ∀ i, Mat (n i)) :
    ∃ w, maxK slots S X Y = wordK S X Y (slots w) := by
  obtain ⟨w, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun w => wordK S X Y (slots w))
  exact ⟨w, he⟩

variable [∀ i, Nonempty (n i)]

omit [DecidableEq ι] in
theorem maxK_nonneg (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    0 ≤ maxK slots S X Y := by
  obtain ⟨w, he⟩ := maxK_eq slots S X Y
  rw [he, wordK]
  exact Stream.kappa_nonneg (fun i => hv i) (fun i => hx i) (fun i => hy i)

theorem upper (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    |accept slots H Y - accept slots H X| ≤ min 1 (21/32 * maxK slots S X Y) := by
  refine le_min (advantage_le_one h hx hy) ?_
  apply le_of_forall_pos_le_add
  intro ε hε
  have hk : 0 < maxK slots S X Y + ε := add_pos_of_nonneg_of_pos (maxK_nonneg slots hv hx hy) hε
  have hb := positive_upper h hv hx hy hk
    (fun w => (wordK_le slots S X Y w).trans (le_add_of_nonneg_right hε.le))
  linarith only [hb, hε]


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
