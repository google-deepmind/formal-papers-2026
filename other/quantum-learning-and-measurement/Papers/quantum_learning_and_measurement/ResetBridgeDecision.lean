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

public import Papers.quantum_learning_and_measurement.ResetBridgeStateCopies

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Arbitrary finite readouts and randomized decisions
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]
namespace Decision
variable {H : Ω → Mat (Fin M → n)} {q : Ω → ℝ}


/-- `Valid` is given by `(∀ y, (H y).PosSemidef) ∧ normalized V (∑ y, H y)`. -/
def Valid (V : Submodule ℝ (Mat n)) (H : Ω → Mat (Fin M → n)) : Prop :=
  (∀ y, (H y).PosSemidef) ∧ normalized V (∑ y, H y)

/-- `Rule` is given by `∀ i, 0 ≤ q i ∧ q i ≤ 1`. -/
def Rule (q : Ω → ℝ) : Prop := ∀ i, 0 ≤ q i ∧ q i ≤ 1

/-- `accept` is given by `∑ i, q i • H i`. -/
def accept (H : Ω → Mat (Fin M → n)) (q : Ω → ℝ) :=
  ∑ i, q i • H i

/-- `law` is given by `rp (H i) (copies M X)`. -/
def law (H : Ω → Mat (Fin M → n)) (X : Mat n) (i : Ω) :=
  rp (H i) (copies M X)

/-- `success` is given by `(∑ i, ((1-q i)*law H X i + q i*law H Y i))/2`. -/
def success (H : Ω → Mat (Fin M → n)) (X Y : Mat n) (q : Ω → ℝ) :=
  (∑ i, ((1-q i)*law H X i + q i*law H Y i))/2

/-- `variation` is given by `(∑ i, |law H Y i - law H X i|)/2`. -/
def variation (H : Ω → Mat (Fin M → n)) (X Y : Mat n) :=
  (∑ i, |law H Y i - law H X i|)/2

omit [Nonempty n] in
theorem Valid.mass (h : Valid V H) (hx : proc V X) : ∑ i, law H X i = 1 := by
  have ht := congrArg Complex.re (h.2.copies hx)
  simpa only [law,rp,Matrix.sum_mul,trace_sum,Complex.re_sum,Complex.one_re] using ht

omit [Nonempty n] in
theorem Valid.nonneg (h : Valid V H) (hx : proc V X) (i : Ω) : 0 ≤ law H X i :=
  rp_nonneg (h.1 i) (copies_psd _ hx.1)

omit [Nonempty n] in
theorem Valid.binary (h : Valid V H) (hq : Rule q) :
    joint V (accept H q) (accept H (1-q)) := by
  refine ⟨Matrix.posSemidef_sum _ fun i _ => (h.1 i).smul (hq i).1,
    Matrix.posSemidef_sum _ fun i _ => (h.1 i).smul (sub_nonneg.mpr (hq i).2),?_⟩
  rw [accept,accept,← Finset.sum_add_distrib]
  simp only [Pi.sub_apply,Pi.one_apply,← add_smul,add_sub_cancel,one_smul]
  exact h.2

omit [DecidableEq n] [Nonempty n] in
theorem read (H : Ω → Mat (Fin M → n)) (q : Ω → ℝ) (X : Mat n) :
    rp (accept H q) (copies M X) = ∑ i, q i * law H X i := by
  simp only [accept,law,rp,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,
    Complex.re_sum,Complex.smul_re,smul_eq_mul]

omit [Nonempty n] in
theorem Valid.success_eq (h : Valid V H) (hx : proc V X) (Y : Mat n) (q : Ω → ℝ) :
    success H X Y q = (1 + (rp (accept H q) (copies M Y) -
      rp (accept H q) (copies M X)))/2 := by
  rw [success,read,read]
  simp only [sub_mul,one_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,h.mass hx]
  ring

theorem Valid.upper (h : Valid V H) (hv : traceless V)
    (hx : proc V X) (Y : Mat n) (hq : Rule q) :
    success H X Y q ≤ (1+tAll V M X Y)/2 := by
  rw [h.success_eq hx]
  exact div_le_div_of_nonneg_right (add_le_add_right
    ((le_abs_self _).trans ((h.binary hq).le_tAll hv _ _)) _) (by norm_num)

end Decision
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
