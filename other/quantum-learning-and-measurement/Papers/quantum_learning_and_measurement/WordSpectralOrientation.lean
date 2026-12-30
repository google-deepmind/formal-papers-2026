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

public import Papers.quantum_learning_and_measurement.WordSpectralHalfPlane

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Centering the spectrum and attaining both extreme phases
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open Real
variable {n : Type} [Fintype n] {e : n → ℂ} {b : ℝ}

/-- `phase` is given by `Complex.exp ((x:ℂ) * Complex.I)`. -/
def phase (x : ℝ) := Complex.exp ((x:ℂ) * Complex.I)

lemma phase_abs (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase, phase, phase, Complex.ofReal_add,add_mul, Complex.exp_add]

lemma phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [phase,phase,← Complex.exp_conj,Complex.ofReal_neg,map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg,neg_mul]

lemma phase_re (x : ℝ) : (phase x).re = cos x := Complex.exp_ofReal_mul_I_re _

lemma phase_zero : phase 0 = 1 := by simp [phase]

/-- Fields of `Arc` for centering the spectrum and attaining both extreme phases: `turn`, `angle`,
`unit`, `point`, `bound`, `low`, `high`. -/
structure Arc (e : n → ℂ) (b : ℝ) where
  /-- `Arc.turn` has type `ℂ`. -/
  turn : ℂ
  /-- `Arc.angle` has type `n → ℝ`. -/
  angle : n → ℝ
  /-- `Arc.unit` has type `‖turn‖ = 1`. -/
  unit : ‖turn‖ = 1
  /-- `Arc.point` has type `∀ j, turn * e j = phase (angle j)`. -/
  point : ∀ j, turn * e j = phase (angle j)
  /-- `Arc.bound` has type `∀ j, |angle j| ≤ b`. -/
  bound : ∀ j, |angle j| ≤ b
  /-- `Arc.low` has type `∃ j, angle j = -b`. -/
  low : ∃ j, angle j = -b
  /-- `Arc.high` has type `∃ j, angle j = b`. -/
  high : ∃ j, angle j = b

variable [Nonempty n]

omit [Fintype n] in
theorem short_arc [Finite n] (he : ∀ j, ‖e j‖ = 1) (h : (0 : ℂ) ∉ convexHull ℝ (Set.range e)) :
    ∃ b ∈ Ico 0 (π/2), Nonempty (Arc e b) := by
  let _ := Fintype.ofFinite n
  obtain ⟨p,hp,hpos⟩ := orient h
  let a j := Complex.arg (p*e j)
  have hb (j : n) : |a j| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hpos j))
  have ht (j : n) : phase (a j) = p*e j := by
    simpa only [a,phase,norm_mul,hp,he,one_mul,Complex.ofReal_one] using
      Complex.norm_mul_exp_arg_mul_I (p * e j)
  obtain ⟨l,_,hl⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  obtain ⟨r,_,hr⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
  let c := (a l + a r)/2
  have hr' (i : n) := hr i (Finset.mem_univ i)
  have hl' (i : n) := hl i (Finset.mem_univ i)
  refine ⟨(a r-a l)/2,⟨by linarith [hr' l],by linarith [abs_lt.mp (hb l),abs_lt.mp (hb r)]⟩,
    ⟨⟨phase (-c)*p,fun j => -c+a j,by rw [norm_mul, phase_abs,hp,one_mul],
      fun j => ?_,fun j => ?_,⟨l,?_⟩,⟨r,?_⟩⟩⟩⟩
  · rw [phase_add,ht,mul_assoc]
  · unfold c
    exact abs_le.mpr ⟨by linarith [hl' j],by linarith [hr' j]⟩
  · unfold c; ring
  · unfold c; ring

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
