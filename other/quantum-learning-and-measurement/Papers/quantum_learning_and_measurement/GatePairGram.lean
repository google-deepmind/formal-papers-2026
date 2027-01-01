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

public import Papers.quantum_learning_and_measurement.UnitaryPureSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Binary Gram matrices and the clipped one-call rule

The diagonal entries include the probability of reaching the branch.
The overlap is a modulus. Using a real nonnegative representative lets
the stopping and continuing overlaps be added without cancellation.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

/-- Fields of `Gram` for binary Gram matrices and the clipped one-call rule: `a`, `b`, `c`, `ha`,
`hb`, `hc`, `bound`. -/
@[ext] structure Gram where
  /-- `Gram.a` has type `ℝ`. -/
  a : ℝ
  /-- `Gram.b` has type `ℝ`. -/
  b : ℝ
  /-- `Gram.c` has type `ℝ`. -/
  c : ℝ
  /-- `Gram.ha` has type `0 ≤ a`. -/
  ha : 0 ≤ a
  /-- `Gram.hb` has type `0 ≤ b`. -/
  hb : 0 ≤ b
  /-- `Gram.hc` has type `0 ≤ c`. -/
  hc : 0 ≤ c
  /-- `Gram.bound` has type `c^2 ≤ a*b`. -/
  bound : c^2 ≤ a*b

/-- Fields of `Angle` for binary Gram matrices and the clipped one-call rule: `θ`, `nonneg`, `le`.
-/
structure Angle where
  /-- `Angle.θ` has type `ℝ`. -/
  θ : ℝ
  /-- `Angle.nonneg` has type `0 ≤ θ`. -/
  nonneg : 0 ≤ θ
  /-- `Angle.le` has type `θ ≤ Real.pi/2`. -/
  le : θ ≤ Real.pi/2

/-- `Angle.k` is given by `Real.cos γ.θ`. -/
def Angle.k (γ : Angle) := Real.cos γ.θ
/-- `Angle.s` is given by `Real.sin γ.θ`. -/
def Angle.s (γ : Angle) := Real.sin γ.θ

theorem Angle.hk (γ : Angle) : 0 ≤ γ.k :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, γ.nonneg], γ.le⟩

theorem Angle.hs (γ : Angle) : 0 ≤ γ.s :=
  Real.sin_nonneg_of_nonneg_of_le_pi γ.nonneg (by linarith [Real.pi_pos, γ.le])

theorem Angle.unit (γ : Angle) : γ.k^2 + γ.s^2 = 1 :=
  Real.cos_sq_add_sin_sq _

namespace Gram

instance : Zero Gram := ⟨⟨0,0,0,le_rfl,le_rfl,le_rfl,by norm_num⟩⟩

/-- `fresh` has type `Gram` in binary Gram matrices and the clipped one-call rule. -/
def fresh : Gram := ⟨1,1,1,zero_le_one,zero_le_one,zero_le_one,by norm_num⟩

theorem zero_of_diag {G : Gram} (ha : G.a = 0) (hb : G.b = 0) : G = 0 := by
  have hc : G.c = 0 := by nlinarith [G.bound]
  exact Gram.ext ha hb hc

/-- G can be processed into H, without changing either branch weight. -/
structure Covers (G H : Gram) : Prop where
  /-- `Covers.left` has type `G.a = H.a`. -/
  left : G.a = H.a
  /-- `Covers.right` has type `G.b = H.b`. -/
  right : G.b = H.b
  /-- `Covers.cross` has type `G.c ≤ H.c`. -/
  cross : G.c ≤ H.c

theorem Covers.refl (G : Gram) : G.Covers G := ⟨rfl,rfl,le_rfl⟩

theorem Covers.trans {G H J : Gram} (h : G.Covers H) (h' : H.Covers J) : G.Covers J :=
  ⟨h.left.trans h'.left,h.right.trans h'.right,h.cross.trans h'.cross⟩

theorem Covers.zero {G : Gram} (h : G.Covers 0) : G = 0 :=
  zero_of_diag h.left h.right

/-- A two-label pure instrument adds the three entries separately. -/
structure Split (G P Q : Gram) : Prop where
  /-- `Split.left` has type `G.a = P.a + Q.a`. -/
  left : G.a = P.a + Q.a
  /-- `Split.right` has type `G.b = P.b + Q.b`. -/
  right : G.b = P.b + Q.b
  /-- `Split.cross` has type `G.c = P.c + Q.c`. -/
  cross : G.c = P.c + Q.c

/-- `pair` has type `Gram` in binary Gram matrices and the clipped one-call rule. -/
def pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) : Gram :=
  ⟨‖x‖^2, ‖y‖^2, ‖⟪x,y⟫_ℂ‖, sq_nonneg _, sq_nonneg _, norm_nonneg _, by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x y) 2⟩

/-- `cut` is given by `max 0 (G.c*γ.k - Real.sqrt (G.a*G.b-G.c^2)*γ.s)`. -/
def cut (G : Gram) (γ : Angle) : ℝ :=
  max 0 (G.c*γ.k - Real.sqrt (G.a*G.b-G.c^2)*γ.s)

theorem cut_le (G : Gram) (γ : Angle) : G.cut γ ≤ G.c :=
  max_le G.hc ((sub_le_self _ (mul_nonneg (Real.sqrt_nonneg _) γ.hs)).trans
    (mul_le_of_le_one_right G.hc (Real.cos_le_one _)))

/-- `step` is given by `⟨G.a,G.b,G.cut γ,G.ha,G.hb,le_max_left _ _, (pow_le_pow_left₀ (le_max_left
_ _) (G.cut_le γ) 2).trans G.bound⟩`. -/
def step (G : Gram) (γ : Angle) : Gram :=
  ⟨G.a,G.b,G.cut γ,G.ha,G.hb,le_max_left _ _,
   (pow_le_pow_left₀ (le_max_left _ _) (G.cut_le γ) 2).trans G.bound⟩

theorem Covers.step {G H : Gram} (h : G.Covers H) (γ : Angle) :
    (G.step γ).Covers (H.step γ) := by
  refine ⟨h.left,h.right,max_le_max le_rfl (sub_le_sub
    (mul_le_mul_of_nonneg_right h.cross γ.hk) (mul_le_mul_of_nonneg_right ?_ γ.hs))⟩
  rw [h.left,h.right]
  exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ G.hc h.cross 2) _)

/-- `trim` is given by `⟨G.a,G.b,c,G.ha,G.hb,hc,(pow_le_pow_left₀ hc he 2).trans G.bound⟩`. -/
def trim (G : Gram) (c : ℝ) (hc : 0 ≤ c) (he : c ≤ G.c) : Gram :=
  ⟨G.a,G.b,c,G.ha,G.hb,hc,(pow_le_pow_left₀ hc he 2).trans G.bound⟩

/-- Moduli need only dominate the incoming overlap. Allocate as much
as possible to the first summand and the balance to the second. -/
theorem split_of_le {G P Q : Gram} (ha : G.a = P.a + Q.a) (hb : G.b = P.b + Q.b)
    (hc : G.c ≤ P.c + Q.c) :
    ∃ R T, G.Split R T ∧ R.Covers P ∧ T.Covers Q := by
  let r := min G.c P.c
  have hr : 0 ≤ r := le_min G.hc P.hc
  have hr' : r ≤ P.c := min_le_right _ _
  have ht : 0 ≤ G.c-r := sub_nonneg.mpr (min_le_left _ _)
  have ht' : G.c-r ≤ Q.c := by
    rw [sub_le_comm]
    exact le_min (sub_le_self _ Q.hc) (by linarith)
  exact ⟨P.trim r hr hr',Q.trim (G.c-r) ht ht',
    ⟨ha,hb,(add_sub_cancel _ _).symm⟩,⟨rfl,rfl,hr'⟩,⟨rfl,rfl,ht'⟩⟩

end Gram

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
