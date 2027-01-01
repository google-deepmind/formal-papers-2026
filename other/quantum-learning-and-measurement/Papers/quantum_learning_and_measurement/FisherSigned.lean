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

public import Papers.quantum_learning_and_measurement.FisherVisible
public import Papers.quantum_learning_and_measurement.FisherOneBase
public import Mathlib.Analysis.Convex.Join

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Signed pairs of tester normalizations

A linear functional optimized over this compact convex hull has
the same maximum as the absolute value on individual testers.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

open scoped Pointwise

/-- `signedSet` is given by `convexJoin ℝ {F | tester V F} (-{F | tester V F})`. -/
def signedSet (V : Submodule ℝ (Mat n)) : Set (Mat n) :=
  convexJoin ℝ {F | tester V F} (-{F | tester V F})

theorem signedSet_iff : S ∈ signedSet V ↔
    ∃ F G : Mat n, tester V F ∧ tester V G ∧
      ∃ p p' : ℝ, 0 ≤ p ∧ 0 ≤ p' ∧ p+p' = 1 ∧ S = p • F - p' • G := by
  rw [signedSet,mem_convexJoin]
  constructor
  · rintro ⟨F,hf,G,hg,p,p',hp,hp',he,rfl⟩
    exact ⟨F,-G,hf,hg,p,p',hp,hp',he,by simp [sub_eq_add_neg]⟩
  · rintro ⟨F,G,hf,hg,p,p',hp,hp',he,rfl⟩
    exact ⟨F,hf,-G,show tester V (- -G) by simpa,p,p',hp,hp',he,
      by simp [sub_eq_add_neg]⟩

theorem tester_convex (V : Submodule ℝ (Mat n)) :
    Convex ℝ {F | tester V F} :=
  fun _ hf _ hg _ _ ha hb he => tester.mix hf hg ha hb he

theorem signedSet_convex (V : Submodule ℝ (Mat n)) :
    Convex ℝ (signedSet V) :=
  (tester_convex V).convexJoin (tester_convex V).neg

theorem signedSet_compact [Nonempty n] (V : Submodule ℝ (Mat n)) :
    IsCompact (signedSet V) := by
  let T := {F | tester V F}
  let g : ℝ × Mat n × Mat n → Mat n := fun y => y.1 • y.2.1 - (1-y.1) • y.2.2
  have he : signedSet V = g '' (Set.Icc (0:ℝ) 1 ×ˢ T ×ˢ T) := by
    ext Y
    rw [signedSet_iff]
    constructor
    · rintro ⟨F,G,hf,hg,p,q,hp,hq,h,rfl⟩
      exact ⟨(p,F,G),⟨⟨hp,by linarith⟩,hf,hg⟩,by simp [g,show 1-p=q by linarith]⟩
    · rintro ⟨⟨p,F,G⟩,⟨⟨hp,hp'⟩,hf,hg⟩,rfl⟩
      exact ⟨F,G,hf,hg,p,1-p,hp,sub_nonneg.mpr hp',by ring,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod ((testers_compact V).prod (testers_compact V))).image
    (by unfold g; fun_prop)

theorem signedSet_both (hf : tester V F) : F ∈ signedSet V ∧ -F ∈ signedSet V :=
  ⟨signedSet_iff.mpr ⟨F,F,hf,hf,1,0,by norm_num,by norm_num,by norm_num,by simp⟩,
   signedSet_iff.mpr ⟨F,F,hf,hf,0,1,by norm_num,by norm_num,by norm_num,by simp⟩⟩

omit [DecidableEq n] [DecidableEq k] in
theorem tag_sadd (U W : Matrix n k ℂ) (a b : ℝ) (F G : Mat n) :
    tag U W (a • F+b • G) = a * tag U W F+b * tag U W G := by
  simp [tag,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

omit [DecidableEq n] [DecidableEq k] in
theorem tag_ssub (U W : Matrix n k ℂ) (a b : ℝ) (F G : Mat n) :
    tag U W (a • F-b • G) = a * tag U W F-b * tag U W G := by
  simp [tag,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]

omit [DecidableEq n] [DecidableEq k] in
theorem tag_continuous (U W : Matrix n k ℂ) : Continuous (tag U W) := by
  unfold tag
  fun_prop

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
