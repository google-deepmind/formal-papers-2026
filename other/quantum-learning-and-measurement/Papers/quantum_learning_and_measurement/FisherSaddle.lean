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

public import Papers.quantum_learning_and_measurement.FisherSeminorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A gauge-independent witness of a metrological threshold
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable {δ b : ℝ}

/-- `fit` is given by `δ*amp A.1 (twist U W h) + tag U (twist U W h) A.2`. -/
def fit (U W : Matrix n k ℂ) (δ : ℝ) (A : Mat n × Mat n) (h : Mat k) : ℝ :=
  δ*amp A.1 (twist U W h) + tag U (twist U W h) A.2

omit [DecidableEq n] [DecidableEq k] in
theorem fit_continuous (U W : Matrix n k ℂ) (δ : ℝ) (h : Mat k) :
    Continuous (fun A => fit U W δ A h) := by
  unfold fit amp ampSq rp tag
  fun_prop

omit [DecidableEq n] [DecidableEq k] in
theorem fit_continuous' (U W : Matrix n k ℂ) (δ : ℝ) (A : Mat n × Mat n) :
    Continuous (fit U W δ A) := by
  unfold fit amp ampSq rp tag twist
  fun_prop

omit [DecidableEq k] in
theorem fit_concave (U W : Matrix n k ℂ) (hd : 0 ≤ δ) (h : Mat k) :
    ConcaveOn ℝ ({F | tester V F} ×ˢ signedSet V) (fun A => fit U W δ A h) := by
  refine ⟨(tester_convex V).prod (signedSet_convex V),?_⟩
  rintro ⟨F,S⟩ ⟨hf,_⟩ ⟨G,T⟩ ⟨hg,_⟩ a b ha hb he
  simp only [fit,Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul,tag_sadd]
  linarith only [mul_le_mul_of_nonneg_left (amp_concave hf hg (twist U W h) ha hb he) hd]

omit [DecidableEq n] [DecidableEq k] in
theorem fit_convex (U W : Matrix n k ℂ) (hd : 0 ≤ δ) (hf : F.PosSemidef) (S : Mat n) :
    ConvexOn ℝ {h : Mat k | h.IsHermitian} (fit U W δ (F,S)) := by
  refine ⟨all_gauges k,?_⟩
  intro h _ g _ a b ha hb he
  simp only [fit,smul_eq_mul,twist_tag_mix U W S h g he]
  linarith only [mul_le_mul_of_nonneg_left (twist_amp_mix hf U W h g ha hb he) hd]

omit [DecidableEq k] in
theorem saddle_fit [Nonempty n] (hv : traceless V) (hd : 0 ≤ δ)
    (ht : ∀ h : Mat k, h.IsHermitian →
      ∃ F S : Mat n, tester V F ∧ S ∈ signedSet V ∧ b ≤ fit U W δ (F,S) h) :
    ∃ F S : Mat n, tester V F ∧ S ∈ signedSet V ∧ ∀ h : Mat k, h.IsHermitian →
      b ≤ fit U W δ (F,S) h := by
  have h0 := uniform_tester hv
  have ne : ({F | tester V F} ×ˢ signedSet V).Nonempty :=
    ⟨(_, _),h0,(signedSet_both h0).1⟩
  obtain ⟨⟨F,S⟩,⟨hf,hs⟩,h⟩ := common_threshold (b := b) (f := fit U W δ) ne
    ((tester_convex V).prod (signedSet_convex V))
    ((testers_compact V).prod (signedSet_compact V)) (all_gauges k)
    (fun h _ => fit_continuous U W δ h) (fun h _ => fit_concave U W hd h)
    (fun A _ => (fit_continuous' U W δ A).continuousOn.lowerSemicontinuousOn)
    (fun ⟨_,_⟩ h => fit_convex U W hd (show tester V _ from h.1).1 _) (by
      intro h hh
      obtain ⟨F,S,hf,hs,hb⟩ := ht h hh
      exact ⟨(F,S),⟨hf,hs⟩,hb⟩)
  exact ⟨F,S,hf,hs,h⟩

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
