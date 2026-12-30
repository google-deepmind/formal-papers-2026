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

public import Papers.quantum_learning_and_measurement.FisherSupport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Interchange of the envelope and the unbounded gauge optimization
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable {m r q b : ℝ} {A : Mat k → Mat n × Mat n}

/-- `response` is given by `gain m r q (amp Y.1 (twist U W h)) (tag U (twist U W h) Y.2)`. -/
def response (U W : Matrix n k ℂ) (m r q : ℝ) (Y : Mat n × Mat n) (h : Mat k) :=
  gain m r q (amp Y.1 (twist U W h)) (tag U (twist U W h) Y.2)

omit [DecidableEq n] [DecidableEq k] in
theorem response_cont (U W : Matrix n k ℂ) (m r q : ℝ) (Y : Mat n × Mat n) :
    Continuous (response U W m r q Y) := by
  unfold response amp ampSq rp tag twist gain
  fun_prop

omit [DecidableEq k] in
theorem Supports.majorize {Y T : Mat n × Mat n} (hm : 0 ≤ m) (hq : 0 ≤ q)
    {h : Mat k} (hp : Supports V U (twist U W h) Y) (ht : tester V T.1)
    (hs : T.2 ∈ signedSet V) (r : ℝ) :
    response U W m r q T h ≤ response U W m r q Y h :=
  gain_mono hm hq _ (hp.2.2.1 _ ht) (hp.2.2.2 _ hs)

omit [DecidableEq k] in
theorem response_lsc (hm : 0 ≤ m) (hq : 0 ≤ q)
    (hp : ∀ h, Supports V U (twist U W h) (A h)) (r : ℝ) :
    LowerSemicontinuous (fun h => response U W m r q (A h) h) := by
  intro h b hb
  have h1 := (response_cont U W m r q (A h)).lowerSemicontinuous h b hb
  exact h1.mono fun y hy => lt_of_lt_of_le hy
    ((hp y).majorize hm hq (hp h).1 (hp h).2.1 r)

omit [DecidableEq n] [DecidableEq k] in
theorem response_mix (hm : 0 ≤ m) (hq : 0 ≤ q) (r : ℝ) (U W : Matrix n k ℂ)
    {Y : Mat n × Mat n} (hy : Y.1.PosSemidef)
    (h g : Mat k) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (he : a + c = 1) :
    response U W m r q Y (a • h + c • g) ≤
    a*response U W m r q Y h + c*response U W m r q Y g := by
  have hz := gain_mono hm hq r (twist_amp_mix hy U W h g ha hc he)
    (twist_tag_mix U W Y.2 h g he).le
  apply hz.trans
  unfold response gain
  linarith only [congrArg (fun u => 2*cq q*m*r*u) he]

omit [DecidableEq k] in
theorem response_convex (hm : 0 ≤ m) (hq : 0 ≤ q)
    (hp : ∀ h, Supports V U (twist U W h) (A h)) (r : ℝ) :
    ConvexOn ℝ {h : Mat k | h.IsHermitian} (fun h => response U W m r q (A h) h) := by
  refine ⟨all_gauges k,?_⟩
  intro h _ g _ a c ha hc he
  let Y := A (a • h + c • g)
  have hy : Supports V U (twist U W (a • h+c • g)) Y := hp _
  exact (response_mix hm hq r U W (Y := Y) hy.1.1 h g ha hc he).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((hp h).majorize (T := Y) hm hq hy.1 hy.2.1 r) ha)
      (mul_le_mul_of_nonneg_left ((hp g).majorize (T := Y) hm hq hy.1 hy.2.1 r) hc))

omit [DecidableEq k] in
theorem uniform_gauge (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hp : ∀ h, Supports V U (twist U W h) (A h))
    (ht : ∀ h : Mat k, h.IsHermitian →
      ∃ q ∈ Set.Icc (0:ℝ) 1, b ≤ response U W m r q (A h) h) :
    ∃ q ∈ Set.Icc (0:ℝ) 1, ∀ h : Mat k, h.IsHermitian →
      b ≤ response U W m r q (A h) h := by
  refine common_threshold (X := Set.Icc (0:ℝ) 1) (f := fun q h => response U W m r q (A h) h)
    ⟨0,le_rfl,zero_le_one⟩ (convex_Icc 0 1) isCompact_Icc (all_gauges k) ?_ ?_ ?_ ?_ ht
  · intro h _
    unfold response gain cq
    fun_prop
  · exact fun h _ => gain_concave hm hr _ (hp h).nonneg
  · exact fun q hq => (response_lsc hm hq.1 hp r).lowerSemicontinuousOn _
  · exact fun q hq => response_convex hm hq.1 hp r

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
