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

public import Papers.quantum_learning_and_measurement.ReceiverSkyProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The same observed law admits any positive share of phase information
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- `hidden` is given by `prob balanced (k*(x-φ))`. -/
def hidden (φ k x : ℝ) := prob balanced (k*(x-φ))

theorem hidden_law (φ k x : ℝ) : Law (hidden φ k x) := normalized _ _

lemma extra_rate (φ k : ℝ) : Info (hidden φ k) φ (4*k^2) := by
  have hd : HasDerivAt (fun x => k*(x-φ)) k φ := by
    simpa using ((hasDerivAt_id' φ).sub_const φ).const_mul k
  have he : ∀ᶠ h in 𝓝[≠] (0:ℝ), |k*(φ+h-φ)| ≤ 1/10^32 := by
    have hc : Continuous (fun h : ℝ => |k*(φ+h-φ)|) := by fun_prop
    have hh := hc.continuousAt (x:=0) |>.eventually
      (ge_mem_nhds (a:=1/10^32) (by norm_num))
    exact hh.filter_mono nhdsWithin_le_nhds
  refine (rotation_rate hd).congr' ?_
  filter_upwards [he] with h hh
  simp only [hidden,isometry hh (show |k*(φ-φ)| ≤ 1/10^32 by norm_num)]

/-- `extended` is given by `joint (observed x) (hidden φ k x)`. -/
def extended (φ k x : ℝ) := joint (observed x) (hidden φ k x)

theorem extended_law (φ k x : ℝ) : Law (extended φ k x) :=
  joint_law (observed_law _) (hidden_law _ _ _)

theorem unchanged (φ k x : ℝ) :
    (fun a => ∑ b, extended φ k x (a,b)) = observed x :=
  marginal _ (hidden_law _ _ _)

theorem total_rate (φ k : ℝ) : Info (extended φ k) φ (phaseInfo φ + 4*k^2) :=
  product_rate observed_law (hidden_law _ _) (record_rate φ) (extra_rate φ k)

theorem any_share (φ r : ℝ) (hr : 0 < r) (hr' : r ≤ 100) :
    ∃ k I : ℝ, 0 < I ∧ Info (extended φ k) φ I ∧
      (∀ x, (fun a => ∑ b, extended φ k x (a,b)) = observed x) ∧
      100 * phaseInfo φ / I = r := by
  let k := Real.sqrt ((100-r)*phaseInfo φ/(4*r))
  have h := positive_info φ
  have ht : 0 ≤ (100-r)*phaseInfo φ/(4*r) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hr') h.le) (by positivity)
  have hi : 0 < phaseInfo φ + 4*k^2 := by positivity
  refine ⟨k,_,hi,total_rate φ k,unchanged φ k,?_⟩
  rw [div_eq_iff hi.ne',show k^2=_ from Real.sq_sqrt ht]
  field_simp
  ring

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
