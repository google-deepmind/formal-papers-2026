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

public import Papers.quantum_learning_and_measurement.ResetBridgeReuseSegment
public import Papers.quantum_learning_and_measurement.ResetBridgeStateCopies

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Additivity when the tester total is unique, in particular for states
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


variable {U : Mat n}

theorem sole_tester (hv : traceless V) (hf : ∀ F G, tester V F → tester V G → F = G)
    (hx : proc V X) (hU : X = U * Uᴴ) (had : ∃ W : Mat n, D = W * Uᴴ + U * Wᴴ)
    (hz : ∀ F, tester V F → rp F D = 0) (m : ℕ) :
    jAll V m X D = (m:ℝ)*jOne V X D := by
  refine le_antisymm ?_ (independent_lower hv hx hU had m)
  obtain ⟨W,s,hd,_,ha,hs⟩ := optimal_amplitude hv hU had
  have hu : proc V (U*Uᴴ) := hU ▸ hx
  let F := ((Fintype.card n : ℝ)⁻¹) • (1 : Mat n)
  have ht : tester V F := uniform_tester hv
  let u := tag U W F
  let T := twist U W (u • 1)
  have hh : (u • (1 : Mat n)).IsHermitian := Matrix.isHermitian_one.smul (star_trivial u)
  have hD : D = T*Uᴴ+U*Tᴴ := hd.trans (twist_tangent U W hh).symm
  have hA (G : Mat n) (hg : tester V G) : rp G (T*Tᴴ) ≤ s^2 := by
    rw [hf G F hg ht]
    change ampSq F (twist U W (u • 1)) ≤ _
    rw [twist_center hu ht]
    change ampSq F W - 2*u*u + u^2 ≤ _
    nlinarith only [show ampSq F W ≤ s^2 from ha _ ht,sq_nonneg u]
  have hB (G : Mat n) (hg : tester V G) : |(Tᴴ*G*U).trace.im| ≤ 0 := by
    rw [hf G F hg ht]
    change |tag U (twist U W (u • 1)) F| ≤ 0
    rw [twist_tag U W hh,rp_smul,rp_one,privateState_trace hu ht,Complex.one_re,mul_one]
    rw [show tag U W F = u from rfl,sub_self,abs_zero]
  have h := jAll_envelope hv hx hU hD hA hB (r:=0)
    (fun G hg => by rw [hz G hg,abs_zero,mul_zero]) m
  simp only [add_zero,mul_zero,zero_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at h
  have he := (Real.sqrt_le_iff.mp h).2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at he
  exact he.trans_eq (by rw [← hs];ring)

open Testing.State

theorem state_info (hx : proc (space n) X) (hy : proc (space n) Y)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    jAll (space n) m (blend X Y t) (Y-X) = (m:ℝ)*jOne (space n) (blend X Y t) (Y-X) := by
  obtain ⟨_,_,hu,hw⟩ := amplitude hx hy ht
  apply sole_tester (proper n) (fun _ _ hf hg =>
    (tester_eq.mp hf).trans (tester_eq.mp hg).symm) (along hx hy t ht) hu ⟨_,hw⟩
  intro F hf
  rw [rp_comm,rp,difference_zero hx hy F hf,Complex.zero_re]

end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
