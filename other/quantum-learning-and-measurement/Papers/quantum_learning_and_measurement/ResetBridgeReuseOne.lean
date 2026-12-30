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

public import Papers.quantum_learning_and_measurement.ResetBridgeReusePhase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Single-copy rates on the open segment, including singular endpoints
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


omit [Nonempty n] [DecidableEq n] in
theorem tangent (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    respects (mid X Y) (Y-X) := by
  intro G hg
  have hs : (X+Y)*G = 0 := by
    rw [mid,Matrix.smul_mul] at hg
    exact (smul_eq_zero.mp hg).resolve_left (by norm_num)
  have he : Gᴴ*X*G + Gᴴ*Y*G = 0 := by
    rw [← Matrix.add_mul,← Matrix.mul_add,Matrix.mul_assoc,hs,Matrix.mul_zero]
  have ha := (hx.conjTranspose_mul_mul_same G).nonneg
  have hb := (hy.conjTranspose_mul_mul_same G).nonneg
  have hu : Gᴴ*X*G = 0 := le_antisymm ((le_add_of_nonneg_right hb).trans_eq he) ha
  rw [hu,zero_add] at he
  rw [Matrix.mul_sub,Matrix.sub_mul,hu,he,sub_zero]

omit [Nonempty n] [Fintype n] in
lemma along (hx : proc V X) (hy : proc V Y) :
    ∀ t ∈ Set.Ioo (0:ℝ) 1, proc V (blend X Y t) := fun _ ht => hx.blend hy ht.1.le ht.2.le

omit [Nonempty n] in
theorem amplitude (hx : proc V X) (hy : proc V Y) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ U W : Mat n, blend X Y t = U*Uᴴ ∧ Y-X = W*Uᴴ+U*Wᴴ := by
  have hp := (along hx hy _ ht).1
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hp.nonneg
  rw [star_eq_conjTranspose] at hU
  have hh := (tangent hx.1 hy.1).move hx.1 hy.1 ht
  obtain ⟨W,hW⟩ := hh.lift hp.isHermitian (hy.1.isHermitian.sub hx.1.isHermitian) hU
  exact ⟨U,W,hU,hW⟩

theorem local_rate (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    jStar V (blend X Y t) (Y-X) ≤ jOne V (mid X Y) (Y-X) / tau t := by
  obtain ⟨_,_,hU,hW⟩ := amplitude hx hy ht
  obtain ⟨_,hp,htot,_,he,_⟩ := regular_optimum hv hU ⟨_,hW⟩
  rw [← he]
  exact (oneFisher_le_jOne hU hW hp htot).trans (segment_information hv hx hy
    (tangent hx.1 hy.1) (hy.1.isHermitian.sub hx.1.isHermitian) ht)

theorem proxy_one (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (m b : ℕ) :
    (m:ℝ) * jStar V (blend X Y t) (Y-X) ≤ charge b m * proxy V X Y b^2 / tau t := by
  have hh := mul_le_mul_of_nonneg_left (local_rate hv hx hy ht) (Nat.cast_nonneg m)
  rw [← mul_div_assoc] at hh
  rw [proxy_sq]
  refine hh.trans (div_le_div_of_nonneg_right (mul_le_mul (charge_le b m)
    (le_max_left _ _) ?_ (charge_nonneg _ _)) (tau_pos ht).le)
  exact information_nonneg hv (hx.mid hy).1 (tangent hx.1 hy.1)
    (hy.1.isHermitian.sub hx.1.isHermitian)

end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
