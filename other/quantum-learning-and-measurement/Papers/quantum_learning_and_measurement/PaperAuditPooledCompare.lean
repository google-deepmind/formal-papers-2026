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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledProjection

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Completing a square for the charge of a query
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {Z : Type} [Fintype Z] {P Q : Mat Z} {α u s t : ℝ}
variable [DecidableEq Z]

lemma rank_bound (hp : Projector P) {A B : Mat Z} (ha : A.PosSemidef)
    {d f k : ℝ}
    (he : A * B = d • (1 : Mat Z)) (hf : P * B * P = f • P)
    (hu : 0 ≤ u) (hk : k * d = u) (hle : k * f ≤ 1) : u • P ≤ A := by
  let L := 1 - k • (B * P)
  have hl : A * L = A - u • P := by
    unfold L
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,
      he,Matrix.smul_mul,Matrix.one_mul,smul_smul,hk]
  have hm : Lᴴ * A = A - u • P := by
    have h := congrArg Matrix.conjTranspose hl
    have hr : (A - u • P)ᴴ = A - u • P := by
      rw [conjTranspose_sub,ha.isHermitian.eq,conjTranspose_smul,star_trivial,hp.herm]
    rwa [conjTranspose_mul,ha.isHermitian.eq,hr] at h
  have hn : Lᴴ * A * L + (u*(1-k*f)) • P = A - u • P := by
    rw [hm,Matrix.sub_mul,hl,Matrix.smul_mul]
    have hpl : P * L = (1-k*f) • P := by
      unfold L
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,hf,
        smul_smul,sub_smul,one_smul]
    rw [hpl,smul_smul,sub_add_cancel]
  rw [Matrix.le_iff,← hn]
  exact (ha.conjTranspose_mul_mul_same L).add (hp.psd.smul (mul_nonneg hu
    (sub_nonneg.mpr hle)))

/-- Exact scalar test for the projection inequality used both for
calling a device and for stopping. No floating point decision. -/
def Check (α u s t : ℝ) : Prop :=
  0 ≤ u ∧ 0 < s ∧ 0 < s+t ∧ u*(s+(1-α)*t) ≤ s*(s+t)

theorem compare (hp : Projector P) (hq : Projector Q) (ha : P * Q * P = α • P)
    (h : Check α u s t) :
    u • P ≤ price s t Q := by
  obtain ⟨hu,hs,ht,hw⟩ := h
  have hd := mul_pos hs ht
  apply rank_bound hp (hq.price_psd hs.le ht.le) (hq.product s t) (sandwich hp ha s t)
    hu (k := u/(s*(s+t))) (div_mul_cancel₀ _ hd.ne')
  rw [div_mul_eq_mul_div,div_le_one hd]
  exact hw

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
