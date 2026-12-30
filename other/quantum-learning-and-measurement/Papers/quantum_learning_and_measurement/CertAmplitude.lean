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

public import Papers.quantum_learning_and_measurement.EchoChannelSimulation
public import Papers.quantum_learning_and_measurement.EchoObstructDiamond

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A distinguished Kraus operator from one reference input

For any complete Kraus family and unit vector r, the complex overlaps
with the nominal output form a vector of norm at most one. A single
slack coordinate completes it to unit length. Removing this direction
and adding its coherent sum as the first Kraus operator preserves the
entire channel, including its action on an external reference.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.Certification
open Phase.UnitaryMemory

variable {D κ : Type} [Fintype D] [DecidableEq D] [Fintype κ]

/-- `certOverlap` is given by `⟪act U r,act (K j) r⟫_ℂ`. -/
def certOverlap (K : κ → Mat D) (U : Mat D) (r : Ket D) (j : κ) :=
  ⟪act U r,act (K j) r⟫_ℂ

/-- `certAmplitude` is given by `∑ j, conj (certOverlap K U r j) • K j`. -/
def certAmplitude (K : κ → Mat D) (U : Mat D) (r : Ket D) :=
  ∑ j, conj (certOverlap K U r j) • K j

lemma cert_energy (K : κ → Mat D) (hk : ∑ j, (K j)ᴴ * K j = 1) (r : Ket D) :
    ∑ j, ‖act (K j) r‖ ^ 2 = ‖r‖ ^ 2 := by
  have h : ∑ j, ⟪act (K j) r,act (K j) r⟫_ℂ = ⟪r,r⟫_ℂ := by
    simp only [act_inner]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hk, Matrix.one_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm r.ofLp]
  simpa only [map_sum, inner_self_eq_norm_sq] using congrArg RCLike.re h

lemma cert_overlap_bound (K : κ → Mat D) (hk : ∑ j, (K j)ᴴ * K j = 1)
    {U : Mat D} (hu : Uᴴ * U = 1) {r : Ket D} (hr : ‖r‖ = 1) :
    ∑ j, ‖certOverlap K U r j‖ ^ 2 ≤ 1 := by
  have hu' : ‖act U r‖ ≤ 1 := (Isometric.contracts hu r).trans_eq hr
  calc
    _ ≤ ∑ j, ‖act (K j) r‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu')
    _ = 1 := by rw [cert_energy K hk, hr, one_pow]

/-- `certAugment` in A distinguished Kraus operator from one reference input. -/
def certAugment (K : κ → Mat D) (w : κ → ℂ) (B : Mat D) : Option (Option κ) → Mat D
  | none => B
  | some none => Real.sqrt (1 - ∑ j, ‖w j‖ ^ 2) • B
  | some (some j) => K j - w j • B

lemma cert_scalar_residual {w : κ → ℂ} (hw : ∑ j, ‖w j‖ ^ 2 ≤ 1)
    (x y : κ → ℂ) {b c : ℂ} (hb : b = ∑ j, conj (w j) * x j)
    (hc : c = ∑ j, conj (w j) * y j) :
    b * conj c + ((Real.sqrt (1 - ∑ j, ‖w j‖ ^ 2) : ℂ) * b *
        conj ((Real.sqrt (1 - ∑ j, ‖w j‖ ^ 2) : ℂ) * c) +
      ∑ j, (x j - w j * b) * conj (y j - w j * c)) =
      ∑ j, x j * conj (y j) := by
  have he : (∑ j, (x j - w j * b) * conj (y j - w j * c)) =
      ∑ j, (x j * conj (y j) - (conj (w j) * x j) * conj c -
        b * conj (conj (w j) * y j) + ((‖w j‖ ^ 2 : ℝ) : ℂ) * (b * conj c)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [map_sub, map_mul, Complex.conj_conj]
    ring
  have hf : (Real.sqrt (1 - ∑ j, ‖w j‖ ^ 2) : ℂ) ^ 2 =
      1 - ((∑ j, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hw),
      Complex.ofReal_sub, Complex.ofReal_one]
  rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, ← Complex.ofReal_sum,
    ← hb, ← hc, map_mul, Complex.conj_ofReal]
  linear_combination b * conj c * hf

omit [Fintype D] [DecidableEq D] in
lemma cert_augment_pair (K : κ → Mat D) {w : κ → ℂ} (hw : ∑ j, ‖w j‖ ^ 2 ≤ 1)
    (B : Mat D) (hb : B = ∑ j, conj (w j) • K j) (i j k l : D) :
    ∑ z, certAugment K w B z i j * star (certAugment K w B z k l) =
      ∑ z, K z i j * star (K z k l) := by
  have hentry (u v : D) : B u v = ∑ z, conj (w z) * K z u v := by
    rw [hb, Matrix.sum_apply]
    rfl
  simp only [Fintype.sum_option, certAugment, Matrix.smul_apply, Matrix.sub_apply,
    Complex.real_smul, smul_eq_mul, Complex.star_def]
  exact cert_scalar_residual hw (fun z => K z i j) (fun z => K z k l)
    (hentry i j) (hentry k l)


end Phase.Certification

end

end Papers.quantum_learning_and_measurement
