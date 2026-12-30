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

public import Papers.quantum_learning_and_measurement.FisherHellinger

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measuring real diagonal observables in an arbitrary private basis
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology


variable {k : Type*} [Fintype k] [DecidableEq k]
variable (U : unitaryGroup k ℂ)

/-- An observable on the private system with real eigenvalues f. -/
def basisOp (f : k → ℝ) : Mat k :=
  (U : Mat k) * diagonal (fun i => (f i : ℂ)) * (U : Mat k)ᴴ

/-- Probabilities in this basis. -/
def basisMass (P : Mat k) (i : k) : ℝ :=
  (((U : Mat k)ᴴ * P * (U : Mat k)) i i).re

theorem basisOp_mul (f g : k → ℝ) :
    basisOp U f * basisOp U g = basisOp U (fun i => f i * g i) := by
  have hu : (U : Mat k)ᴴ * (U : Mat k) = 1 := Unitary.coe_star_mul_self U
  simp only [basisOp,Complex.ofReal_mul]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (U : Mat k)ᴴ,
    ← Matrix.mul_assoc (U : Mat k)ᴴ,hu,Matrix.one_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]

theorem basisOp_adj (f : k → ℝ) : (basisOp U f).IsHermitian := by
  unfold basisOp
  have he : (diagonal (fun i => (f i : ℂ)))ᴴ = diagonal (fun i => (f i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    simp [h,Ne.symm h]
  rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,he,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem basisOp_one : basisOp U (fun _ => 1) = 1 := by
  have hv : (U : Mat k) * (U : Mat k)ᴴ = 1 := Unitary.coe_mul_star_self U
  simpa [basisOp] using hv

theorem basisMass_nonneg {P : Mat k} (hp : P.PosSemidef) (i : k) :
    0 ≤ basisMass U P i :=
  (Complex.nonneg_iff.mp (hp.conjTranspose_mul_mul_same (U : Mat k)).diag_nonneg).1

theorem basisMass_order {P L : Mat k} {a : ℝ} (ho : (P - a • L).PosSemidef) (i : k) :
    a*basisMass U L i ≤ basisMass U P i := by
  have h := basisMass_nonneg U ho i
  simpa [basisMass,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    sub_nonneg] using h

theorem basisOp_rp (P : Mat k) (f : k → ℝ) :
    rp P (basisOp U f) = ∑ i, basisMass U P i * f i := by
  simp only [basisOp,rp]
  rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
  simp [trace,basisMass,Complex.re_sum]

theorem basisMass_total (P : Mat k) :
    ∑ i, basisMass U P i = P.trace.re := by
  simpa only [basisOp_one, rp_one, mul_one] using (basisOp_rp U P (fun _ => 1)).symm

theorem basisOp_diagonal {A : Mat k} (ha : A.PosSemidef) :
    ∃ (V : unitaryGroup k ℂ) (f : k → ℝ), (∀ i, 0 ≤ f i) ∧ A = basisOp V f := by
  exact ⟨_,_,ha.eigenvalues_nonneg, ha.isHermitian.spectral_theorem⟩


/-- A support-safe coordinate makes the two measured amplitudes agree. -/
def diagRatio (p q : ℝ) := Real.sqrt p / Real.sqrt q

theorem diagRatio_first {p q : ℝ} (hq : 0 ≤ q) :
    q * diagRatio p q = Real.sqrt p * Real.sqrt q := by
  by_cases h : q = 0
  · simp [h]
  have h0 := Real.sqrt_pos.mpr (lt_of_le_of_ne hq (Ne.symm h))
  unfold diagRatio
  field_simp
  rw [Real.sq_sqrt hq]
  ring

theorem diagRatio_second {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    q * diagRatio p q ^ 2 ≤ p := by
  by_cases h : q = 0
  · simpa only [h,zero_mul] using hp
  unfold diagRatio
  rw [div_pow, Real.sq_sqrt hp, Real.sq_sqrt hq, mul_div_cancel₀ _ h]

/-- Testers give the needed Hellinger bound in every private basis. -/
theorem basis_private {P Q L : Mat k} {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hl : L.PosSemidef) (hp : (P - a • L).PosSemidef) (hq : (Q - b • L).PosSemidef)
    (hs : ∀ H : Mat k, H.IsHermitian → (rp (P-Q) H)^2 ≤
        d * (Real.sqrt a+Real.sqrt b)^2 * rp L (H*H)) :
    ∑ i, (Real.sqrt (basisMass U P i)-Real.sqrt (basisMass U Q i))^2 ≤ d := by
  apply rootTest_bound ha hb hd (basisMass_nonneg U hl) (basisMass_order U hp)
    (basisMass_order U hq)
  intro f
  have h := hs _ (basisOp_adj U f)
  rw [basisOp_mul,basisOp_rp,basisOp_rp] at h
  simpa only [basisMass,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,
    Complex.sub_re,sq] using h

theorem weighted_compress {A D L : Mat k} {s : ℝ}
    (hl : L.IsHermitian)
    (hc : (fromBlocks A (s • 1) (s • 1) D).PosSemidef) :
    (L*A*L+((2*s) • L+D)).PosSemidef := by
  have h := hc.mul_mul_conjTranspose_same (fromCols L 1)
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,hl.eq,conjTranspose_one,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul,
    Matrix.one_mul] at h
  rw [two_mul,add_smul]
  convert h using 1
  abel

end Phase.Metrology




end

end Papers.quantum_learning_and_measurement
