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

public import Papers.quantum_learning_and_measurement.ResetBridgeBudget

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The singular case of the split

A finite bound on the polar set forces the information part to have
zero compression to the common kernel.  Every point of the open segment
has this kernel, so no regularizing limit is needed.
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {C D E X Y K : Mat n}
variable {a b t : ℝ}

/-- `respects` is given by `∀ G : Mat n, C * G = 0 → Gᴴ * E * G = 0`. -/
def respects (C E : Mat n) : Prop := ∀ G : Mat n, C * G = 0 → Gᴴ * E * G = 0

lemma free_test (hv : traceless V) (hk : K.IsHermitian) (hz : C * K = 0) (a : ℝ) :
    K ∈ infoBall V C a := by
  let d := (Fintype.card n : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hf := uniform_tester hv
  have h := hf.1.mul_mul_conjTranspose_same
    (fromRows (1 : Mat n) (d • K))
  change (fromRows (1 : Mat n) (d • K) * (d⁻¹ • (1 : Mat n)) * (fromRows (1 : Mat n) (d •
      K))ᴴ).PosSemidef at h
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul,fromRows_mul_fromCols,
    conjTranspose_one,conjTranspose_smul,star_trivial,hk.eq] at h
  simp only [one_mul,mul_one,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hd.ne',inv_mul_cancel₀ hd.ne',one_smul] at h
  refine ⟨_,_,hf,h,?_⟩
  rw [rp,Matrix.mul_smul,← Matrix.mul_assoc,hz,zero_mul,smul_zero,trace_zero,Complex.zero_re]
  exact sq_nonneg _

lemma free_vanish (hv : traceless V) (hk : K.IsHermitian) (hz : C * K = 0)
    (hs : ∀ L ∈ infoBall V C a, L.IsHermitian → rp E L ≤ b) :
    rp E K = 0 := by
  have h (r : ℝ) : r * rp E K ≤ b := by
    have hh := hk.smul (star_trivial r)
    rw [← rp_smul]
    exact hs _ (free_test hv hh (by rw [Matrix.mul_smul,hz,smul_zero]) a) hh
  by_contra he
  have h' := h ((b+1) / rp E K)
  rw [div_mul_cancel₀ _ he] at h'
  linarith

theorem polar_kernel (hv : traceless V) (he : E.IsHermitian)
    (hs : ∀ L ∈ infoBall V C a, L.IsHermitian → rp E L ≤ b) : respects C E := by
  intro G hg
  let A := Gᴴ * E * G
  have ha : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [A,conjTranspose_mul,he.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hk : (G*A*Gᴴ).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_mul (G*A) Gᴴ,conjTranspose_mul G A,ha.eq,
      conjTranspose_conjTranspose,Matrix.mul_assoc G A Gᴴ]
  have hz : C*(G*A*Gᴴ) = 0 := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hg,zero_mul,zero_mul]
  have h := free_vanish hv hk hz hs
  have h0 : (Aᴴ * A).trace.re = 0 := by
    rw [ha.eq]
    rw [rp,← Matrix.mul_assoc,trace_mul_comm _ Gᴴ,← Matrix.mul_assoc Gᴴ E,← Matrix.mul_assoc (Gᴴ*E)
        G] at h
    exact h
  exact conjTranspose_mul_self_eq_zero.mp
    (trace_re_zero (posSemidef_conjTranspose_mul_self A) h0)

omit [Nonempty n] in
omit [DecidableEq n] in
theorem respects.lift {k : Type} [Fintype k] {U : Matrix n k ℂ}
    (hs : respects C E) (hc : C.IsHermitian) (he : E.IsHermitian) (hC : C = U * Uᴴ) :
    ∃ W : Matrix n k ℂ, E = W * Uᴴ + U * Wᴴ := by
  classical
  obtain ⟨L,hL⟩ := lift_perturbation hc he hs
  exact ⟨L * U,by rw [hL,hC,conjTranspose_mul,← Matrix.mul_assoc L,← Matrix.mul_assoc U]⟩

omit [Nonempty n] in
omit [DecidableEq n] in
theorem respects.move (hs : respects (mid X Y) E) (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : respects (blend X Y t) E := by
  classical
  intro G hg
  apply hs
  have hc : (mid X Y).PosSemidef := (hx.add hy).smul (by norm_num : (0:ℝ) ≤ 1/2)
  have hp := posSemidef_self_mul_conjTranspose G
  have h := probability_move hx hy hp t
  have h0 : rp (G*Gᴴ) (blend X Y t) = 0 := by
    rw [rp_comm,rp,← Matrix.mul_assoc,hg,zero_mul,trace_zero,Complex.zero_re]
  have h1 : rp (G*Gᴴ) (mid X Y) = 0 := by
    have ht' : 0 < 2*min t (1-t) := mul_pos (by norm_num) (lt_min ht.1 (sub_pos.mpr ht.2))
    exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero];exact h.trans_eq h0) ht')
      (rp_nonneg hp hc)
  rw [rp,trace_mul_cycle,trace_mul_cycle] at h1
  exact null_compression hc (trace_re_zero (hc.conjTranspose_mul_mul_same G) h1)

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
