/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurResolventWindowCount
import Mathlib.Tactic

/-! # A Schur eigenvalue count from two trace estimates at a single radius -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

variable {r p q : ℕ} (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ)

/-- The trace of the first-view Schur resolvent at iw, divided by the first-view dimension. -/
noncomputable def signedSampleSchurNormalizedTrace (x y e w : ℝ) : ℂ :=
  let H := (signedSampleSchur n X Y x y e).map Complex.ofReal
  ((H - ((w : ℂ)*Complex.I) • 1)⁻¹).trace / ((p : ℝ) : ℂ)

/-- At w=CR, the square-root bound controls the term of order nR^(3/2). A trace
error E/(nw) contributes at most 2ΓE when p≤Γn. -/
theorem signedSampleSchur_count_of_local_law (x y e : ℝ) {R C Γ A E : ℝ} (m₀ : ℂ)
    (hn : 0 < n) (hp : 0 < p) (hR : 0 < R) (hC : 0 < C) (hΓ : 0 ≤ Γ) (hA : 0 ≤ A)
    (hE : 0 ≤ E) (hd : (p : ℝ) ≤ Γ*n) (hdet : m₀.im ≤ A*Real.sqrt (C*R))
    (hlaw : ‖signedSampleSchurNormalizedTrace n X Y x y e (C*R) - m₀‖ ≤ E/((n:ℝ)*(C*R))) :
    ((Finset.univ.filter (fun j ↦ |signedSampleSchurEigenvalue n X Y x y e j| ≤ C*R)).card : ℝ) ≤
      (2*Γ*A*C*Real.sqrt C)*n*(R*Real.sqrt R)+2*Γ*E := by
  let w := C*R
  let T := ((((signedSampleSchur n X Y x y e).map Complex.ofReal - ((w : ℂ)*Complex.I) • 1)⁻¹).trace)
  let m := signedSampleSchurNormalizedTrace n X Y x y e w
  have hw : 0 < w := mul_pos hC hR
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hm : m.im ≤ A*Real.sqrt w + E/(n*w) := by
    have herr := (Complex.im_le_norm (m-m₀)).trans hlaw
    rw [Complex.sub_im] at herr
    change m₀.im ≤ A*Real.sqrt w at hdet
    linarith
  have hT : T.im ≤ (p : ℝ)*(A*Real.sqrt w + E/(n*w)) := by
    apply (div_le_iff₀' hp').mp
    simpa only [m, signedSampleSchurNormalizedTrace, Complex.div_ofReal_im] using hm
  have count := signedSampleSchur_eigenvalue_count_le_resolvent_trace n X Y x y e hw
  calc
    _ ≤ 2*w*T.im := count
    _ ≤ 2*w*((Γ*n)*(A*Real.sqrt w + E/(n*w))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hT.trans (mul_le_mul hd le_rfl (by positivity) (mul_nonneg hΓ hn'.le))
    _ = _ := by
      dsimp only [w]
      rw [Real.sqrt_mul hC.le]
      field_simp

end Papers.arxiv_2612_50207
