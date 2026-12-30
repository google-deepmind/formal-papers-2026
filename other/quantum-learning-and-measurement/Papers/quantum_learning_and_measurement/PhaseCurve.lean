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

public import Papers.quantum_learning_and_measurement.PhaseScore
public import Mathlib.Tactic.Module

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The cubic phase program on the feasible single-copy cross blocks

The program accepts an arbitrary Hermitian direction, including perturbations
whose total weight changes. The factor m is kept inside the objective.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

variable {n : Type*} {m : ℕ} {X X₀ X₁ D F G Z : Mat n}

/-- The midpoint of a binary pair. -/
def mid (X₀ X₁ : Mat n) := (1/2 : ℝ) • (X₀ + X₁)

/-- The linear segment from the first candidate to the second. -/
def blend (X₀ X₁ : Mat n) (t : ℝ) := (1-t) • X₀ + t • X₁

variable [Fintype n]

lemma mid_trace (X₀ X₁ Z : Mat n) :
    (mid X₀ X₁ * Z).trace = ((X₀ * Z).trace + (X₁ * Z).trace) / 2 := by
  simp only [mid, Matrix.smul_mul, add_mul, trace_smul, trace_add, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- The loss y at length m. -/
def scaledLoss (m : ℕ) (X Z : Mat n) : ℝ := m * (1 - rp X Z)

/-- The objective of the parity program at Z. -/
def rScore (m : ℕ) (X D Z : Mat n) : ℝ :=
  m * (1 - scaledLoss m X Z / 3)^3 * (D * Z).trace.im

lemma continuous_scaledLoss (m : ℕ) (X : Mat n) : Continuous (scaledLoss m X) :=
  continuous_const.mul (continuous_const.sub (continuous_rp X))

lemma continuous_rScore (m : ℕ) (X D : Mat n) : Continuous (rScore m X D) :=
  (continuous_const.mul ((continuous_const.sub ((continuous_scaledLoss m X).div_const 3)).pow
    3)).mul (Complex.continuous_im.comp (continuous_trace_mul D))

lemma trace_im_zero (hd : D.IsHermitian) (hf : F.IsHermitian) : (D * F).trace.im = 0 := by
  have h := trace_adj hd F
  rw [hf.eq] at h
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  linarith

variable [DecidableEq n] {V : Submodule ℝ (Mat n)}

/-- The exact score R_m(X,D) with the scaled loss constrained to y ≤ 1/2. -/
def R (V : Submodule ℝ (Mat n)) (m : ℕ) (X D : Mat n) : ℝ :=
  sSup (rScore m X D '' {Z | cross V Z ∧ scaledLoss m X Z ≤ 1/2})

omit [Fintype n] in
lemma proc.blend {t : ℝ} (h₀ : proc V X₀) (h₁ : proc V X₁) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    proc V (Phase.blend X₀ X₁ t) := by
  refine ⟨(h₀.1.smul (sub_nonneg.mpr ht')).add (h₁.1.smul ht), ?_⟩
  rw [show Phase.blend X₀ X₁ t - 1 = (1-t) • (X₀ - 1) + t • (X₁ - 1) by
    unfold Phase.blend; module]
  exact V.add_mem (V.smul_mem _ h₀.2) (V.smul_mem _ h₁.2)

omit [Fintype n] in
lemma proc.mid (h₀ : proc V X₀) (h₁ : proc V X₁) : proc V (Phase.mid X₀ X₁) := by
  rw [show Phase.mid X₀ X₁ = Phase.blend X₀ X₁ (1/2) by unfold Phase.mid Phase.blend; module]
  exact h₀.blend h₁ (by norm_num) (by norm_num)

lemma cross.loss_nonneg (hz : cross V Z) (hx : proc V X) : 0 ≤ 1 - rp X Z :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans (hz.disk hx))

lemma cross.scaledLoss_nonneg (hz : cross V Z) (m : ℕ) (hx : proc V X) :
    0 ≤ scaledLoss m X Z :=
  mul_nonneg (Nat.cast_nonneg _) (hz.loss_nonneg hx)

lemma cross.adjoint (hz : cross V Z) : cross V Zᴴ := by
  obtain ⟨F,G,hf,hg,h⟩ := hz
  refine ⟨G,F,hg,hf,?_⟩
  have hp := h.mul_mul_conjTranspose_same
    (fromBlocks (0 : Mat n) (1 : Mat n) (1 : Mat n) (0 : Mat n))
  simpa [fromBlocks_multiply, fromBlocks_conjTranspose] using hp

lemma cross.rotate (hz : cross V Z) {u : ℂ} (hu : u * conj u = 1) : cross V (u • Z) := by
  obtain ⟨F,G,hf,hg,h⟩ := hz
  refine ⟨F,G,hf,hg,?_⟩
  have hp := h.mul_mul_conjTranspose_same
    (fromBlocks (u • (1 : Mat n)) (0 : Mat n) (0 : Mat n) (1 : Mat n))
  simpa only [fromBlocks_multiply, fromBlocks_conjTranspose, conjTranspose_smul,
    Complex.star_def, conjTranspose_zero, conjTranspose_one, zero_mul, mul_zero, zero_add,
    add_zero, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
    mul_comm (conj u), hu, one_smul] using hp

variable [Nonempty n]

lemma cross.norm_le_support (hz : cross V Z) (hv : traceless V) (D : Mat n) :
    ‖(D * Z).trace‖ ≤ support V D := by
  obtain ⟨u,hu,he⟩ := align (D * Z).trace
  have h : rp D (u • Z) ≤ support V D :=
    (support_duality hv D).1.2 ⟨_, hz.rotate hu, rfl⟩
  rwa [rp, Matrix.mul_smul, trace_smul, smul_eq_mul, he, Complex.ofReal_re] at h

lemma support_nonneg (hv : traceless V) (D : Mat n) : 0 ≤ support V D :=
  (norm_nonneg _).trans ((uniform_tester hv).cross_self.norm_le_support hv D)

theorem R_greatest (m : ℕ) (hv : traceless V) (hx : proc V X) (D : Mat n) :
    IsGreatest (rScore m X D '' {Z | cross V Z ∧ scaledLoss m X Z ≤ 1/2}) (R V m X D) := by
  let S := {Z | cross V Z ∧ scaledLoss m X Z ≤ 1/2}
  have hc : IsCompact S :=
    (cross_compact V).inter_right (isClosed_le (continuous_scaledLoss m X) continuous_const)
  have hn : S.Nonempty := by
    refine ⟨_, (uniform_tester hv).cross_self, ?_⟩
    rw [scaledLoss, (uniform_tester hv).rp_eq hx]
    norm_num
  obtain ⟨Z,hz,hmax⟩ := hc.exists_isMaxOn hn (continuous_rScore m X D).continuousOn
  have h : IsGreatest (rScore m X D '' S) (rScore m X D Z) := by
    refine ⟨⟨Z, hz, rfl⟩, ?_⟩
    rintro _ ⟨Y,hy,rfl⟩
    exact isMaxOn_iff.mp hmax _ hy
  change IsGreatest (rScore m X D '' S) (sSup (rScore m X D '' S))
  rw [h.csSup_eq]
  exact h

theorem R_attained (m : ℕ) (hv : traceless V) (hx : proc V X) (D : Mat n) :
    ∃ Z, cross V Z ∧ scaledLoss m X Z ≤ 1/2 ∧ rScore m X D Z = R V m X D := by
  obtain ⟨Z,⟨hz,hy⟩,he⟩ := (R_greatest m hv hx D).1
  exact ⟨Z,hz,hy,he⟩

lemma rScore_le_R (hv : traceless V) (hx : proc V X) (D : Mat n)
    (hz : cross V Z) (hy : scaledLoss m X Z ≤ 1 / 2) :
    rScore m X D Z ≤ R V m X D :=
  (R_greatest m hv hx D).2 ⟨Z,⟨hz,hy⟩,rfl⟩

theorem abs_im_le_R (hv : traceless V) (hx : proc V X) (hd : D.IsHermitian)
    (hz : cross V Z) (hy : scaledLoss m X Z ≤ 1 / 2) :
    m * (1 - scaledLoss m X Z / 3)^3 * |(D * Z).trace.im| ≤ R V m X D := by
  rcases le_total 0 (D * Z).trace.im with hs|hs
  · rw [abs_of_nonneg hs]
    exact rScore_le_R hv hx D hz hy
  · have he : scaledLoss m X Zᴴ = scaledLoss m X Z := by
      rw [scaledLoss, scaledLoss, rp_conj hx.1.isHermitian]
    have h := rScore_le_R hv hx D hz.adjoint (he.trans_le hy)
    rwa [rScore, he, trace_adj hd, Complex.conj_im, ← abs_of_nonpos hs] at h

theorem R_nonneg (m : ℕ) (hv : traceless V) (hx : proc V X) (hd : D.IsHermitian) :
    0 ≤ R V m X D := by
  have hf := uniform_tester hv
  have h := rScore_le_R (m := m) hv hx D hf.cross_self (by rw [scaledLoss, hf.rp_eq hx]; norm_num)
  rwa [rScore, trace_im_zero hd hf.1.isHermitian, mul_zero] at h


end Phase
end

end Papers.quantum_learning_and_measurement
