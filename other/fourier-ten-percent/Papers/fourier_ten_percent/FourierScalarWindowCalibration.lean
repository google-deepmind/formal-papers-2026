/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierScalarWindowChart
public import Papers.fourier_ten_percent.FourierPavingReductionBlocks
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic calibration of the complementary Schur resolvent by the
polynomial test, its observed window, and a same-selector paving estimate. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarWindowCalibration
open Matrix Finset RandomHermitianBorder RandomColorSpectralWindow FourierScalarWindowChart
  FourierPavingReductionBlocks RandomColorVariance
open scoped Matrix Matrix.Norms.L2Operator
variable {H I T N B : Type*} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N] [Fintype B] [DecidableEq B]

private def inc (q : T ↪ I) : Matrix I T ℂ := fun i j => if i = q j then 1 else 0

omit [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N] in
private theorem inc_mul (q : T ↪ I) (Y : Matrix I N ℂ) :
    (inc q)ᴴ * Y = Y.submatrix q id := by
  ext i j
  simp [inc,Matrix.mul_apply,conjTranspose_apply,apply_ite (star : ℂ → ℂ),ite_mul]

omit [Fintype T] [DecidableEq T] [Fintype N] [DecidableEq N] in
private theorem mul_inc (q : T ↪ I) (Y : Matrix N I ℂ) :
    Y * inc q = Y.submatrix id q := by
  ext i j
  simp [inc,Matrix.mul_apply,mul_ite]

private theorem inc_norm (q : T ↪ I) : ‖inc q‖ ≤ 1 := by
  have h : (inc q)ᴴ * inc q = (1 : Matrix T T ℂ) := by
    rw [inc_mul]
    ext i j
    simp [submatrix_apply,inc,Matrix.one_apply,q.injective.eq_iff]
  have sq : ‖inc q‖*‖inc q‖ ≤ 1 := by
    rw [←l2_opNorm_conjTranspose_mul_self,h]
    nontriviality Matrix T T ℂ
    simp
  nlinarith [norm_nonneg (inc q)]

theorem norm_submatrix (q : T ↪ I) (M : Matrix I I ℂ) : ‖M.submatrix q q‖ ≤ ‖M‖ := by
  have eq : M.submatrix q q = (inc q)ᴴ * (M * inc q) := by
    rw [inc_mul,mul_inc]
    rfl
  rw [eq]
  calc
    _ ≤ ‖(inc q)ᴴ‖ * ‖M * inc q‖ := l2_opNorm_mul _ _
    _ ≤ ‖M * inc q‖ := mul_le_of_le_one_left (by rw [l2_opNorm_def]; exact norm_nonneg _)
      (by rw [l2_opNorm_conjTranspose]; exact inc_norm _)
    _ ≤ ‖M‖*‖inc q‖ := l2_opNorm_mul _ _
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (inc_norm _)

omit [DecidableEq H] in
theorem norm_columns (q : T ↪ I) (E : Matrix H I ℂ) : ‖E.submatrix id q‖ ≤ ‖E‖ := by
  rw [←mul_inc q E]
  exact (l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_right (by rw [l2_opNorm_def]; exact norm_nonneg _) (inc_norm _))

theorem outside_norm {A : Matrix H H ℂ} (h : A.IsHermitian) (g : ℝ) (E : Matrix H N ℂ) :
    ‖G h g E‖ ≤ ‖E‖ := by
  let q : OutFin h g ↪ H := (outIndex h g).toEmbedding.trans (Function.Embedding.subtype _)
  let U := (h.eigenvectorUnitary : Matrix H H ℂ)
  change ‖(Uᴴ * E).submatrix q id‖ ≤ _
  rw [←inc_mul]
  have hU : ‖Uᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    nontriviality Matrix H H ℂ
    exact (CStarRing.norm_coe_unitary h.eigenvectorUnitary).le
  calc
    _ ≤ ‖(inc q)ᴴ‖ * ‖Uᴴ*E‖ := l2_opNorm_mul _ _
    _ ≤ ‖Uᴴ*E‖ := mul_le_of_le_one_left (by rw [l2_opNorm_def]; exact norm_nonneg _)
      (by rw [l2_opNorm_conjTranspose]; exact inc_norm _)
    _ ≤ ‖Uᴴ‖*‖E‖ := l2_opNorm_mul _ _
    _ ≤ _ := mul_le_of_le_one_left (by rw [l2_opNorm_def]; exact norm_nonneg _) hU

private theorem weighted_diagonal (X : Matrix H N ℂ) (d : H → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ i, |d i| ≤ c) : ‖Xᴴ * realDiag d * X‖ ≤ ‖X‖^2*c := by
  have cap : ‖realDiag d‖ ≤ c := by
    unfold realDiag
    rw [euclidean_norm_diagonal,pi_norm_le_iff_of_nonneg hc]
    simpa [Complex.norm_real,Real.norm_eq_abs] using bound
  calc
    _ ≤ ‖Xᴴ*realDiag d‖ * ‖X‖ := l2_opNorm_mul _ _
    _ ≤ (‖Xᴴ‖ * ‖realDiag d‖)*‖X‖ :=
      mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (by rw [l2_opNorm_def]; exact norm_nonneg _)
    _ ≤ (‖X‖*c)*‖X‖ := by rw [l2_opNorm_conjTranspose]; gcongr
    _ = _ := by ring

/-- The bulk approximation error and the captured window contribution to calibration. -/
theorem spectral_test_error {A : Matrix H H ℂ} (h : A.IsHermitian) {g K : ℝ}
    (hg : 0 < g) (hgK : g ≤ K) (hK : ∀ i, |h.eigenvalues i| ≤ K)
    (E : Matrix H N ℂ) (m : ℕ) :
    ‖(G h g E)ᴴ*(O h g)⁻¹*G h g E +
      Eᴴ * spectral h (fun x => inverseTest K x m) * E‖ ≤
      ‖E‖^2*((1-g^2/K^2)^m/g) + ‖F h g E‖^2*(Real.sqrt m/K) := by
  let od (j : OutFin h g) := h.eigenvalues (outIndex h g j).val
  let wd (j : InFin h g) := h.eigenvalues (inIndex h g j).val
  let c := (1-g^2/K^2)^m/g
  have hK0 := hg.trans_le hgK
  have hz : 0 ≤ 1-g^2/K^2 :=
    sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hK0)).mpr (pow_le_pow_left₀ hg.le hgK 2))
  have hc : 0 ≤ c := div_nonneg (pow_nonneg hz _) hg.le
  have bulk (j : OutFin h g) : |(od j)⁻¹ + inverseTest K (od j) m| ≤ c := by
    simpa only [one_div,add_comm] using inverseTest_error hg hgK
      (lt_of_not_ge (outIndex h g j).property).le (hK _) m
  have window (j : InFin h g) : |inverseTest K (wd j) m| ≤ Real.sqrt m/K := by
    have sq := inverseTest_envelope hK0 (hK (inIndex h g j).val) m
    apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hK0.le)).mp
    simpa only [sq_abs,div_pow,Real.sq_sqrt (Nat.cast_nonneg m)] using sq
  rw [outside_inverse h g hg.le,compression_split h g E]
  have split : (G h g E)ᴴ * realDiag (fun j => (od j)⁻¹) * G h g E +
        ((G h g E)ᴴ * realDiag (fun j => inverseTest K (od j) m) * G h g E +
        (F h g E)ᴴ * realDiag (fun j => inverseTest K (wd j) m) * F h g E) =
      (G h g E)ᴴ * realDiag (fun j => (od j)⁻¹ + inverseTest K (od j) m) * G h g E +
        (F h g E)ᴴ * realDiag (fun j => inverseTest K (wd j) m) * F h g E := by
    simp only [realDiag,Complex.ofReal_add,←diagonal_add,Matrix.mul_add,Matrix.add_mul,add_assoc]
  rw [split]
  calc
    _ ≤ ‖(G h g E)ᴴ * realDiag (fun j => (od j)⁻¹ + inverseTest K (od j) m) * G h g E‖ +
        ‖(F h g E)ᴴ * realDiag (fun j => inverseTest K (wd j) m) * F h g E‖ :=
      norm_add_le _ _
    _ ≤ ‖G h g E‖^2*c + ‖F h g E‖^2*(Real.sqrt m/K) :=
      add_le_add (weighted_diagonal _ _ hc bulk) (weighted_diagonal _ _ (by positivity) window)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by rw [l2_opNorm_def]; exact norm_nonneg _) (outside_norm h g E) 2) hc) le_rfl

/-- Remove the entire equal-site coefficient block, including its mixed basis entries. -/
@[expose] def offSite (P : Matrix (Bool × I) (Bool × I) ℂ) : Matrix (Bool×I) (Bool×I) ℂ :=
  fun a b => if a.2=b.2 then 0 else P a b

/-- Extend a site embedding to both Boolean coordinates. -/
@[expose]
def packedIndex (q : T ↪ I) : Bool × T ↪ Bool × I := (Function.Embedding.refl Bool).prodMap q

/-- Restrict the columns of a frame to the selected sites in both coordinates. -/
@[expose]
def selected (E : Matrix H (Bool × I) ℂ) (q : T ↪ I) := E.submatrix id (packedIndex q)

omit [Fintype I] [Fintype T] [DecidableEq H] [DecidableEq I] [DecidableEq T] in
private theorem selected_test (E : Matrix H (Bool × I) ℂ) (q : T ↪ I) (X : Matrix H H ℂ) :
    (selected E q)ᴴ * X * selected E q = (Eᴴ*X*E).submatrix (packedIndex q) (packedIndex q) := by
  unfold selected
  rw [conjTranspose_submatrix]
  change Eᴴ.submatrix (packedIndex q) id * X.submatrix id id * E.submatrix id (packedIndex q) = _
  rw [←submatrix_mul _ _ _ _ _ Function.bijective_id,←submatrix_mul _ _ _ _ _ Function.bijective_id]

omit [Fintype I] [DecidableEq I] in
private theorem diag_error (P : Matrix (Bool × I) (Bool × I) ℂ) (q : T ↪ I)
    (m : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ a b i, ‖P (a, q i) (b, q i) - (m : ℂ) * (1 : Matrix Bool Bool ℂ) a b‖ ≤ δ) :
    let D : Matrix (Bool×T) (Bool×T) ℂ := fun a b =>
      if a.2 = b.2 then P (a.1,q a.2) (b.1,q a.2) - (m:ℂ)*(1:Matrix Bool Bool ℂ) a.1 b.1 else 0
    ‖D‖ ≤ 4*δ := by
  intro D
  have h (a b : Bool) : ‖block D a b‖ ≤ δ := by
    have eq : block D a b = diagonal (fun i : T => P (a,q i)
        (b,q i) - (m:ℂ)*(1:Matrix Bool Bool ℂ) a b) := by
      ext i j
      by_cases hi : i=j <;> simp [block,D,hi]
    rw [eq,euclidean_norm_diagonal,pi_norm_le_iff_of_nonneg hδ]
    exact he a b
  apply (norm_le_blocks D).trans
  calc
    _ ≤ ∑ _ : Bool, ∑ _ : Bool, δ := sum_le_sum fun a _ => sum_le_sum fun b _ => h a b
    _ = _ := by simp; ring

/-- The norm on the actual selected columns is bounded by the zero-padded paving event
and by the errors in the four equal-site matrix entries. -/
theorem principal_test_error (P : Matrix (Bool × I) (Bool × I) ℂ) (q : T ↪ I)
    (x : I → Bool) (covered : ∀ i, x (q i) = true) {m δ u : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ a b i, ‖P (a, q i) (b, q i) - (m : ℂ) * (1 : Matrix Bool Bool ℂ) a b‖ ≤ δ)
    (pave : ‖siteRestrict (offSite P) x‖ ≤ u) :
    ‖P.submatrix (packedIndex q)
        (packedIndex q) - (m:ℂ) • (1:Matrix (Bool×T) (Bool×T) ℂ)‖ ≤ u+4*δ := by
  let D : Matrix (Bool×T) (Bool×T) ℂ := fun a b =>
    if a.2 = b.2 then P (a.1,q a.2) (b.1,q a.2) - (m:ℂ)*(1:Matrix Bool Bool ℂ) a.1 b.1 else 0
  let V := (siteRestrict (offSite P) x).submatrix (packedIndex q) (packedIndex q)
  have eq : P.submatrix (packedIndex q) (packedIndex q) - (m:ℂ) • 1 = V + D := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply]
    by_cases hij : i=j <;> by_cases hab : a=b <;>
      simp [D,V,offSite,siteRestrict,FourierPavingReduction.restrict,packedIndex,submatrix_apply,
        covered,Matrix.one_apply,hij,hab,q.injective.eq_iff]
  rw [eq]
  exact (norm_add_le V D).trans (add_le_add ((norm_submatrix _ _).trans pave)
      (diag_error P q m hδ he))

/-- Paving plus actual matrix polynomial tests calibrates the Schur complementary
resolvent in the literal selected site frame, retaining every column at each selected site. -/
theorem calibrate {A : Matrix H H ℂ} (h : A.IsHermitian) {g K : ℝ}
    (hg : 0 < g) (hgK : g ≤ K) (hK : ∀ i, |h.eigenvalues i| ≤ K)
    (E : Matrix H (Bool × I) ℂ) (q : T ↪ I) (x : I → Bool) (covered : ∀ i, x (q i) = true)
    (k : ℕ) {m δ u β κ : ℝ} (hδ : 0 ≤ δ) (hβ : ‖E‖ ^ 2 ≤ β)
    (capture : ‖F h g (selected E q)‖ ^ 2 ≤ κ)
    (P : Matrix (Bool × I) (Bool × I) ℂ)
    (poly : P = Eᴴ * spectral h (fun z => inverseTest K z k) * E)
    (diag : ∀ a b i, ‖P (a, q i) (b, q i) - (m : ℂ) * (1 : Matrix Bool Bool ℂ) a b‖ ≤ δ)
    (pave : ‖siteRestrict (offSite P) x‖ ≤ u) :
    let G' := G h g (selected E q)
    ‖G'ᴴ * (O h g)⁻¹ * G' + (m:ℂ) • 1‖ ≤
      β*((1-g^2/K^2)^k/g) + κ*(Real.sqrt k/K) + (u+4*δ) := by
  dsimp only
  let V := (G h g (selected E q))ᴴ * (O h g)⁻¹ * G h g (selected E q)
  let R := P.submatrix (packedIndex q) (packedIndex q)
  have approx := spectral_test_error h hg hgK hK (selected E q) k
  rw [selected_test,←poly] at approx
  have drift := principal_test_error P q x covered hδ diag pave
  have hK0 := hg.trans_le hgK
  have hz : 0 ≤ 1-g^2/K^2 :=
    sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hK0)).mpr (pow_le_pow_left₀ hg.le hgK 2))
  have frame : ‖selected E q‖^2 ≤ β :=
    (pow_le_pow_left₀ (by rw [l2_opNorm_def]; exact norm_nonneg _)
        (norm_columns (packedIndex q) E) 2).trans hβ
  have ha : ‖V+R‖ ≤ β*((1-g^2/K^2)^k/g)+κ*(Real.sqrt k/K) :=
    approx.trans (add_le_add (mul_le_mul_of_nonneg_right frame (div_nonneg (pow_nonneg hz _) hg.le))
      (mul_le_mul_of_nonneg_right capture (div_nonneg (Real.sqrt_nonneg _) hK0.le)))
  change ‖V + (m:ℂ) • (1:Matrix (Bool×T) (Bool×T) ℂ)‖ ≤ _
  rw [show V + (m:ℂ) • (1:Matrix (Bool×T) (Bool×T) ℂ) =
    (V+R) - (R-(m:ℂ) • (1:Matrix (Bool×T) (Bool×T) ℂ)) by abel]
  exact (norm_sub_le _ _).trans (add_le_add ha drift)

end FourierScalarWindowCalibration

end

end Papers.fourier_ten_percent
