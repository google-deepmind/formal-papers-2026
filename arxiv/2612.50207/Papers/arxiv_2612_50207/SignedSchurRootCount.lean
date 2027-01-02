/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BranchZeroCount
public import Papers.arxiv_2612_50207.PencilDetMultiplicity
public import Papers.arxiv_2612_50207.PencilRootNullity
public import Papers.arxiv_2612_50207.SignedSchurNullity
public import Papers.arxiv_2612_50207.EdgeTruncation
import Mathlib.Tactic

/-! # Counting positive pencil roots by the spectrum of the sample Schur complement -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign
open scoped MatrixOrder

variable {p q r : ℕ} (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ)
    {x y : ℝ}

/-- At each positive level, the multiplicity in the ordered root list and the algebraic
multiplicity in the determinant polynomial both equal the nullity of the sample Schur matrix. -/
theorem signedSampleSchur_root_multiplicity (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    {t : ℝ} (ht : 0 < t) :
    let S := bulkGram n (fromCols X Y)
    let m := (Finset.univ.filter (fun j ↦ selectedRidgeRoot x y j S = t)).card
    let k := Module.finrank ℝ (LinearMap.ker (signedSampleSchur n X Y x y t).mulVecLin)
    m = k ∧ (pencilDetPolynomial (ridgeCrossMatrix S)
      (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y)).rootMultiplicity t = k := by
  intro S m k
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self (fromCols X Y)).smul
        (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec S hS hx hy
  have hnull : (Finset.univ.filter (fun j ↦ F.root j = t)).card = k :=
    (F.root_count_eq_shift_nullity t).trans (signedSampleSchur_shift_nullity n X Y x hy ht hn)
  exact ⟨by simpa only [m, hr] using hnull, (F.detPolynomial_rootMultiplicity t).trans hnull⟩

/-- In a closed window above a positive cutoff, each pencil root can be counted against
a distinct ordered Schur eigenvalue at the center. Repetitions count on both sides. -/
theorem signedSampleSchur_rootCount_le (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hmat : ∀ u v : ℝ, a ≤ u → u ≤ v →
      let Δ := signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u
      (x*(v-u)) • 1 ≤ Δ ∧ Δ ≤ (C*(v-u)) • 1)
    {e R : ℝ} (hR : 0 ≤ R) (hwindow : a ≤ e-R) :
    let S := bulkGram n (fromCols X Y)
    (Finset.univ.filter (fun k ↦ |selectedRidgeRoot x y k S - e| ≤ R)).card ≤
      (Finset.univ.filter (fun j ↦ |signedSampleSchurEigenvalue n X Y x y e j| ≤ C*R)).card := by
  intro S
  let f := signedSampleSchurEigenvalue n X Y x y
  have inside (t : ℝ) (ht : |t-e| ≤ R) : a ≤ t := by linarith [(abs_le.mp ht).1]
  apply branchZeroCount_le (fun k ↦ selectedRidgeRoot x y k S) (fun j t ↦ f t j) e R C
  · intro t ht
    exact (signedSampleSchur_root_multiplicity n X Y hn hx hy (ha.trans_le (inside t ht))).1.trans
      (signedSampleSchurEigenvalue_zero_count_eq_nullity n X Y x y t).symm
  · intro j u v hu hv hzu hzv
    have strict : StrictMonoOn (fun t ↦ f t j) (Set.Ici a) := by
      intro s hs t _ hst
      obtain ⟨lower, upper⟩ := hmat s t hs hst.le
      have bound := (signedSampleSchurEigenvalue_increment n X Y x y lower upper j).1
      exact sub_pos.mp ((mul_pos hx (sub_pos.mpr hst)).trans_le bound)
    exact strict.injOn (inside u hu) (inside v hv) (hzu.trans hzv.symm)
  · intro j t ht hz
    exact signedSampleSchurEigenvalue_abs_le_of_zero n X Y x y hx.le hC hmat
      (by linarith) (inside t ht) ht j hz

/-- The local Schur count on a radius grid gives the local pencil count of Lemma C.1,
with the same center, grid, rate constant and additive error. -/
theorem hasLocalEdgeCount_of_schurCount (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hmat : ∀ u v : ℝ, a ≤ u → u ≤ v →
      let Δ := signedSampleSchur n X Y x y v - signedSampleSchur n X Y x y u
      (x*(v-u)) • 1 ≤ Δ ∧ Δ ≤ (C*(v-u)) • 1)
    {s e η R₀ b K E : ℝ} (G : EdgeRadiusGrid η R₀ b) (hse : |s-e| ≤ η) (hwindow : a ≤ e-R₀)
    (hcount : ∀ j, ((Finset.univ.filter (fun i ↦
      |signedSampleSchurEigenvalue n X Y x y e i| ≤ C*G.radius j)).card : ℝ) ≤
        K*n*(G.radius j * Real.sqrt (G.radius j)) + E) :
    HasLocalEdgeCount n (fun i ↦ selectedRidgeRoot x y i (bulkGram n (fromCols X Y))) s η R₀ b K E := by
  refine ⟨e, G, hse, fun j ↦ ?_⟩
  have hr := G.monotone (Fin.zero_le j)
  rw [G.first_eq] at hr
  have hlast := G.monotone (Fin.le_last j)
  rw [G.last_eq] at hlast
  have hcomp := signedSampleSchur_rootCount_le n X Y hn hx hy ha hC hmat
    (((abs_nonneg _).trans hse).trans hr) (show a ≤ e-G.radius j by linarith)
  exact (Nat.cast_le.mpr hcomp).trans (hcount j)

end Papers.arxiv_2612_50207
