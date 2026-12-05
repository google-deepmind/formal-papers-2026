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

public import Papers.fourier_ten_percent.FourierScalarWindowProbability
public import Papers.fourier_ten_percent.FourierScalarWindowChart

/-! Reconstruct the matrix of an old record and identify the realized window
Gram and signed drift with the independent-site statistics in the fresh law. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarObservedFrame
open Matrix Finset RandomColorOpenPath RandomColorVariance RandomHermitianBorder RandomHermitianGap
  FourierMatrixConcentrationHistory FourierScalarRevealPencil FourierScalarWindowProbability
  FourierScalarRevealSchur FourierScalarExteriorBatch FourierMatrixConcentrationSites
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ}
/-- Partial record of the clock time and Bernoulli value at each site. -/
abbrev Record (I : Type*) (J : ℕ) := I → Option (Fin (J+1) × Bool)

/-- Shifted sum of the two diagonal operators obtained from the current record. -/
@[expose] def historyA (U : Matrix I I ℂ) (r : Record I J) (e t : ℝ) : Matrix I I ℂ :=
  let D := realDiag (fun i => (r i).elim e (fun z => atom z.2))
  shift (D+Uᴴ*D*U) (-t)

theorem history_herm (U : Matrix I I ℂ) (r : Record I J)
    (e t : ℝ) : (historyA U r e t).IsHermitian := by
  let D := realDiag (fun i => (r i).elim e (fun z => atom z.2))
  have h : D.IsHermitian := by
    unfold D realDiag IsHermitian
    simp [diagonal_conjTranspose]
  exact shift_hermitian (h.add (isHermitian_conjTranspose_mul_mul _ h)) _

/-- Site records available strictly before stage j. -/
@[expose] def past (τ : I → Fin (J + 1) × Bool) (j : ℕ) : Record I J := fun i => record j (τ i)

theorem history_to_pencil (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool) (j : ℕ)
    (e : ℝ → ℝ) (t : ℝ) : historyA U (past τ j) (e t) t = pencil U τ e j t := by
  have eq : (fun i => ((past τ j) i).elim (e t) (fun z => atom z.2)) = values τ e j t := by
    funext i
    by_cases h : (τ i).1.val<j <;> simp [values,past,record,observed,h,Option.elim]
  simp only [historyA,pencil,eq]

/-- Full eligible two-basis frame, using zero columns for a previously hit site. -/
@[expose] def eligible (U : Matrix I I ℂ) (r : Record I J) : Matrix I (Bool × I) ℂ :=
  fun j a => if (r a.2).isNone then (if a.1 then Uᴴ j a.2 else (1:Matrix I I ℂ) j a.2) else 0

/-- The two columns of a frame associated with a single site. -/
@[expose] def atSite {W : Type*} (F : Matrix W (Bool × I) ℂ) (i : I) : Matrix W Bool ℂ :=
  F.submatrix id (fun b => (b,i))

/-- Restrict the frame columns to the sites in batch j, keeping both basis indices. -/
@[expose]
def subBatch {W : Type*} (E : Matrix W (Bool × I) ℂ) (τ : I → Fin (J + 1) × Bool) (j : ℕ) :
    Matrix W (Bool×Batch τ j) ℂ := E.submatrix id (fun a => (a.1,a.2.val))

omit [Fintype I] in
theorem frame_subBatch (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool) (j : ℕ) :
    subBatch (eligible U (past τ j)) τ j = siteFrame U τ j := by
  ext k ⟨b,i⟩
  simp [subBatch,eligible,siteFrame,past,record,i.property]
  rfl

theorem window_subBatch {A : Matrix I I ℂ} (h : A.IsHermitian) (g : ℝ) (E : Matrix I (Bool × I) ℂ)
    (τ : I → Fin (J + 1) × Bool) (j : ℕ) :
    FourierScalarWindowChart.F h g (subBatch E τ j) =
      subBatch (FourierScalarWindowChart.F h g E) τ j := by
  ext i k
  rfl

omit [DecidableEq I] in
theorem frameGram {W : Type*} (E : Matrix W (Bool × I) ℂ)
    (τ : I → Fin (J + 1) × Bool) (j : ℕ) :
    subBatch E τ j*(subBatch E τ j)ᴴ =
      capture (atSite E) (fun i => newTuple j (τ i)) := by
  ext a b
  simp only [capture,selectedCapture,Matrix.sum_apply]
  change (∑ k : Bool × Batch τ j, E a (k.1,k.2.val) * star (E b (k.1,k.2.val))) = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  let f i := ∑ c : Bool,E a (c,i)*star (E b (c,i))
  change (∑ i : Batch τ j,f i.val) = _
  rw [←sum_subtype (univ.filter (fun i => (τ i).1.val=j)) (by simp) f,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : (τ i).1.val=j <;> simp [newTuple,hi,f,atSite,Matrix.mul_apply,conjTranspose_apply]

omit [DecidableEq I] in
theorem frameDrift {W : Type*} (E : Matrix W (Bool × I) ℂ)
    (τ : I → Fin (J + 1) × Bool) (j : ℕ) (ρ t : ℝ) :
    (∑ k : Batch τ j,((subBatch E τ j).submatrix id (fun i => (i,k))) *
        scalarBlock ((mean ρ t-(siteDelta τ (upperEffective ρ) j t k)⁻¹)⁻¹) *
        ((subBatch E τ j).submatrix id (fun i => (i,k)))ᴴ) =
      signed (atSite E) ρ t (fun i => newTuple j (τ i)) := by
  have frame (i : Batch τ j) : (subBatch E τ j).submatrix id (fun b => (b,i)) =
      atSite E i.val := rfl
  have coeff (i : Batch τ j) :
      (mean ρ t - (siteDelta τ (upperEffective ρ) j t i)⁻¹)⁻¹ =
        coefficient ρ t (τ i.val).2 := by rw [siteDelta, coefficient]
  simp_rw [frame, coeff]
  let f (i : I) := atSite E i * scalarBlock (coefficient ρ t (τ i).2) * (atSite E i)ᴴ
  change (∑ i : Batch τ j,f i.val) = _
  rw [←sum_subtype (univ.filter (fun i => (τ i).1.val=j)) (by simp) f,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : (τ i).1.val=j <;> simp [newTuple,hi,f,update]

theorem norm_gram {D W : Type*} [Fintype D] [Fintype W] [DecidableEq D] [DecidableEq W]
    (F : Matrix W D ℂ) : ‖F*Fᴴ‖ = ‖F‖^2 := by
  simpa only [conjTranspose_conjTranspose,l2_opNorm_conjTranspose,pow_two] using
    l2_opNorm_conjTranspose_mul_self Fᴴ

end FourierScalarObservedFrame

end

end Papers.fourier_ten_percent
