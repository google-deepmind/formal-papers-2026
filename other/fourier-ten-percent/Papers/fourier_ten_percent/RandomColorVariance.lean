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

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Papers.fourier_ten_percent.RandomColorOpenPath
public import Papers.fourier_ten_percent.RandomHermitianGap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Ring

/-! Conditional means and matrix variance bounds for independently revealed sites.
All estimates are in the complex Euclidean operator norm and Loewner order. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomColorVariance
open Matrix Finset RandomColorOpenPath RandomHermitianGap
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {D H I Ω : Type*} [Fintype D] [Fintype H] [Fintype I] [Fintype Ω]
variable [DecidableEq D] [DecidableEq H]

/-- Pointwise noncommutative variance domination for a signed site update.
The coefficient can have both positive and negative eigenvalues. -/
theorem compressed_square_order (F : Matrix H D ℂ) (T : Matrix D D ℂ)
    (ht : T.IsHermitian) {C ℓ : ℝ} (cap : ‖T‖≤C) (leverage : ‖Fᴴ*F‖≤ℓ) :
    (((C^2*ℓ:ℝ):ℂ) • (F*Fᴴ) - (F*T*Fᴴ)^2).PosSemidef := by
  let K := T*(Fᴴ*F)*T
  have herm : K.IsHermitian := by
    unfold K IsHermitian
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,ht.eq,Matrix.mul_assoc]
  have C0 := (norm_nonneg T).trans cap
  have L0 := (norm_nonneg _).trans leverage
  have bound : ‖K‖≤C^2*ℓ := by
    calc
      _ ≤ ‖T*(Fᴴ*F)‖*‖T‖ := l2_opNorm_mul _ _
      _ ≤ (‖T‖*‖Fᴴ*F‖)*‖T‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ C*ℓ*C := mul_le_mul (mul_le_mul cap leverage (norm_nonneg _) C0) cap
        (norm_nonneg T) (mul_nonneg C0 L0)
      _ = _ := by ring
  have pos :=
      (positive_shift herm.neg (by simpa using bound : ‖-K‖≤C^2*ℓ)).mul_mul_conjTranspose_same F
  apply Eq.mp (congrArg Matrix.PosSemidef ?_) pos
  unfold shift K
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,
      Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc,pow_two]
  abel

/-- Operator-norm cap on each sample needed in the bounded matrix Bernstein inequality. -/
theorem compressed_norm (F : Matrix H D ℂ) (T : Matrix D D ℂ) {C ℓ : ℝ}
    (cap : ‖T‖≤C) (leverage : ‖Fᴴ*F‖≤ℓ) : ‖F*T*Fᴴ‖≤C*ℓ := by
  calc
    _ ≤ ‖F*T‖*‖Fᴴ‖ := l2_opNorm_mul _ _
    _ ≤ (‖F‖*‖T‖)*‖Fᴴ‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖T‖*‖Fᴴ*F‖ := by rw [l2_opNorm_conjTranspose_mul_self,l2_opNorm_conjTranspose]; ring
    _ ≤ _ := mul_le_mul cap leverage (norm_nonneg _) ((norm_nonneg _).trans cap)

omit [Fintype H] [DecidableEq D] [DecidableEq H] in
/-- Conditional cancellation survives conjugation by the actual site matrix. -/
theorem compressed_mean_zero (F : Matrix H D ℂ) (p : Ω→ℝ) (T : Ω→Matrix D D ℂ)
    (center : ∑ ω,(p ω:ℂ) • T ω=0) :
    ∑ ω,(p ω:ℂ) • (F*T ω*Fᴴ)=0 := by
  calc
    _ = F*(∑ ω,(p ω:ℂ) • T ω)*Fᴴ := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      simp only [Matrix.mul_smul,Matrix.smul_mul]
    _ = _ := by rw [center,Matrix.mul_zero,Matrix.zero_mul]

omit [DecidableEq H] in
theorem nonnegative_smul {A : Matrix H H ℂ} (h : A.PosSemidef) {p : ℝ} (hp : 0≤p) :
    ((p:ℂ) • A).PosSemidef := by
  constructor
  · unfold IsHermitian
    simp [conjTranspose_smul,h.isHermitian.eq]
  · intro x
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr hp) (h.2 x)

omit [DecidableEq H] in
theorem positive_sum {J : Type*} [Fintype J] (A : J→Matrix H H ℂ) (h : ∀ j,(A j).PosSemidef) :
    (∑ j,A j).PosSemidef := by
  classical
  have s (V : Finset J) : (∑ j∈V,A j).PosSemidef := by
    induction V using Finset.induction_on with
    | empty => simp only [sum_empty]; exact PosSemidef.zero
    | insert j V hj ih => rw [sum_insert hj]; exact (h j).add ih
  exact s univ

omit [Fintype I] in
/-- The exact second moment at one site is bounded by the site leverage times
its unweighted capture matrix, even for a singular or indefinite color update. -/
theorem site_variance (F : Matrix H D ℂ) (P : Law I Ω) (i : I) (T : Ω→Matrix D D ℂ)
    (herm : ∀ ω,(T ω).IsHermitian) {C ℓ : ℝ} (cap : ∀ ω,‖T ω‖≤C)
    (leverage : ‖Fᴴ*F‖≤ℓ) :
    (((C^2*ℓ:ℝ):ℂ) • (F*Fᴴ) - ∑ ω,(P.p i ω:ℂ) • (F*T ω*Fᴴ)^2).PosSemidef := by
  let A := ((C^2*ℓ:ℝ):ℂ) • (F*Fᴴ)
  have pos := positive_sum (fun ω => (P.p i ω:ℂ) • (A-(F*T ω*Fᴴ)^2))
    (fun ω => nonnegative_smul (compressed_square_order F (T ω) (herm ω) (cap ω) leverage)
      (P.nonneg i ω))
  have weights : ∑ ω,(P.p i ω:ℂ)=1 := by rw [←Complex.ofReal_sum,P.total i,Complex.ofReal_one]
  simpa only [smul_sub,sum_sub_distrib,←sum_smul,weights,one_smul,A] using pos

/-- A fresh Bernoulli mask with parameter θ and centered color choice has
total variance at most θ C² ℓ I whenever the eligible capture matrices sum to
at most the identity. The hypothesis permits an arbitrary past-dependent
eligible set, encoded by zero site matrices. -/
theorem total_variance (F : I→Matrix H D ℂ) (P : Law I Ω)
    (T : I→Ω→Matrix D D ℂ) (herm : ∀ i ω,(T i ω).IsHermitian) {C ℓ θ : ℝ}
    (θpos : 0≤θ) (ℓpos : 0≤ℓ) (cap : ∀ i ω,‖T i ω‖≤C) (leverage : ∀ i,‖(F i)ᴴ*F i‖≤ℓ)
    (capture : (1-∑ i,F i*(F i)ᴴ).PosSemidef) :
    (((θ*(C^2*ℓ):ℝ):ℂ) • (1:Matrix H H ℂ) -
      ∑ i,(θ:ℂ) • ∑ ω,(P.p i ω:ℂ) • (F i*T i ω*(F i)ᴴ)^2).PosSemidef := by
  let u : ℝ := C^2*ℓ
  let V (i:I) := ∑ ω,(P.p i ω:ℂ) • (F i*T i ω*(F i)ᴴ)^2
  have part := positive_sum (fun i => (u:ℂ) • (F i*(F i)ᴴ) - V i)
    (fun i => site_variance (F i) P i (T i) (herm i) (cap i) (leverage i))
  rw [sum_sub_distrib,←smul_sum] at part
  have rest := nonnegative_smul capture (mul_nonneg (sq_nonneg C) ℓpos)
  change ((u:ℂ) • (1-∑ i,F i*(F i)ᴴ)).PosSemidef at rest
  rw [smul_sub] at rest
  have both := rest.add part
  have combine : (u:ℂ) • (1:Matrix H H ℂ) - (u:ℂ) • (∑ i,F i*(F i)ᴴ) +
      ((u:ℂ) • (∑ i,F i*(F i)ᴴ)-∑ i,V i) = (u:ℂ) • (1:Matrix H H ℂ)-∑ i,V i := by abel
  rw [combine] at both
  simpa only [smul_sub,smul_smul,smul_sum,Complex.ofReal_mul,u,V] using nonnegative_smul both θpos


/-- The L² matrix norm of a complex diagonal matrix is the supremum norm of
its diagonal entries. -/
theorem euclidean_norm_diagonal (d : H→ℂ) : ‖diagonal d‖=‖d‖ := by
  letI : CStarAlgebra (Matrix H H ℂ) := {}
  let φ : (H→ℂ) →⋆ₐ[ℂ] Matrix H H ℂ :=
    { (diagonalAlgHom (n:=H) (α:=ℂ) ℂ) with
      map_star' := fun x => by
        change diagonal (star x)=(diagonal x)ᴴ
        simp [diagonal_conjTranspose] }
  apply NonUnitalStarAlgHom.norm_map φ
  intro f g h
  funext k
  have eq := congrFun (congrFun h k) k
  simpa [φ] using eq

/-- Convert positive Loewner domination to an actual Euclidean operator-norm
bound without a commutation assumption on the original site updates. -/
theorem norm_le_of_psd_cap {A : Matrix H H ℂ} (ha : A.PosSemidef) {L : ℝ} (hL : 0≤L)
    (upper : ((L:ℂ) • (1:Matrix H H ℂ)-A).PosSemidef) : ‖A‖≤L := by
  let U := ha.isHermitian.eigenvectorUnitary
  let d := ha.isHermitian.eigenvalues
  have diag : (U:Matrix H H ℂ)ᴴ*A*(U:Matrix H H ℂ) = diagonal (fun i => (d i:ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_star_apply] using
      ha.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have uu : (U:Matrix H H ℂ)ᴴ*(U:Matrix H H ℂ)=1 := Unitary.star_mul_self_of_mem U.2
  have ht := upper.conjTranspose_mul_mul_same (U:Matrix H H ℂ)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,uu,diag] at ht
  have dif : (L:ℂ) • (1:Matrix H H ℂ)-diagonal (fun i => (d i:ℂ)) =
      diagonal (fun i => ((L-d i:ℝ):ℂ)) := by
    ext i j
    by_cases e : i=j <;> simp [e,diagonal_apply,Matrix.one_apply]
  rw [dif] at ht
  have cap (i:H) : d i≤L := by
    exact sub_nonneg.mp (Complex.zero_le_real.mp (posSemidef_diagonal_iff.mp ht i))
  have normU : ‖A‖=‖diagonal (fun i => (d i:ℂ))‖ := by
    rw [←diag]
    change ‖A‖=‖star (U:Matrix H H ℂ)*A*(U:Matrix H H ℂ)‖
    rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem U.2)]
  rw [normU,euclidean_norm_diagonal,pi_norm_le_iff_of_nonneg hL]
  intro i
  have hi : 0≤d i := ha.eigenvalues_nonneg i
  simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hi] using cap i


/-- The law of a fresh Bernoulli revelation followed by an independent color
at the chosen site. Remaining sites have the literal `none` outcome. -/
def maskedLaw (P : Law I Ω) {θ : ℝ} (lo : 0≤θ) (hi : θ≤1) : Law I (Option Ω) where
  p i := fun
    | none => 1-θ
    | some ω => θ*P.p i ω
  nonneg i := fun ω => by cases ω with
    | none => exact sub_nonneg.mpr hi
    | some w => exact mul_nonneg lo (P.nonneg i w)
  total i := by simp [Fintype.sum_option,←mul_sum,P.total]

def update (F : Matrix H D ℂ) (T : Ω→Matrix D D ℂ) : Option Ω→Matrix H H ℂ
  | none => 0
  | some ω => F*T ω*Fᴴ

omit [Fintype I] [Fintype H] [DecidableEq D] [DecidableEq H] in
theorem masked_center (P : Law I Ω) {θ : ℝ} (lo : 0≤θ) (hi : θ≤1)
    (F : Matrix H D ℂ) (T : Ω→Matrix D D ℂ) (i:I) (center : ∑ ω,(P.p i ω:ℂ) • T ω=0) :
    ∑ x,((maskedLaw P lo hi).p i x:ℂ) • update F T x=0 := by
  have eq := compressed_mean_zero F (P.p i) T center
  simp only [Fintype.sum_option,maskedLaw,update,smul_zero,zero_add,Complex.ofReal_mul,
      ←smul_smul,←smul_sum,eq]

omit [Fintype I] [DecidableEq D] in
theorem masked_second (P : Law I Ω) {θ : ℝ} (lo : 0≤θ) (hi : θ≤1)
    (F : Matrix H D ℂ) (T : Ω→Matrix D D ℂ) (i:I) :
    ∑ x,((maskedLaw P lo hi).p i x:ℂ) • (update F T x)^2 =
      (θ:ℂ) • ∑ ω,(P.p i ω:ℂ) • (F*T ω*Fᴴ)^2 := by
  simp [Fintype.sum_option,maskedLaw,update,Complex.ofReal_mul,smul_sum,smul_smul]

omit [Fintype H] [Fintype Ω] [DecidableEq D] [DecidableEq H] in
theorem update_hermitian (F : Matrix H D ℂ) (T : Ω→Matrix D D ℂ)
    (herm : ∀ ω,(T ω).IsHermitian) (x:Option Ω) : (update F T x).IsHermitian := by
  cases x with
  | none => exact isHermitian_zero
  | some ω =>
    unfold update IsHermitian
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,(herm ω).eq,Matrix.mul_assoc]

/-- The actual bounded, centered random summands and the operator norm of
their total uncentered second moment satisfy all matrix Bernstein parameter
inequalities, conditional on a fixed past. -/
theorem bernstein_parameters (F : I→Matrix H D ℂ) (P : Law I Ω) (T : I→Ω→Matrix D D ℂ)
    (herm : ∀ i ω,(T i ω).IsHermitian) {C ℓ θ : ℝ}
    (θpos : 0≤θ) (θle : θ≤1) (ℓpos : 0≤ℓ) (Cpos : 0≤C)
    (cap : ∀ i ω,‖T i ω‖≤C) (leverage : ∀ i,‖(F i)ᴴ*F i‖≤ℓ)
    (capture : (1-∑ i,F i*(F i)ᴴ).PosSemidef)
    (center : ∀ i,∑ ω,(P.p i ω:ℂ) • T i ω=0) :
    (∀ i,∑ x,((maskedLaw P θpos θle).p i x:ℂ) • update (F i) (T i) x=0) ∧
    (∀ i x,(update (F i) (T i) x).IsHermitian ∧ ‖update (F i) (T i) x‖≤C*ℓ) ∧
    ‖∑ i,∑ x,((maskedLaw P θpos θle).p i x:ℂ) • (update (F i) (T i) x)^2‖≤θ*(C^2*ℓ) := by
  refine ⟨fun i => masked_center P θpos θle (F i) (T i) i (center i),?_,?_⟩
  · intro i x
    refine ⟨update_hermitian _ _ (herm i) x,?_⟩
    cases x with
    | none => simpa [update] using mul_nonneg Cpos ℓpos
    | some ω => exact compressed_norm (F i) (T i ω) (cap i ω) (leverage i)
  · have cap' := total_variance F P T herm θpos ℓpos cap leverage capture
    refine norm_le_of_psd_cap ?_ (mul_nonneg θpos (mul_nonneg (sq_nonneg _) ℓpos)) ?_
    · apply positive_sum
      intro i
      apply positive_sum
      intro x
      apply nonnegative_smul _ ((maskedLaw P θpos θle).nonneg i x)
      have h := update_hermitian (F i) (T i) (herm i) x
      simpa only [pow_two,h.eq] using posSemidef_self_mul_conjTranspose (update (F i) (T i) x)
    · simpa only [masked_second] using cap'

end RandomColorVariance

end

end Papers.fourier_ten_percent
