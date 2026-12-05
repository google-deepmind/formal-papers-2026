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

public import Papers.fourier_ten_percent.RandomHermitianBorder
import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Deterministic inertia and error estimates for matrix-valued deletion barriers. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomHermitianGap
open Matrix RandomHermitianBorder Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Positive inertia cannot increase when a Hermitian quadratic form is pulled
back by a rectangular map, even one with a nontrivial kernel. -/
theorem npos_pullback_le (A : Matrix I I ℂ) (B : Matrix J J ℂ) (U : Matrix I J ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (eq : B = Uᴴ * A * U) : npos hb≤npos ha := by
  obtain ⟨P,_,_,_,p⟩ := (spectral_congruent hb).symm
  obtain ⟨Q,_,_,_,q⟩ := spectral_congruent ha
  apply diagonal_count_le _ _ (Q*U*P)
  calc
    _ = Pᴴ*(Uᴴ*(Qᴴ*realDiag ha.eigenvalues*Q)*U)*P :=
        p.trans ((congrArg (fun D => Pᴴ*D*P) eq).trans (congrArg (fun D => Pᴴ*(Uᴴ*D*U)*P) q))
    _ = _ := by simp only [conjTranspose_mul,Matrix.mul_assoc]

theorem npos_neg_identity : npos (isHermitian_one.neg : (-1:Matrix I I ℂ).IsHermitian)=0 := by
  have eq : realDiag (fun _:I=>(-1:ℝ)) = -1 := by simp [realDiag,←diagonal_one,←diagonal_neg]
  rw [npos_of_diagonal _ (fun _:I=>(-1:ℝ)) (eq ▸ Congruent.refl _)]
  let : IsEmpty (PosLabels (fun _:I=>(-1:ℝ))) := ⟨fun i => by have hit := i.2; norm_num at hit⟩
  exact Fintype.card_of_isEmpty

open scoped MatrixOrder in
/-- Loewner monotonicity of the strict positive eigenvalue count. -/
theorem npos_monotone {A B : Matrix I I ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (order : (B - A).PosSemidef) : npos ha≤npos hb := by
  obtain ⟨S,hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp order.nonneg
  let U := (join (1:Matrix I I ℂ) Sᴴ)ᴴ
  have eq : A=Uᴴ*direct B (-1)*U := by
    change B - A = Sᴴ * S at hs
    calc
      A = B + -(Sᴴ * S) := by rw [← hs]; abel
      _ = _ := by simp [U, direct, join_mul_blocks, join_mul_adjoint_join]
  have count := npos_pullback_le _ _ U (direct_hermitian hb isHermitian_one.neg) ha eq
  rwa [npos_direct hb isHermitian_one.neg, npos_neg_identity, add_zero] at count

/-- A real shift of a Hermitian matrix. -/
@[expose] def shift (A : Matrix I I ℂ) (t : ℝ) := A+(t:ℂ) • (1:Matrix I I ℂ)

omit [Fintype I] in
theorem shift_hermitian {A : Matrix I I ℂ} (ha : A.IsHermitian)
    (t : ℝ) : (shift A t).IsHermitian := by
  unfold shift IsHermitian
  simp [conjTranspose_smul,ha.eq]

theorem diagonal_shift {A : Matrix I I ℂ} (ha : A.IsHermitian) (t : ℝ) :
    Congruent (realDiag (fun i => ha.eigenvalues i+t)) (shift A t) := by
  let U := (ha.eigenvectorUnitary : Matrix I I ℂ)
  have uv : U*Uᴴ=1 := Unitary.mul_star_self_of_mem ha.eigenvectorUnitary.2
  have vu : Uᴴ*U=1 := Unitary.star_mul_self_of_mem ha.eigenvectorUnitary.2
  have sum : realDiag (fun i => ha.eigenvalues i+t)=realDiag ha.eigenvalues+(t:ℂ) •
      (1:Matrix I I ℂ) := by
    ext i j; by_cases e : i=j <;> simp [realDiag, e]
  refine ⟨Uᴴ,U,vu,uv,?_⟩
  rw [sum,conjTranspose_conjTranspose,Matrix.mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,uv]
  exact congrArg (fun M : Matrix I I ℂ => M+(t:ℂ) • 1) ha.spectral_theorem

theorem npos_shift {A : Matrix I I ℂ} (ha : A.IsHermitian) (t : ℝ) :
    npos (shift_hermitian ha t)=Fintype.card {i // 0<ha.eigenvalues i+t} :=
  npos_of_diagonal _ _ (diagonal_shift ha t)

theorem npos_stable_sandwich {A B : Matrix I I ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {ε : ℝ} (radius : 0 ≤ ε) (gap : ∀ i, ε < |ha.eigenvalues i|)
    (lower : (B - shift A (-ε)).PosSemidef) (upper : (shift A ε - B).PosSemidef) :
    npos hb = npos ha := by
  have unchanged {t : ℝ} (ht : |t|≤ε) : npos (shift_hermitian ha t)=npos ha := by
    rw [npos_shift ha t]
    have same (i : I) : 0 < ha.eigenvalues i + t ↔ 0 < ha.eigenvalues i := by
      rcases lt_abs.mp (gap i) with h | h <;> rcases abs_le.mp ht with ⟨l, u⟩ <;>
        constructor <;> intro s <;> linarith
    exact Fintype.card_congr (Equiv.subtypeEquivRight same)
  have left := npos_monotone (shift_hermitian ha (-ε)) hb lower
  have right := npos_monotone hb (shift_hermitian ha ε) upper
  rw [unchanged (by rw [abs_neg,abs_of_nonneg radius] : |-ε|≤ε)] at left
  rw [unchanged (by rw [abs_of_nonneg radius] : |ε|≤ε)] at right
  exact le_antisymm right left

/-- Every real eigenvalue of a Hermitian matrix is bounded by the Euclidean
operator norm. -/
theorem abs_eigen_le_norm {E : Matrix I I ℂ} (he : E.IsHermitian) (i : I) :
    |he.eigenvalues i|≤‖E‖ := by
  let v := he.eigenvectorBasis i
  have ev : (EuclideanSpace.equiv I ℂ).symm (E *ᵥ v)=he.eigenvalues i • v := by
    ext j
    exact congrFun (he.mulVec_eigenvectorBasis i) j
  have vn : ‖v‖=1 := he.eigenvectorBasis.orthonormal.1 i
  have op := E.l2_opNorm_mulVec v
  simpa only [ev,norm_smul,Real.norm_eq_abs,vn,mul_one] using op

theorem positive_shift {E : Matrix I I ℂ} (he : E.IsHermitian) {ε : ℝ} (small : ‖E‖ ≤ ε) :
    (shift E ε).PosSemidef := by
  obtain ⟨U,_,_,_,eq⟩ := diagonal_shift he ε
  have pos : (realDiag (fun i => he.eigenvalues i+ε)).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    apply Complex.zero_le_real.mpr
    change 0≤he.eigenvalues i+ε
    linarith [(abs_le.mp ((abs_eigen_le_norm he i).trans small)).1]
  exact eq ▸ pos.conjTranspose_mul_mul_same U

theorem norm_sandwich {A B : Matrix I I ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {ε : ℝ} (small : ‖B - A‖ ≤ ε) :
    (B - shift A (-ε)).PosSemidef ∧ (shift A ε - B).PosSemidef := by
  have low := positive_shift (hb.sub ha) small
  have high := positive_shift (ha.sub hb) ((norm_sub_rev A B).le.trans small)
  constructor
  · convert low using 1
    simp [shift,neg_smul]
    abel
  · convert high using 1
    unfold shift
    abel

theorem npos_perturbation {A B : Matrix I I ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {ε : ℝ} (small : ‖B - A‖ ≤ ε) (gap : ∀ i, ε < |ha.eigenvalues i|) : npos hb=npos ha :=
  npos_stable_sandwich ha hb ((norm_nonneg _).trans small) gap
    (norm_sandwich ha hb small).1 (norm_sandwich ha hb small).2

/-- Independent copies of a fixed matrix on site labels. -/
@[expose]
def repeatSites (J : Type*) [DecidableEq J] (A : Matrix I I ℂ) : Matrix (I × J) (I × J) ℂ :=
  blockDiagonal (fun _:J => A)

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem repeat_hermitian {A : Matrix I I ℂ} (ha : A.IsHermitian) :
    (repeatSites J A).IsHermitian := by
  unfold IsHermitian repeatSites
  rw [blockDiagonal_conjTranspose]
  simp [ha.eq]

theorem repeat_congruent {A B : Matrix I I ℂ} (h : Congruent A B) :
    Congruent (repeatSites J A) (repeatSites J B) := by
  obtain ⟨U,V,uv,vu,eq⟩ := h
  refine ⟨repeatSites J U,repeatSites J V,?_,?_,?_⟩
  · simp [repeatSites,←blockDiagonal_mul,uv,← Pi.one_def]
  · simp [repeatSites,←blockDiagonal_mul,vu,← Pi.one_def]
  · simp only [repeatSites,blockDiagonal_conjTranspose,←blockDiagonal_mul,eq]

theorem npos_repeat {A : Matrix I I ℂ} (ha : A.IsHermitian) :
    npos (repeat_hermitian (J:=J) ha)=npos ha*Fintype.card J := by
  have h := repeat_congruent (J:=J) (spectral_congruent ha)
  have diag : repeatSites J (realDiag ha.eigenvalues)=realDiag
      (fun i:I × J => ha.eigenvalues i.1) := by
    unfold repeatSites realDiag
    rw [blockDiagonal_diagonal]
  rw [diag] at h
  rw [npos_of_diagonal _ _ h]
  let e : PosLabels (fun i:I × J => ha.eigenvalues i.1) ≃ PosLabels ha.eigenvalues × J :=
    ⟨fun x => (⟨x.1.1,x.2⟩,x.1.2),fun y => ⟨(y.1.1,y.2),y.1.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_prod _ _)

omit [Fintype I] [Fintype J] in
theorem repeat_shift (A : Matrix I I ℂ) (t : ℝ) :
    shift (repeatSites J A) t=repeatSites J (shift A t) := by
  unfold repeatSites shift
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,blockDiagonal_apply]
  by_cases same : i.2=j.2 <;> simp [same,Matrix.one_apply,Prod.ext_iff]

/-- The full positive inertia is unchanged by a gap-preserving perturbation
of a repeated matrix, without assuming commutation between the matrices. -/
theorem npos_near_repeated {A : Matrix I I ℂ} {B : Matrix (I × J) (I × J) ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) {ε : ℝ}
    (small : ‖B - repeatSites J A‖ ≤ ε) (gap : ∀ i, ε < |ha.eigenvalues i|) :
    npos hb=npos ha*Fintype.card J := by
  have radius := (norm_nonneg _).trans small
  have unchanged {t : ℝ} (ht : |t|≤ε) :
      npos (shift_hermitian (repeat_hermitian (J:=J) ha) t)=npos ha*Fintype.card J := by
    have same : ∀ i, 0<ha.eigenvalues i+t ↔ 0<ha.eigenvalues i := by
      intro i
      rcases lt_abs.mp (gap i) with h|h <;> rcases abs_le.mp ht with ⟨l,u⟩ <;>
        constructor <;> intro s <;> linarith
    have counts : npos (shift_hermitian ha t)=npos ha :=
      (npos_shift ha t).trans (Fintype.card_congr (Equiv.subtypeEquivRight same))
    have reindex (E E' : Matrix (I × J) (I × J) ℂ) (e : E=E') (he : E.IsHermitian)
        (he' : E'.IsHermitian) :
        npos he=npos he' := by subst E'; rfl
    rw [reindex _ _ (repeat_shift A t) _ (repeat_hermitian (J:=J) (shift_hermitian ha t)),
      npos_repeat (shift_hermitian ha t), counts]
  obtain ⟨h₁,h₂⟩ := norm_sandwich (repeat_hermitian ha) hb small
  have low := npos_monotone (shift_hermitian (repeat_hermitian ha) (-ε)) hb h₁
  have high := npos_monotone hb (shift_hermitian (repeat_hermitian ha) ε) h₂
  rw [unchanged (by rw [abs_neg,abs_of_nonneg radius] : |-ε|≤ε)] at low
  rw [unchanged (by rw [abs_of_nonneg radius] : |ε|≤ε)] at high
  exact le_antisymm high low

theorem inverse_difference (A B : Matrix I I ℂ) [Invertible A] [Invertible B] :
    A⁻¹-B⁻¹=A⁻¹*(B-A)*B⁻¹ := by
  rw [mul_sub,sub_mul,Matrix.mul_assoc,Matrix.mul_inv_of_invertible,Matrix.mul_one,
    Matrix.inv_mul_of_invertible,Matrix.one_mul]

theorem inverse_difference_norm (A B : Matrix I I ℂ) [Invertible A] [Invertible B] :
    ‖A⁻¹-B⁻¹‖≤‖A⁻¹‖*‖A-B‖*‖B⁻¹‖ := by
  rw [inverse_difference A B,norm_sub_rev A B]
  exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))

private theorem inverse_norm_bound {a b d ε L : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (close : d ≤ ε) (bound : b ≤ L)
    (small : ε * L < 1) (estimate : a - b ≤ a * d * b) : a ≤ L / (1 - ε * L) := by
  have h := estimate.trans (mul_le_mul (mul_le_mul_of_nonneg_left close ha) bound hb
    (mul_nonneg ha (hd.trans close)))
  apply (le_div_iff₀ (sub_pos.mpr small)).mpr
  linarith only [h, bound]

/-- A quantitative inverse estimate for a possibly indefinite matrix. -/
theorem perturbed_inverse_norm (A B : Matrix I I ℂ) [Invertible A] [Invertible B]
    {ε L : ℝ} (close : ‖A - B‖ ≤ ε) (bounded : ‖B⁻¹‖ ≤ L) (small : ε * L < 1) :
    ‖A⁻¹‖≤L/(1-ε*L) := by
  exact inverse_norm_bound (norm_nonneg A⁻¹) (norm_nonneg B⁻¹) (norm_nonneg (A - B))
    close bounded small ((norm_sub_norm_le A⁻¹ B⁻¹).trans (inverse_difference_norm A B))

/-- Compression of a resolvent error costs the square of the inclusion norm. -/
theorem compression_error (F : Matrix I J ℂ) (A B : Matrix J J ℂ) :
    ‖F*A*Fᴴ-F*B*Fᴴ‖≤‖F‖^2*‖A-B‖ := by
  rw [←Matrix.sub_mul,←Matrix.mul_sub]
  calc
    _ ≤ ‖F*(A-B)‖*‖Fᴴ‖ := l2_opNorm_mul _ _
    _ ≤ ‖F‖*‖A-B‖*‖Fᴴ‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = _ := by rw [l2_opNorm_conjTranspose]; ring

/-- Error in the deletion drift when the inverse calibration and compressed
site capture have separate tolerance bounds. -/
theorem deletion_drift (F : Matrix I J ℂ) (A B : Matrix J J ℂ) (target : Matrix I I ℂ)
    [Invertible A] [Invertible B] {ε L η : ℝ} (close : ‖A - B‖ ≤ ε) (bounded : ‖B⁻¹‖ ≤ L)
    (small : ε * L < 1) (capture : ‖F * B⁻¹ * Fᴴ - target‖ ≤ η) :
    ‖F*A⁻¹*Fᴴ-target‖≤‖F‖^2*((L/(1-ε*L))*ε*L)+η := by
  have left := perturbed_inverse_norm A B close bounded small
  have inv := calc
    ‖A⁻¹-B⁻¹‖ ≤ ‖A⁻¹‖*‖A-B‖*‖B⁻¹‖ := inverse_difference_norm A B
    _ ≤ (L/(1-ε*L))*ε*L := by
      apply mul_le_mul _ bounded (norm_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans left) ((norm_nonneg _).trans close))
      exact mul_le_mul left close (norm_nonneg _) ((norm_nonneg _).trans left)
  calc
    _ = ‖(F*A⁻¹*Fᴴ-F*B⁻¹*Fᴴ)+(F*B⁻¹*Fᴴ-target)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖F*A⁻¹*Fᴴ-F*B⁻¹*Fᴴ‖+‖F*B⁻¹*Fᴴ-target‖ := norm_add_le _ _
    _ ≤ _ := add_le_add
        ((compression_error _ _ _).trans (mul_le_mul_of_nonneg_left inv (sq_nonneg _))) capture

/-- Eliminating the complement after a full noncommuting shift contributes a
quadratic error in the off-diagonal drift. -/
theorem full_shift_error (V : Matrix I I ℂ) (W : Matrix J J ℂ) (G : Matrix I J ℂ)
    (W₀ : Matrix J J ℂ) [Invertible W] [Invertible W₀] {g δ : ℝ}
    (gap : 0 < g) (close : ‖W - W₀‖ ≤ δ) (off : ‖G‖ ≤ δ)
    (floor : ‖W₀⁻¹‖ ≤ 1 / g) (small : 2 * δ ≤ g) :
    ‖(V-G*W⁻¹*Gᴴ)-V‖≤2*δ^2/g := by
  have rad : 0≤δ := (norm_nonneg _).trans close
  have little : δ*(1/g)<1 := by rw [mul_one_div,div_lt_one gap]; linarith
  have cap := perturbed_inverse_norm W W₀ close floor little
  have compare : (1/g)/(1-δ*(1/g))≤2/g := by
    have eq : 1/g/(1-δ*(1/g))=1/(g-δ) := by
      field_simp [gap.ne',show g-δ≠0 by linarith,show 1-δ*(1/g)≠0 by linarith]
    rw [eq,div_le_div_iff₀ (by linarith) gap]
    linarith
  have sign : (V-G*W⁻¹*Gᴴ)-V= -(G*W⁻¹*Gᴴ) := by abel
  rw [sign,norm_neg]
  calc
    _ ≤ ‖G‖^2*‖W⁻¹‖ := by simpa using compression_error G W⁻¹ 0
    _ ≤ δ^2*(2/g) := mul_le_mul ((sq_le_sq₀ (norm_nonneg _) rad).mpr off)
      (cap.trans compare) (norm_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem nneg_near_repeated {A : Matrix I I ℂ} {B : Matrix (I × J) (I × J) ℂ}
    [Invertible A] [Invertible B]
    (ha : A.IsHermitian) (hb : B.IsHermitian) {ε : ℝ}
    (small : ‖B - repeatSites J A‖ ≤ ε) (gap : ∀ i, ε < |ha.eigenvalues i|) :
    nneg hb=nneg ha*Fintype.card J := by
  have reps := npos_near_repeated ha hb small gap
  have total₁ := inertia_exhausts ha
  have total₂ := inertia_exhausts hb
  rw [Fintype.card_prod,←total₁,Nat.add_mul,reps] at total₂
  omega

/-- The complete signed multiplicity correction when every deleted site contributes
a block of the same dimension, and its compressed resolvent is close in Euclidean
operator norm to copies of an invertible Hermitian matrix. -/
theorem signed_site_deletion {P T Widx Vidx : Type*}
    [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T]
    [Fintype Widx] [DecidableEq Widx] [Fintype Vidx] [DecidableEq Vidx]
    (A : Matrix I I ℂ) (C : Matrix I (P × T) ℂ) (M : Matrix (P × T) (P × T) ℂ)
    (W : Matrix Widx Widx ℂ) (B : Matrix Vidx Vidx ℂ) (G : Matrix Widx (P × T) ℂ)
        (F : Matrix Vidx (P × T) ℂ)
    (barrier : Matrix P P ℂ) [Invertible W] [Invertible barrier] [Invertible (borderResolvent W G)]
    (ha : A.IsHermitian) (hm : M.IsHermitian) (hw : W.IsHermitian) (hb : B.IsHermitian)
        (herm : barrier.IsHermitian)
    {ε : ℝ} (close : ‖borderResolvent W G - repeatSites T barrier‖ ≤ ε)
        (gap : ∀ i, ε < |herm.eigenvalues i|)
    (same : Congruent (coordinateBorder A C M) (spectralBorder W B G F)) :
    (npos ha:ℤ)=(npos hw:ℤ)+npos
        (schur_right_hermitian B F (borderResolvent W G) hb (resolvent_hermitian W G hw))-
      (nneg herm:ℤ)*Fintype.card T := by
  have balance := bordered_inertia A C M W B G F ha hm hw hb same
  have total := inertia_exhausts (resolvent_hermitian W G hw)
  have remove := nneg_near_repeated herm (resolvent_hermitian W G hw) close gap
  have signed : (npos ha:ℤ)=(npos hw:ℤ)+npos
      (schur_right_hermitian B F (borderResolvent W G) hb (resolvent_hermitian W G hw))-
      nneg (resolvent_hermitian W G hw) := by omega
  rw [signed,remove,Nat.cast_mul]


end RandomHermitianGap

end

end Papers.fourier_ten_percent
