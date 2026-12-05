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

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Complex Hermitian inertia under coordinate deletion and Schur elimination. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomHermitianBorder
open Matrix Finset
open scoped Matrix ComplexConjugate

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Congruence of Hermitian forms with an explicit invertible change of coordinates. -/
@[expose] def Congruent (A : Matrix I I ℂ) (B : Matrix J J ℂ) : Prop :=
  ∃ U : Matrix I J ℂ, ∃ V : Matrix J I ℂ, U*V=1 ∧ V*U=1 ∧ B=Uᴴ*A*U

theorem Congruent.refl (A : Matrix I I ℂ) : Congruent A A :=
  ⟨1,1,by simp,by simp,by simp⟩

theorem Congruent.symm {A : Matrix I I ℂ} {B : Matrix J J ℂ} (h : Congruent A B) :
    Congruent B A := by
  obtain ⟨U,V,uv,vu,eq⟩ := h
  refine ⟨V,U,vu,uv,?_⟩
  rw [eq]
  calc
    A=(U*V)ᴴ*A*(U*V) := by rw [uv]; simp
    _ = _ := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem Congruent.trans {A : Matrix I I ℂ} {B : Matrix J J ℂ} {C : Matrix K K ℂ}
    (h : Congruent A B) (g : Congruent B C) : Congruent A C := by
  obtain ⟨U,V,uv,vu,h⟩ := h
  obtain ⟨P,Q,pq,qp,g⟩ := g
  refine ⟨U*P,Q*V,?_,?_,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc P Q V,pq,Matrix.one_mul,uv]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc V U P,vu,Matrix.one_mul,qp]
  · rw [g,h,conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- The complex diagonal matrix with the given real entries. -/
@[expose] def realDiag (d : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (d i : ℂ))

/-- The real part of the quadratic form associated to a complex matrix. -/
@[expose] def qform (A : Matrix I I ℂ) (x : I → ℂ) := (star x ⬝ᵥ (A *ᵥ x)).re

omit [DecidableEq I] [DecidableEq J] in
theorem qform_pullback (U : Matrix I J ℂ) (A : Matrix I I ℂ) (x : J → ℂ) :
    qform (Uᴴ*A*U) x=qform A (U *ᵥ x) := by
  unfold qform
  rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose,star_star]

theorem qform_diagonal (d : I → ℝ) (x : I → ℂ) :
    qform (realDiag d) x=∑ i,d i*Complex.normSq (x i) := by
  unfold realDiag qform
  simp only [dotProduct, Complex.re_sum,mulVec_diagonal]
  apply sum_congr rfl
  intro i _
  change (conj (x i)*((d i:ℂ)*x i)).re=_
  rw [show conj (x i)*((d i:ℂ)*x i)=(d i:ℂ)*(x i*conj (x i)) by ring,
    Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

/-- Indices at which a real diagonal entry is strictly positive. -/
abbrev PosLabels (d : I → ℝ) := {i // 0 < d i}

/-- The coordinate embedding of the positive part of a diagonal form. -/
def embedPos (d : I → ℝ) : (PosLabels d → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun v i := if h : 0<d i then v ⟨i,h⟩ else 0
  map_add' v w := by ext i; by_cases h : 0<d i <;> simp [h]
  map_smul' c v := by ext i; by_cases h : 0<d i <;> simp [h]

private theorem positive_support (d : I → ℝ) (v : PosLabels d → ℂ) (nonzero : v ≠ 0) :
    0<qform (realDiag d) (embedPos d v) := by
  rw [qform_diagonal]
  apply sum_pos'
  · intro i _
    by_cases h : 0<d i
    · exact mul_nonneg h.le (Complex.normSq_nonneg _)
    · simp [embedPos,h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp nonzero
    refine ⟨i.1,mem_univ _,mul_pos i.2 ?_⟩
    have hn : v i≠0 := hi
    simpa [embedPos,i.2] using (Complex.normSq_pos.mpr hn)

/-- A quadratic pullback cannot increase the number of strictly positive
diagonal entries, even for a rectangular or singular coordinate map. -/
theorem diagonal_count_le (d : I → ℝ) (e : J → ℝ) (U : Matrix I J ℂ)
    (eq : realDiag e = Uᴴ * realDiag d * U) :
    Fintype.card (PosLabels e)≤Fintype.card (PosLabels d) := by
  let L := (LinearMap.funLeft ℂ ℂ (fun i : PosLabels d => i.1)).comp (U.mulVecLin.comp (embedPos e))
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra nonzero
    have good := positive_support e v nonzero
    rw [eq,qform_pullback,qform_diagonal] at good
    apply (not_lt_of_ge (sum_nonpos (s:=univ)
        (f:=fun i=>d i*Complex.normSq ((U *ᵥ embedPos e v) i)) ?_)) good
    intro i _
    by_cases hi : 0<d i
    · have kill : (U *ᵥ embedPos e v) i=0 := congrFun hv ⟨i,hi⟩
      simp [kill]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (Complex.normSq_nonneg _)
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

theorem diagonal_count_eq (d : I → ℝ) (e : J → ℝ) (h : Congruent (realDiag d) (realDiag e)) :
    Fintype.card (PosLabels d)=Fintype.card (PosLabels e) := by
  have g := h.symm
  obtain ⟨U,_,_,_,hu⟩ := h
  obtain ⟨V,_,_,_,hv⟩ := g
  exact le_antisymm (diagonal_count_le e d V hv) (diagonal_count_le d e U hu)

/-- Positive inertia, counting eigenvalues strictly above zero with multiplicity. -/
@[expose]
def npos {A : Matrix I I ℂ} (hA : A.IsHermitian) := Fintype.card (PosLabels hA.eigenvalues)

theorem spectral_congruent {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    Congruent (realDiag hA.eigenvalues) A := by
  let U := (hA.eigenvectorUnitary : Matrix I I ℂ)
  have uu : Uᴴ*U=1 := (Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2)
  have vv : U*Uᴴ=1 := (Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2)
  refine ⟨Uᴴ,U,uu,vv,?_⟩
  rw [conjTranspose_conjTranspose]
  exact hA.spectral_theorem

theorem npos_congruent {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (h : Congruent A B) :
    npos ha=npos hb :=
        diagonal_count_eq _ _ ((spectral_congruent ha).trans (h.trans (spectral_congruent hb).symm))

/-- The block-diagonal direct sum of two matrices. -/
@[expose] def direct (A : Matrix I I ℂ) (B : Matrix J J ℂ) : Matrix (I⊕J) (I⊕J) ℂ :=
  fromBlocks A 0 0 B

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem direct_hermitian {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) : (direct A B).IsHermitian :=
  ha.fromBlocks (by simp) hb

theorem Congruent.direct {I' J' : Type*} [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
    {A : Matrix I I ℂ} {B : Matrix J J ℂ} {A' : Matrix I' I' ℂ} {B' : Matrix J' J' ℂ}
    (h : Congruent A A') (k : Congruent B B') : Congruent (direct A B) (direct A' B') := by
  obtain ⟨U,V,uv,vu,eq⟩ := h
  obtain ⟨P,Q,pq,qp,eq'⟩ := k
  refine ⟨fromBlocks U 0 0 P,fromBlocks V 0 0 Q,?_,?_,?_⟩
  · simp [fromBlocks_multiply,uv,pq]
  · simp [fromBlocks_multiply,vu,qp]
  · simp [fromBlocks_multiply,fromBlocks_conjTranspose,RandomHermitianBorder.direct,eq,eq']

theorem npos_of_diagonal {A : Matrix I I ℂ} (ha : A.IsHermitian) (d : J → ℝ)
    (h : Congruent (realDiag d) A) : npos ha=Fintype.card (PosLabels d) :=
  diagonal_count_eq _ _ ((spectral_congruent ha).trans h.symm)

theorem npos_direct {A : Matrix I I ℂ} {B : Matrix J J ℂ} (ha : A.IsHermitian)
    (hb : B.IsHermitian) :
    npos (direct_hermitian ha hb)=npos ha+npos hb := by
  let e := Sum.elim ha.eigenvalues hb.eigenvalues
  have d : direct (realDiag ha.eigenvalues) (realDiag hb.eigenvalues)=realDiag e := by
    unfold direct realDiag
    rw [fromBlocks_diagonal]
    funext i; cases i <;> rfl
  have eq := (spectral_congruent ha).direct (spectral_congruent hb)
  rw [d] at eq
  rw [npos_of_diagonal _ e eq]
  exact (Fintype.card_congr
      (Equiv.subtypeSum : PosLabels e ≃ PosLabels ha.eigenvalues ⊕ PosLabels hb.eigenvalues)).trans
    Fintype.card_sum

/-- Elimination of a Hermitian pivot is a congruence for every invertible pivot,
including pivots with eigenvalues of both signs. -/
theorem schur_left (A : Matrix I I ℂ) (B : Matrix I J ℂ) (D : Matrix J J ℂ)
    [Invertible A] (ha : A.IsHermitian) :
    Congruent (direct A (D-Bᴴ*A⁻¹*B)) (fromBlocks A B Bᴴ D) := by
  let U := fromBlocks (1:Matrix I I ℂ) (A⁻¹*B) 0 (1:Matrix J J ℂ)
  let V := fromBlocks (1:Matrix I I ℂ) (-(A⁻¹*B)) 0 (1:Matrix J J ℂ)
  refine ⟨U,V,?_,?_,?_⟩
  · simp [U,V,fromBlocks_multiply]
  · simp [U,V,fromBlocks_multiply]
  · simpa only [U,RandomHermitianBorder.direct,fromBlocks_conjTranspose,conjTranspose_one,
      conjTranspose_zero,conjTranspose_mul,ha.inv.eq,invOf_eq_nonsing_inv]
      using fromBlocks_eq_of_invertible₁₁ A B Bᴴ D

theorem schur_right (A : Matrix I I ℂ) (B : Matrix I J ℂ) (D : Matrix J J ℂ)
    [Invertible D] (hd : D.IsHermitian) :
    Congruent (direct (A-B*D⁻¹*Bᴴ) D) (fromBlocks A B Bᴴ D) := by
  let U := fromBlocks (1:Matrix I I ℂ) 0 (D⁻¹*Bᴴ) (1:Matrix J J ℂ)
  let V := fromBlocks (1:Matrix I I ℂ) 0 (-(D⁻¹*Bᴴ)) (1:Matrix J J ℂ)
  refine ⟨U,V,?_,?_,?_⟩
  · simp [U,V,fromBlocks_multiply]
  · simp [U,V,fromBlocks_multiply]
  · simpa only [U,RandomHermitianBorder.direct,fromBlocks_conjTranspose,conjTranspose_one,
      conjTranspose_zero,conjTranspose_mul,conjTranspose_conjTranspose,hd.inv.eq,
          invOf_eq_nonsing_inv]
      using fromBlocks_eq_of_invertible₂₂ A B Bᴴ D

omit [Fintype J] [DecidableEq J] in
theorem schur_left_hermitian (A : Matrix I I ℂ) (B : Matrix I J ℂ) (D : Matrix J J ℂ)
    (ha : A.IsHermitian) (hd : D.IsHermitian) : (D-Bᴴ*A⁻¹*B).IsHermitian := by
  apply hd.sub
  unfold IsHermitian
  simp [conjTranspose_mul,ha.inv.eq,Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem schur_right_hermitian (A : Matrix I I ℂ) (B : Matrix I J ℂ) (D : Matrix J J ℂ)
    (ha : A.IsHermitian) (hd : D.IsHermitian) : (A-B*D⁻¹*Bᴴ).IsHermitian := by
  simpa using schur_left_hermitian D Bᴴ A hd ha

/-- Exact additivity of the number of strictly positive eigenvalues with a
possibly indefinite upper pivot. Zero eigenvalues of the Schur block are allowed. -/
theorem npos_schur_left (A : Matrix I I ℂ) (B : Matrix I J ℂ) (D : Matrix J J ℂ)
    [Invertible A] (ha : A.IsHermitian) (hd : D.IsHermitian) :
    npos (ha.fromBlocks (rfl : Bᴴ=Bᴴ) hd)=npos ha+npos (schur_left_hermitian A B D ha hd) :=
  (npos_congruent (direct_hermitian ha (schur_left_hermitian A B D ha hd)) _
    (schur_left A B D ha)).symm.trans (npos_direct _ _)

theorem npos_schur_right (A : Matrix I I ℂ) (B : Matrix I J ℂ) (D : Matrix J J ℂ)
    [Invertible D] (ha : A.IsHermitian) (hd : D.IsHermitian) :
    npos (ha.fromBlocks (rfl : Bᴴ=Bᴴ) hd)=npos (schur_right_hermitian A B D ha hd)+npos hd :=
  (npos_congruent (direct_hermitian (schur_right_hermitian A B D ha hd) hd) _
    (schur_right A B D hd)).symm.trans (npos_direct _ _)

/-- The row block obtained by juxtaposing two rectangular matrices. -/
@[expose] def join (A : Matrix I J ℂ) (B : Matrix I K ℂ) : Matrix I (J⊕K) ℂ :=
  fun i => Sum.elim (A i) (B i)

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem join_mul_blocks {L M : Type*} (U : Matrix I J ℂ) (V : Matrix I K ℂ)
    (A : Matrix J L ℂ) (B : Matrix J M ℂ) (C : Matrix K L ℂ) (D : Matrix K M ℂ) :
    join U V*fromBlocks A B C D=join (U*A+V*C) (U*B+V*D) := by
  ext i j
  cases j <;> simp [join,Matrix.mul_apply,Fintype.sum_sum_type]

omit [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem mul_join {L : Type*} (M : Matrix L I ℂ) (U : Matrix I J ℂ) (V : Matrix I K ℂ) :
    M*join U V=join (M*U) (M*V) := by
  ext i j; cases j <;> rfl

omit [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem adjoint_join_mul_join {L M : Type*} (U : Matrix I J ℂ) (V : Matrix I K ℂ)
    (A : Matrix I L ℂ) (B : Matrix I M ℂ) :
    (join U V)ᴴ*join A B=fromBlocks (Uᴴ*A) (Uᴴ*B) (Vᴴ*A) (Vᴴ*B) := by
  ext i j; cases i <;> cases j <;> rfl

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem join_mul_adjoint_join {L : Type*} (U : Matrix I J ℂ) (V : Matrix I K ℂ)
    (A : Matrix L J ℂ) (B : Matrix L K ℂ) :
    join U V*(join A B)ᴴ=U*Aᴴ+V*Bᴴ := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sum_type,join,conjTranspose_apply]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem halved_twice (M : Matrix I J ℂ) : (1/2:ℂ) • M+(1/2:ℂ) • M=M := by
  rw [←add_smul]; norm_num

omit [Fintype I] [DecidableEq I] in
private theorem halved_hermitian {M : Matrix I I ℂ} (hm : M.IsHermitian) :
    ((1/2:ℂ) • M).IsHermitian := by
  unfold IsHermitian
  simp [conjTranspose_smul,hm.eq]

/-- The doubled pivot with off-diagonal identity blocks and a zero lower diagonal block. -/
def hyper (M : Matrix I I ℂ) : Matrix (I⊕I) (I⊕I) ℂ :=
  fromBlocks M 1 1 0

omit [Fintype I] in
theorem hyper_hermitian {M : Matrix I I ℂ} (hm : M.IsHermitian) : (hyper M).IsHermitian :=
  hm.fromBlocks (by simp) isHermitian_zero

/-- The duplicated-coordinate pivot has equal positive and negative inertia,
regardless of the Hermitian coordinate block M. -/
theorem hyper_congruent (M : Matrix I I ℂ) (hm : M.IsHermitian) :
    Congruent (direct (1:Matrix I I ℂ) (-1:Matrix I I ℂ)) (hyper M) := by
  let H := (1/2:ℂ) • (1:Matrix I I ℂ)
  have hH : Hᴴ=H := (halved_hermitian isHermitian_one).eq
  have hsum : H+H=1 := halved_twice _
  have base : Congruent (direct (1:Matrix I I ℂ) (-1:Matrix I I ℂ)) (hyper (0:Matrix I I ℂ)) := by
    refine ⟨fromBlocks H 1 H (-1),fromBlocks 1 1 H (-H),?_,?_,?_⟩
    · simp [fromBlocks_multiply,hsum]
    · simp [fromBlocks_multiply,hsum]
    · simp [direct,hyper,fromBlocks_conjTranspose,fromBlocks_multiply,hH,hsum]
  let T := (1/2:ℂ) • M
  have hT : Tᴴ=T := (halved_hermitian hm).eq
  have tSum : T+T=M := halved_twice _
  apply base.trans
  refine ⟨fromBlocks 1 0 T 1,fromBlocks 1 0 (-T) 1,?_,?_,?_⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [hyper,fromBlocks_multiply,fromBlocks_conjTranspose,hT,tSum]

theorem npos_hyper (M : Matrix I I ℂ) (hm : M.IsHermitian) :
    npos (hyper_hermitian hm)=Fintype.card I := by
  have plus : realDiag (fun _:I=>(1:ℝ)) =1 := by simp [realDiag,← diagonal_one]
  have minus : realDiag (fun _:I=>(-1:ℝ)) = -1 := by simp [realDiag,←diagonal_one,←diagonal_neg]
  have hp : npos (isHermitian_one : (1:Matrix I I ℂ).IsHermitian)=Fintype.card I := by
    rw [npos_of_diagonal _ (fun _:I=>(1:ℝ)) (plus ▸ Congruent.refl _)]
    simp [PosLabels]
  have hn : npos (isHermitian_one.neg : (-1:Matrix I I ℂ).IsHermitian)=0 := by
    rw [npos_of_diagonal _ (fun _:I=>(-1:ℝ)) (minus ▸ Congruent.refl _)]
    let : IsEmpty (PosLabels (fun _:I=>(-1:ℝ))) := ⟨fun i => by have hit := i.2; norm_num at hit⟩
    exact Fintype.card_of_isEmpty
  rw [←npos_congruent (direct_hermitian isHermitian_one isHermitian_one.neg) _
      (hyper_congruent M hm),
    npos_direct isHermitian_one isHermitian_one.neg, hp, hn, Nat.add_zero]

private def hyperInverse (M : Matrix I I ℂ) : Matrix (I⊕I) (I⊕I) ℂ :=
  fromBlocks 0 1 1 (-M)

private theorem hyper_inverse_mul (M : Matrix I I ℂ) : hyperInverse M*hyper M=1 := by
  simp [hyperInverse,hyper,fromBlocks_multiply]

/-- The coordinate presentation includes a retained block K and the deleted
coordinate block M, whose labels are repeated in the border. -/
def coordinateBorder (A : Matrix I I ℂ) (C : Matrix I J ℂ) (M : Matrix J J ℂ) :
    Matrix (I⊕(J⊕J)) (I⊕(J⊕J)) ℂ :=
  fromBlocks A (join C 0) (join C (0:Matrix I J ℂ))ᴴ (hyper M)

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem coordinate_hermitian (A : Matrix I I ℂ) (C : Matrix I J ℂ) (M : Matrix J J ℂ)
    (ha : A.IsHermitian) (hm : M.IsHermitian) : (coordinateBorder A C M).IsHermitian :=
  ha.fromBlocks rfl (hyper_hermitian hm)

theorem coordinate_inertia (A : Matrix I I ℂ) (C : Matrix I J ℂ) (M : Matrix J J ℂ)
    (ha : A.IsHermitian) (hm : M.IsHermitian) :
    npos (coordinate_hermitian A C M ha hm)=npos ha+Fintype.card J := by
  let : Invertible (hyper M) := invertibleOfLeftInverse _ _ (hyper_inverse_mul M)
  have inv : (hyper M)⁻¹=hyperInverse M := Matrix.inv_eq_left_inv (hyper_inverse_mul M)
  have van : join C (0:Matrix I J ℂ)*(hyper M)⁻¹*(join C (0:Matrix I J ℂ))ᴴ=0 := by
    rw [inv]; simp [hyperInverse,join_mul_blocks,join_mul_adjoint_join]
  have remove : A-join C (0:Matrix I J ℂ)*(hyper M)⁻¹*(join C (0:Matrix I J ℂ))ᴴ=A := by
    rw [van,sub_zero]
  have congr := schur_right A (join C (0:Matrix I J ℂ)) (hyper M) (hyper_hermitian hm)
  rw [remove] at congr
  calc
    _ = npos (direct_hermitian ha (hyper_hermitian hm)) :=
      (npos_congruent _ (coordinate_hermitian A C M ha hm) congr).symm
    _ = npos ha + npos (hyper_hermitian hm) := npos_direct ha (hyper_hermitian hm)
    _ = _ := by rw [npos_hyper M hm]

/-- The actual compressed inverse of the negative lower-space block. -/
def borderResolvent (W : Matrix I I ℂ) (G : Matrix I K ℂ) : Matrix K K ℂ :=
  -(Gᴴ*W⁻¹*G)

omit [Fintype K] [DecidableEq K] in
theorem resolvent_hermitian (W : Matrix I I ℂ) (G : Matrix I K ℂ) (hw : W.IsHermitian) :
    (borderResolvent W G).IsHermitian := by
  simpa [borderResolvent] using schur_left_hermitian W G (0:Matrix K K ℂ) hw isHermitian_zero

/-- The bordered matrix in the exterior and window spectral coordinates. -/
def spectralBorder (W : Matrix I I ℂ) (B : Matrix J J ℂ) (G : Matrix I K ℂ) (F : Matrix J K ℂ) :
    Matrix (I⊕(J⊕K)) (I⊕(J⊕K)) ℂ :=
  fromBlocks W (join (0:Matrix I J ℂ) G) (join (0:Matrix I J ℂ) G)ᴴ (fromBlocks B F Fᴴ 0)

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem spectral_hermitian (W : Matrix I I ℂ) (B : Matrix J J ℂ) (G : Matrix I K ℂ)
    (F : Matrix J K ℂ)
    (hw : W.IsHermitian) (hb : B.IsHermitian) : (spectralBorder W B G F).IsHermitian :=
  hw.fromBlocks rfl (hb.fromBlocks rfl isHermitian_zero)

theorem spectral_inertia (W : Matrix I I ℂ) (B : Matrix J J ℂ) (G : Matrix I K ℂ) (F : Matrix J K ℂ)
    [Invertible W] [Invertible (borderResolvent W G)] (hw : W.IsHermitian) (hb : B.IsHermitian) :
    npos (spectral_hermitian W B G F hw hb)=npos hw+
      (npos (schur_right_hermitian B F (borderResolvent W G) hb (resolvent_hermitian W G hw))+
      npos (resolvent_hermitian W G hw)) := by
  let Q := join (0:Matrix I J ℂ) G
  have middle : fromBlocks B F Fᴴ (0:Matrix K K ℂ) -Qᴴ*W⁻¹*Q=fromBlocks B F Fᴴ
      (borderResolvent W G) := by
    rw [Matrix.mul_assoc,show W⁻¹*Q=join 0 (W⁻¹*G) by simp [Q,mul_join],
        show Q=join (0:Matrix I J ℂ) G by rfl,
      adjoint_join_mul_join]
    simp only [conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul]
    ext i j; cases i <;> cases j <;> simp [borderResolvent,Matrix.mul_assoc]
  have first := schur_left W Q (fromBlocks B F Fᴴ (0:Matrix K K ℂ)) hw
  rw [middle] at first
  have hr := resolvent_hermitian W G hw
  have hmid := hb.fromBlocks (rfl : Fᴴ=Fᴴ) hr
  calc
    _ = npos (direct_hermitian hw hmid) :=
      (npos_congruent _ (spectral_hermitian W B G F hw hb) first).symm
    _ = npos hw + npos hmid := npos_direct hw hmid
    _ = _ := congrArg (npos hw + ·) (npos_schur_right B F _ hb hr)

/-- The exact signed deletion balance. The two coordinate presentations are
related by an invertible change of basis. The inverse on W and the compression
to the deleted coordinates may each have positive and negative eigenvalues. -/
theorem bordered_inertia {Widx Vidx : Type*} [Fintype Widx] [Fintype Vidx]
    [DecidableEq Widx] [DecidableEq Vidx]
    (A : Matrix I I ℂ) (C : Matrix I K ℂ) (M : Matrix K K ℂ)
    (W : Matrix Widx Widx ℂ) (B : Matrix Vidx Vidx ℂ) (G : Matrix Widx K ℂ) (F : Matrix Vidx K ℂ)
    [Invertible W] [Invertible (borderResolvent W G)] (ha : A.IsHermitian) (hm : M.IsHermitian)
    (hw : W.IsHermitian) (hb : B.IsHermitian)
    (same : Congruent (coordinateBorder A C M) (spectralBorder W B G F)) :
    npos ha+Fintype.card K=npos hw+
      (npos (schur_right_hermitian B F (borderResolvent W G) hb (resolvent_hermitian W G hw))+
      npos (resolvent_hermitian W G hw)) := by
  rw [←coordinate_inertia A C M ha hm,←spectral_inertia W B G F hw hb]
  exact npos_congruent _ _ same

private def perm (e : I ≃ J) : Matrix I J ℂ := fun i j => if e i = j then 1 else 0

omit [Fintype I] [DecidableEq I] in
private theorem perm_mul {L : Type*} (e : I ≃ J) (A : Matrix J L ℂ) :
    perm e*A=A.submatrix e id := by
  ext i j; simp [perm,Matrix.mul_apply,ite_mul]

omit [Fintype J] [DecidableEq I] in
private theorem mul_perm {L : Type*} (e : I ≃ J) (A : Matrix L I ℂ) :
    A*perm e=A.submatrix id e.symm := by
  classical
  ext i j; simp [perm,Matrix.mul_apply,mul_ite,← e.eq_symm_apply]

omit [Fintype I] [Fintype J] in
private theorem star_perm (e : I ≃ J) : (perm e)ᴴ=perm e.symm := by
  ext i j
  simp [perm,conjTranspose_apply,← e.eq_symm_apply,eq_comm]

theorem congruent_reindex (A : Matrix I I ℂ) (e : I ≃ J) :
    Congruent A (A.submatrix e.symm e.symm) := by
  refine ⟨perm e,perm e.symm,?_,?_,?_⟩
  · rw [perm_mul]; ext i j; simp [perm,Matrix.one_apply]
  · rw [perm_mul]; ext i j; simp [perm,Matrix.one_apply]
  · rw [star_perm,perm_mul,mul_perm]; rfl

/-- An ordinary bordered matrix with external coordinate-inclusion columns. -/
def border (A : Matrix I I ℂ) (E : Matrix I K ℂ) : Matrix (I⊕K) (I⊕K) ℂ :=
  fromBlocks A E Eᴴ 0

theorem border_change (A : Matrix I I ℂ) (E : Matrix I K ℂ) (U : Matrix I J ℂ) (V : Matrix J I ℂ)
    (uv : U * V = 1) (vu : V * U = 1) :
    Congruent (border A E) (border (Uᴴ*A*U) (Uᴴ*E)) := by
  refine ⟨fromBlocks U 0 0 (1:Matrix K K ℂ),fromBlocks V 0 0 (1:Matrix K K ℂ),?_,?_,?_⟩
  · simp [fromBlocks_multiply,uv]
  · simp [fromBlocks_multiply,vu]
  · simp [border,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_mul,Matrix.mul_assoc]

/-- Stack two matrices with the same column index set vertically. -/
@[expose] def stack (U : Matrix I K ℂ) (V : Matrix J K ℂ) : Matrix (I⊕J) K ℂ := Sum.elim U V

theorem coordinate_reassociation (A : Matrix I I ℂ) (C : Matrix I K ℂ) (M : Matrix K K ℂ) :
    Congruent (border (fromBlocks A C Cᴴ M) (stack (0:Matrix I K ℂ) (1:Matrix K K ℂ)))
      (coordinateBorder A C M) := by
  apply (congruent_reindex _ (Equiv.sumAssoc I K K)).trans
  convert Congruent.refl (coordinateBorder A C M) using 1
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> first
    | rfl
    | change (1 : Matrix K K ℂ)ᴴ i j = (1 : Matrix K K ℂ) i j
      rw [conjTranspose_one]

theorem spectral_reassociation (W : Matrix I I ℂ) (B : Matrix J J ℂ) (G : Matrix I K ℂ)
    (F : Matrix J K ℂ) :
    Congruent (border (direct W B) (stack G F)) (spectralBorder W B G F) := by
  apply (congruent_reindex _ (Equiv.sumAssoc I J K)).trans
  convert Congruent.refl (spectralBorder W B G F) using 1
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> first
    | rfl
    | exact (map_zero (starRingEnd ℂ)).symm

/-- The shared border follows directly from a unitary spectral basis of the
original matrix, transporting the coordinate inclusion together with it. -/
theorem shared_border {Widx Vidx : Type*} [Fintype Widx] [Fintype Vidx]
    [DecidableEq Widx] [DecidableEq Vidx]
    (A : Matrix I I ℂ) (C : Matrix I K ℂ) (M : Matrix K K ℂ)
    (W : Matrix Widx Widx ℂ) (B : Matrix Vidx Vidx ℂ) (G : Matrix Widx K ℂ) (F : Matrix Vidx K ℂ)
    (U : Matrix (I ⊕ K) (Widx ⊕ Vidx) ℂ) (uu : U * Uᴴ = 1) (uu' : Uᴴ * U = 1)
    (split : Uᴴ * fromBlocks A C Cᴴ M * U = direct W B)
    (inclusion : Uᴴ * stack (0 : Matrix I K ℂ) (1 : Matrix K K ℂ) = stack G F) :
    Congruent (coordinateBorder A C M) (spectralBorder W B G F) := by
  have mid := border_change (fromBlocks A C Cᴴ M)
      (stack (0:Matrix I K ℂ) (1:Matrix K K ℂ)) U Uᴴ uu uu'
  rw [split,inclusion] at mid
  exact (coordinate_reassociation A C M).symm.trans (mid.trans (spectral_reassociation W B G F))

/-- The number of strictly negative eigenvalues, counted with multiplicity. -/
def nneg {A : Matrix I I ℂ} (ha : A.IsHermitian) := Fintype.card {i // ha.eigenvalues i<0}

theorem inertia_exhausts {A : Matrix I I ℂ} [Invertible A] (ha : A.IsHermitian) :
    npos ha+nneg ha=Fintype.card I := by
  have nz (i : I) : ha.eigenvalues i≠0 := by
    intro eq
    apply (isUnit_det_of_invertible A).ne_zero
    rw [ha.det_eq_prod_eigenvalues]
    exact prod_eq_zero (mem_univ i) (by simp [eq])
  let p (i : I) := 0<ha.eigenvalues i
  have split (i : I) : ha.eigenvalues i<0 ↔ ¬p i := by
    exact ⟨fun h => not_lt_of_ge h.le, fun h => lt_of_le_of_ne (le_of_not_gt h) (nz i)⟩
  let e := Equiv.subtypeEquivRight split
  exact Fintype.card_sum.symm.trans
      (Fintype.card_congr ((Equiv.sumCongr (Equiv.refl _) e).trans (Equiv.sumCompl p)))

/-- The exact signed formula for an arbitrary invertible compressed resolvent.
All dimensions refer to the actual matrix and all counts include multiplicity. -/
theorem signed_coordinate_deletion {Widx Vidx : Type*} [Fintype Widx] [Fintype Vidx]
    [DecidableEq Widx] [DecidableEq Vidx]
    (A : Matrix I I ℂ) (C : Matrix I K ℂ) (M : Matrix K K ℂ)
    (W : Matrix Widx Widx ℂ) (B : Matrix Vidx Vidx ℂ) (G : Matrix Widx K ℂ) (F : Matrix Vidx K ℂ)
    [Invertible W] [Invertible (borderResolvent W G)] (ha : A.IsHermitian) (hm : M.IsHermitian)
    (hw : W.IsHermitian) (hb : B.IsHermitian)
    (U : Matrix (I ⊕ K) (Widx ⊕ Vidx) ℂ) (uu : U * Uᴴ = 1) (uu' : Uᴴ * U = 1)
    (split : Uᴴ * fromBlocks A C Cᴴ M * U = direct W B)
    (inclusion : Uᴴ * stack (0 : Matrix I K ℂ) (1 : Matrix K K ℂ) = stack G F) :
    (npos ha:ℤ)=(npos hw:ℤ)+npos
        (schur_right_hermitian B F (borderResolvent W G) hb (resolvent_hermitian W G hw))-
      nneg (resolvent_hermitian W G hw) := by
  have balance := bordered_inertia A C M W B G F ha hm hw hb
    (shared_border A C M W B G F U uu uu' split inclusion)
  have total := inertia_exhausts (resolvent_hermitian W G hw)
  omega


end RandomHermitianBorder

end

end Papers.fourier_ten_percent
