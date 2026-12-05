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

public import Papers.fourier_ten_percent.FourierFreeModelConditional
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exterior scalar spectral bound for two copies of a finite marginal. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel

open Matrix Finset Monoid.CoprodI ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] [Monoid I]

theorem op_ofReal_smul {W : Type*} (r : ℝ) (A : Operator W) :
    (r : ℂ) • A = r • A := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext w
  change (r : ℂ) * A x w = r • A x w
  exact Complex.real_smul.symm

private def emptyMatrix : Matrix I I ℂ :=
  diagonal (fun i => if i=1 then 1 else 0)

omit [Monoid I] in
private theorem block_smul_local {W T : Type*} (e : W ≃ I × T) (c : ℂ) (A : Matrix I I ℂ) :
    block e (c • A) = c • block e A := by
  simp [block, smul_smul, Finset.smul_sum]

/-- The projection selecting the words which have no initial letter from factor `s`. -/
def headProjection (s : Bool) : Operator (Word (fun _ : Bool => I)) :=
  block (splitWord s) emptyMatrix

omit [Fintype I] in
private theorem head_iff (s : Bool) (w : Word (fun _ : Bool => I)) :
    ((splitWord s) w).1 = 1 ↔ w.fstIdx ≠ some s := by
  constructor
  · intro hw
    obtain ⟨⟨i,t⟩,rfl⟩ := (splitWord s).symm.surjective w
    simp only [Equiv.apply_symm_apply] at hw
    subst i; rw [attach_one]; exact t.property
  · intro hw
    change (Word.equivPair s w).head = 1
    rw [Word.equivPair_eq_of_fstIdx_ne hw]

theorem headProjection_apply (s : Bool) (y : Hilbert (Word (fun _ : Bool => I))) (w) :
    headProjection s y w = if w.fstIdx = some s then 0 else y w := by
  rw [headProjection, block_apply]
  simp only [emptyMatrix, Matrix.diagonal_apply, ite_mul, zero_mul, one_mul]
  by_cases hw : w.fstIdx = some s
  · have hn : ((splitWord s) w).1 ≠ 1 := by simpa [head_iff] using hw
    simp [hw, hn]
  · have hn := (head_iff s w).mpr hw
    have he : (splitWord (G:=fun _ : Bool => I) s).symm (1, (splitWord s w).2) = w := by
      apply (splitWord s).symm_apply_eq.mpr
      exact Prod.ext hn.symm rfl
    simp [hw,hn,he]

private theorem head_sandwich (s : Bool) (p : Mass I) (f : I → ℂ) :
    headProjection s * colorOperator (fun _ : Bool => p) s f * headProjection s =
      (∑ j, (p.val j:ℂ)*f j) • headProjection s := by
  unfold headProjection colorOperator
  rw [← block_mul, ← block_mul, ← block_smul_local]
  congr 1
  ext i j
  rw [emptyMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      Matrix.diagonal_apply]
  by_cases hi : i=1 <;> by_cases hj : j=1 <;> simp_all [colorMatrix_mean, Ne.symm]

private theorem head_star (s : Bool) :
    star (headProjection (I:=I) s) = headProjection s := by
  rw [headProjection, star_eq_adjoint, block_adjoint]
  congr 1
  ext i j
  by_cases hij : i=j <;> simp [emptyMatrix, Matrix.conjTranspose_apply,
    Ne.symm, *]

private theorem color_real_star (s : Bool) (p : Mass I) (f : I → ℝ) :
    star (colorOperator (fun _ : Bool => p) s (fun j => (f j:ℂ))) =
      colorOperator (fun _ : Bool => p) s (fun j => (f j:ℂ)) := by
  rw [colorOperator_star]
  congr 1; funext j; simp

/-- The vacuum-row Schur inequality on every fiber of either word decomposition. -/
theorem scalar_schur_bound (p : Mass I) (s : Bool) (k : I → ℝ) (hk : ∀ j, 0 < k j)
    (M : ℝ) (hm : 0 < M) (mean : ∑ j, p.val j / k j = M) :
    M⁻¹ • headProjection (I:=I) s ≤ colorOperator (fun _ : Bool => p) s (fun j => (k j:ℂ)) := by
  let C (f : I → ℝ) := colorOperator (fun _ : Bool => p) s (fun j => (f j:ℂ))
  let E := headProjection (I:=I) s
  let L := C (fun j => Real.sqrt (k j))
  let N := C (fun j => (Real.sqrt (k j))⁻¹)
  let a : ℂ := (M:ℂ)⁻¹
  have hs (j : I) := Real.sq_sqrt (hk j).le
  have hn (j : I) := (Real.sqrt_pos.mpr (hk j)).ne'
  have mult (f g : I → ℝ) : C f * C g = C (fun j => f j * g j) := by
    unfold C; rw [← colorOperator_mul]; congr 1; funext j; simp
  have LN : L*N=1 := by
    rw [show L*N=C (fun j => Real.sqrt (k j)*(Real.sqrt (k j))⁻¹) from mult _ _]
    have one : (fun j => Real.sqrt (k j)*(Real.sqrt (k j))⁻¹) = fun _ : I => 1 := by
      funext i; exact mul_inv_cancel₀ (hn i)
    rw [one]; exact colorOperator_one _ _
  have NL : N*L=1 := by
    rw [show N*L=C (fun j => (Real.sqrt (k j))⁻¹*Real.sqrt (k j)) from mult _ _]
    have one : (fun j => (Real.sqrt (k j))⁻¹*Real.sqrt (k j)) = fun _ : I => 1 := by
      funext i; exact inv_mul_cancel₀ (hn i)
    rw [one]; exact colorOperator_one _ _
  have LL : L*L=C k := by
    rw [show L*L=C (fun j => Real.sqrt (k j)*Real.sqrt (k j)) from mult _ _]
    congr 1; funext i; rw [←sq, hs]
  have ENNE : E*(N*N)*E = (M:ℂ) • E := by
    rw [show N*N=C (fun j => (Real.sqrt (k j))⁻¹*(Real.sqrt (k j))⁻¹) from mult _ _,head_sandwich]
    congr 1
    push_cast
    rw [← mean]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_inv, ←sq, ← Complex.ofReal_pow, hs]; ring
  have sa : star a=a := by simp [a]
  have sl : star L=L := color_real_star _ _ _
  have sn : star N=N := color_real_star _ _ _
  have se : star E=E := head_star s
  let Y := L - a • (N*E)
  have factor : star Y * Y = C k - a • E := by
    dsimp only [Y]
    rw [star_sub, star_smul, StarMul.star_mul, sl, sn, se, sa]
    simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc]
    rw [← mul_assoc L N E, LN, one_mul, mul_assoc E N L, NL, mul_one]
    rw [show E*N*(N*E)=E*(N*N)*E by noncomm_ring,ENNE,smul_smul]
    have aa : a*(M:ℂ)=1 := inv_mul_cancel₀ (by exact_mod_cast hm.ne')
    rw [aa, one_smul, sub_self, smul_zero, sub_zero, LL]
  rw [← sub_nonneg]
  change 0 ≤ C k - M⁻¹ • E
  have sm : M⁻¹ • E = a • E := by dsimp [a]; rw [← Complex.ofReal_inv, op_ofReal_smul]
  rw [sm, ← factor]
  exact star_mul_self_nonneg Y


private theorem heads_cover :
    (1 : Operator (Word (fun _ : Bool => I))) ≤ headProjection false + headProjection true := by
  let A : Operator (Word (fun _ : Bool => I)) := headProjection false + headProjection true - 1
  have sa : star A = A := by simp [A,head_star]
  have sqA : A*A=A := by
    apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext w
    have action (y : Hilbert (Word (fun _ : Bool => I))) :
        A y w = (if w.fstIdx=some false then 0 else y w) +
                (if w.fstIdx=some true then 0 else y w) - y w := by
      change headProjection false y w + headProjection true y w - y w = _
      rw [headProjection_apply,headProjection_apply]
    change A (A x) w = A x w
    rw [action (A x),action x]
    cases h : w.fstIdx with
    | none => simp
    | some s => cases s <;> simp
  rw [← sub_nonneg]
  change 0 ≤ A
  simpa only [sa,sqA] using star_mul_self_nonneg A

/-- The mean of the finite scalar marginal resolvent. -/
@[expose] def scalarCauchy (p : Mass I) (d : I → ℝ) (v : ℝ) := ∑ j, p.val j / (v-d j)

/-- The scalar parameter of the sum of two equal marginals. -/
@[expose] def scalarShift (p : Mass I) (d : I → ℝ) (v : ℝ) := 2*v - (scalarCauchy p d v)⁻¹

/-- Sum of the two copies of the given finite scalar color observable. -/
@[expose] def scalarFreeSum (p : Mass I) (d : I → ℝ) : Operator (Word (fun _ : Bool => I)) :=
  colorOperator (fun _ : Bool => p) false (fun j => (d j:ℂ)) +
  colorOperator (fun _ : Bool => p) true (fun j => (d j:ℂ))

private theorem color_const_sub (p : Mass I) (s : Bool) (d : I → ℝ) (v : ℝ) :
    colorOperator (fun _ : Bool => p) s (fun j => ((v - d j : ℝ):ℂ)) =
      v • (1 : Operator (Word (fun _ : Bool => I))) -
        colorOperator (fun _ : Bool => p) s (fun j => (d j:ℂ)) := by
  have hd : diagonal (fun j => ((v-d j : ℝ):ℂ)) =
      (v:ℂ) • (1 : Matrix I I ℂ) - diagonal (fun j => (d j:ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [h]
  have hm : colorMatrix p (fun j => ((v-d j : ℝ):ℂ)) =
       (v:ℂ) • (1 : Matrix I I ℂ) - colorMatrix p (fun j => (d j:ℂ)) := by
    unfold colorMatrix; rw [hd]; simp [Matrix.mul_sub,Matrix.sub_mul,
        colorRotation_sq]
  unfold colorOperator
  rw [hm, ← block_one (splitWord (G:=fun _ : Bool => I) s), ← op_ofReal_smul v]
  simp [block,sub_smul,smul_smul,Finset.sum_sub_distrib,Finset.smul_sum]

omit [DecidableEq I] [Monoid I] in
theorem scalarCauchy_pos (p : Mass I) (d : I → ℝ) {v : ℝ} (hv : ∀ j, d j < v) :
    0<scalarCauchy p d v := by
  have exists_pos : ∃ i, 0 < p.val i := by
    by_contra! hu
    have all : ∀ i, p.val i = 0 := fun i => le_antisymm (hu i) (p.property.1 i)
    have mass := p.property.2
    simp [all] at mass
  obtain ⟨i,hi'⟩ := exists_pos
  exact Finset.sum_pos' (fun j _ => div_nonneg (p.property.1 j) (sub_pos.mpr (hv j)).le)
    ⟨i,Finset.mem_univ _,div_pos hi' (sub_pos.mpr (hv i))⟩

open scoped ComplexOrder in
private theorem op_real_smul_mono {W : Type*} {A B : Operator W} {r : ℝ}
    (hr : 0 ≤ r) (hab : A ≤ B) : r • A ≤ r • B := by
  simpa only [op_ofReal_smul] using
    smul_le_smul_of_nonneg_left hab (Complex.zero_le_real.mpr hr)

/-- Any exterior marginal parameter gives an upper spectral bound in the
actual reduced-word operator representation. -/
theorem scalar_free_upper (p : Mass I) (d : I → ℝ) (v : ℝ) (hv : ∀ j, d j < v) :
    scalarFreeSum p d ≤ scalarShift p d v • (1 : Operator (Word (fun _ : Bool => I))) := by
  let M := scalarCauchy p d v
  have hm := scalarCauchy_pos p d hv
  have flank (s : Bool) := scalar_schur_bound p s (fun j => v-d j)
    (fun j => sub_pos.mpr (hv j)) M hm rfl
  have leA := op_real_smul_mono (inv_nonneg.mpr hm.le) (heads_cover (I:=I))
  rw [smul_add] at leA
  have bound := leA.trans (add_le_add (flank false) (flank true))
  rw [color_const_sub,color_const_sub] at bound
  change _ ≤ (2*v-M⁻¹) • (1 : Operator (Word (fun _ : Bool => I)))
  unfold scalarFreeSum
  rw [sub_smul, show 2*v=v+v by ring, add_smul]
  exact le_sub_iff_add_le.mpr (by
    have hh := le_sub_iff_add_le.mp (show M⁻¹ • (1:Operator (Word (fun _ : Bool => I))) ≤
        (v • 1 + v • 1) -
         (colorOperator (fun _ : Bool => p) false (fun j => (d j:ℂ)) +
          colorOperator (fun _ : Bool => p) true (fun j => (d j:ℂ)))
              from by convert bound using 1; abel)
    simpa [add_comm] using hh)

omit [DecidableEq I] [Monoid I] in
/-- The two-marginal branch is increasing precisely when the centered
second resolvent moment is smaller than the square of its mean. -/
theorem scalarShift_deriv (p : Mass I) (d : I → ℝ) {v : ℝ} (hv : ∀ j, d j < v) :
    HasDerivAt (scalarShift p d)
      (2 - (∑ j, p.val j/(v-d j)^2) / (scalarCauchy p d v)^2) v := by
  have deriv (j : I) :
      HasDerivAt (fun y => p.val j/(y-d j)) (- (p.val j/(v-d j)^2)) v := by
    simpa [id_eq, neg_div] using
      (hasDerivAt_const v (p.val j)).fun_div ((hasDerivAt_id v).sub_const (d j))
        (sub_pos.mpr (hv j)).ne'
  have sumD := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => deriv j)
  have m : HasDerivAt (scalarCauchy p d) (-∑ j, p.val j/(v-d j)^2) v := by
    simpa [scalarCauchy,Finset.sum_neg_distrib] using! sumD
  have invD := m.inv (scalarCauchy_pos p d hv).ne'
  simpa [scalarShift] using! ((hasDerivAt_id v).const_mul 2).fun_sub invD

open Filter Set
open scoped Topology

/-- A stable exterior parameter gives an open spectral gap with an explicit
positive lower scalar bound on the actual pencil. -/
theorem scalar_free_gap (p : Mass I) (d : I → ℝ) {v : ℝ} (hv : ∀ j, d j < v)
    (stable : ∑ j, p.val j / (v - d j) ^ 2 < 2 * (scalarCauchy p d v) ^ 2) :
    ∃ ε : ℝ, 0<ε ∧
      ε • (1 : Operator (Word (fun _ : Bool => I))) ≤
        scalarShift p d v • (1 : Operator (Word (fun _ : Bool => I))) - scalarFreeSum p d := by
  have hd := scalarShift_deriv p d hv
  have hdpos : 0 < 2 - (∑ j, p.val j/(v-d j)^2) / (scalarCauchy p d v)^2 :=
    sub_pos.mpr ((div_lt_iff₀ (sq_pos_of_pos (scalarCauchy_pos p d hv))).mpr stable)
  have slopepos := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds hdpos)
  have restrict : 𝓝[<] v ≤ 𝓝[≠] v := nhdsWithin_mono v (fun y hy he => hy.ne he)
  have atoms : ∀ᶠ y in 𝓝[<] v, ∀ j, d j<y := Filter.eventually_all.mpr (fun j =>
    (lt_mem_nhds (hv j)).filter_mono nhdsWithin_le_nhds)
  have below : ∀ᶠ y in 𝓝[<] v, y<v := self_mem_nhdsWithin
  obtain ⟨y,hy,hv',hypos⟩ := (below.and (atoms.and (slopepos.filter_mono restrict))).exists
  rw [slope_def_field] at hypos
  have down : scalarShift p d y < scalarShift p d v := by
    rcases (div_pos_iff.mp hypos) with h | h
    · exact False.elim (lt_asymm (sub_neg.mpr hy) h.2)
    · exact sub_neg.mp h.1
  refine ⟨_,sub_pos.mpr down,?_⟩
  rw [sub_smul,sub_le_sub_iff_left]
  exact scalar_free_upper p d y hv'

/-- In particular the exterior real shift belongs to the resolvent set of
the actual two-factor reduced product. -/
theorem scalar_free_isUnit (p : Mass I) (d : I → ℝ) {v : ℝ} (hv : ∀ j, d j < v)
    (stable : ∑ j, p.val j / (v - d j) ^ 2 < 2 * (scalarCauchy p d v) ^ 2) :
    IsUnit (algebraMap ℂ _ ((scalarShift p d v : ℝ):ℂ) - scalarFreeSum p d) := by
  obtain ⟨ε,hε,bound⟩ := scalar_free_gap p d hv stable
  have one : (0 : Operator (Word (fun _ : Bool => I))) ≤ 1 := zero_le_one
  have hεpos := op_real_smul_mono hε.le one
  rw [smul_zero] at hεpos
  have un : IsUnit (ε • (1 : Operator (Word (fun _ : Bool => I)))) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr hε.ne').map _
  rw [Algebra.algebraMap_eq_smul_one,op_ofReal_smul]
  exact CStarAlgebra.isUnit_of_le _ bound ⟨hεpos, un⟩

end FourierFreeModel

end

end Papers.fourier_ten_percent
