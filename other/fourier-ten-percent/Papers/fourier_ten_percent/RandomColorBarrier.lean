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

public import Papers.fourier_ten_percent.RandomHermitianGap
import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite color-revelation barriers for strict positive Hermitian inertia. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomColorBarrier
open Matrix Finset RandomHermitianBorder RandomHermitianGap
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-- The integer increments may be negative. Both barriers use the same increment
at every stage, while all intermediate inequalities may be strict. -/
theorem integer_barriers {L U c : ℕ → ℤ} {J : ℕ}
    (lower : ∀ j < J, L j + c j ≤ L (j + 1))
    (upper : ∀ j < J, U (j + 1) ≤ U j + c j) :
    L 0+∑ j∈range J,c j ≤ L J ∧ U J ≤ U 0+∑ j∈range J,c j := by
  have every (n : ℕ) (hn : n ≤ J) :
      L 0+∑ j∈range n,c j ≤ L n ∧ U n ≤ U 0+∑ j∈range n,c j := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hl,hu⟩ := ih (by omega)
      have l := lower n (by omega)
      have u := upper n (by omega)
      rw [sum_range_succ]
      omega
  exact every J le_rfl

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- Adding a nonnegative scalar identity is a positive-semidefinite increment. -/
theorem scalar_posSemidef {t : ℝ} (ht : 0 ≤ t) :
    ((t : ℂ) • (1 : Matrix I I ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr ht)

/-- Finite Loewner slope: moving from u to v lowers the matrix by at
least (v-u) times the identity. -/
@[expose] def UnitSlopeOn (S : Set ℝ) (A : ℝ → Matrix I I ℂ) : Prop :=
  ∀ {u v}, u∈S → v∈S → u≤v → (shift (A u) (u-v)-A v).PosSemidef

omit [DecidableEq I] in
/-- A Hermitian form with nonnegative real quadratic evaluations is positive
semidefinite, including at a zero eigenvalue. -/
theorem posSemidef_of_qform {D : Matrix I I ℂ} (hd : D.IsHermitian)
    (positive : ∀ x, 0 ≤ qform D x) : D.PosSemidef := by
  classical
  apply hd.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  obtain ⟨U,_,_,_,eq⟩ := (spectral_congruent hd).symm
  let a : I → ℂ := Pi.single i 1
  have value := positive (U *ᵥ a)
  rw [←qform_pullback,←eq,qform_diagonal] at value
  simpa [a,Pi.single_apply] using value

/-- Recover the finite Loewner slope on a regular real interval from the
nonpositive derivatives of all shift-compensated quadratic forms. -/
theorem unitSlope_of_derivatives {S : Set ℝ} (convex : Convex ℝ S)
    {A : ℝ → Matrix I I ℂ} (herm : ∀ s, (A s).IsHermitian)
    (v : (I → ℂ) → ℝ → ℝ)
    (cont : ∀ x, ContinuousOn (fun s => qform (shift (A s) s) x) S)
    (deriv : ∀ x s, s ∈ interior S → HasDerivAt (fun t => qform (shift (A t) t) x) (v x s) s)
    (negative : ∀ x s, s ∈ interior S → v x s ≤ 0) : UnitSlopeOn S A := by
  intro u w hu hw huw
  have eq : shift (A u) (u-w)-A w = shift (A u) u - shift (A w) w := by
    ext i j
    simp [shift,sub_mul]
    ring
  rw [eq]
  apply posSemidef_of_qform ((shift_hermitian (herm u) u).sub (shift_hermitian (herm w) w))
  intro x
  have ant := antitoneOn_of_hasDerivWithinAt_nonpos convex (cont x)
    (fun s hs => (deriv x s hs).hasDerivWithinAt) (negative x)
  have order := ant hu hw huw
  unfold qform at order ⊢
  rwa [sub_mulVec,dotProduct_sub,Complex.sub_re,sub_nonneg]

/-- Evaluate the lower comparison on a more positive old spectral shift. -/
theorem absorb_lower {S : Set ℝ} {A : ℝ → Matrix I I ℂ}
    (herm : ∀ s, (A s).IsHermitian) (slope : UnitSlopeOn S A)
    {u v b : ℝ} (hu : u ∈ S) (hv : v ∈ S) (hb : 0 ≤ b) (stride : u + b ≤ v) :
    npos (herm v) ≤ npos (shift_hermitian (herm u) (-b)) := by
  apply npos_monotone
  have order := slope hu hv (by linarith : u≤v)
  have extra := scalar_posSemidef (I:=I) (show 0≤v-u-b by linarith)
  convert order.add extra using 1
  unfold shift
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_neg]
  ring

/-- Evaluate the upper comparison on a more negative old spectral shift. -/
theorem absorb_upper {S : Set ℝ} {A : ℝ → Matrix I I ℂ}
    (herm : ∀ s, (A s).IsHermitian) (slope : UnitSlopeOn S A)
    {u v b : ℝ} (hu : u ∈ S) (hv : v ∈ S) (hb : 0 ≤ b) (stride : u + b ≤ v) :
    npos (shift_hermitian (herm v) b) ≤ npos (herm u) := by
  apply npos_monotone
  have order := slope hu hv (by linarith : u≤v)
  have extra := scalar_posSemidef (I:=I) (show 0≤v-u-b by linarith)
  convert order.add extra using 1
  unfold shift
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Complex.ofReal_sub]
  ring

/-- Deterministic multistage barrier theorem. The Schur comparisons in
'lower' and 'upper' are at the identical real shift before Loewner absorption.
The two old endpoints start in the same inertia component. -/
theorem hermitian_barriers (S : Set ℝ) (A : ℕ → ℝ → Matrix I I ℂ)
    (herm : ∀ j s, (A j s).IsHermitian) (L U : ℕ → ℝ) (c : ℕ → ℤ)
    (b : ℝ) (J : ℕ) (hb : 0 ≤ b)
    (slope : ∀ j < J, UnitSlopeOn S (A j))
    (inside : ∀ j ≤ J, L j ∈ S ∧ U j ∈ S)
    (stride : ∀ j < J, L (j + 1) + b ≤ L j ∧ U j + b ≤ U (j + 1))
    (lower : ∀ j < J, (npos (shift_hermitian (herm j (L (j + 1))) (-b)) : ℤ) + c j ≤
      npos (herm (j + 1) (L (j + 1))))
    (upper : ∀ j < J, (npos (herm (j + 1) (U (j + 1))) : ℤ) ≤
      npos (shift_hermitian (herm j (U (j + 1))) b) + c j)
    (start : npos (herm 0 (L 0)) = npos (herm 0 (U 0))) (finish : L J = U J) :
    (npos (herm J (L J)):ℤ)=(npos (herm 0 (L 0)):ℤ)+∑ j∈range J,c j := by
  let lo (j : ℕ) : ℤ := npos (herm j (L j))
  let hi (j : ℕ) : ℤ := npos (herm j (U j))
  have low (j : ℕ) (hj : j<J) : lo j+c j≤lo (j+1) := by
    have cut := absorb_lower (herm j) (slope j hj) (inside (j+1) (by omega)).1
      (inside j hj.le).1 hb (stride j hj).1
    have step := lower j hj
    dsimp [lo]
    omega
  have high (j : ℕ) (hj : j<J) : hi (j+1)≤hi j+c j := by
    have cut := absorb_upper (herm j) (slope j hj) (inside j hj.le).2
      (inside (j+1) (by omega)).2 hb (stride j hj).2
    have step := upper j hj
    dsimp [hi]
    omega
  have h := integer_barriers low high
  dsimp [lo,hi] at h
  have fin : npos (herm J (L J))=npos (herm J (U J)) := by rw [finish]
  omega

/-- For a completed exposure, summing signed corrections over successive
batches equals the observed color histogram, with no probability assumptions. -/
theorem realized_color_counts {Site Color : Type*} [Fintype Site] [Fintype Color]
    [DecidableEq Color] (J : ℕ) (batch : Site → ℕ) (label : Site → Color)
    (cost : Color → ℤ) (done : ∀ i, batch i < J) :
    (∑ j∈range J, ∑ i∈univ.filter (fun i => batch i=j),cost (label i)) =
      ∑ l, ((univ.filter (fun i => label i=l)).card:ℤ)*cost l := by
  classical
  calc
    _ = ∑ i, ∑ j∈range J, if batch i=j then cost (label i) else 0 := by
      simp only [sum_filter]
      exact sum_comm
    _ = ∑ i,cost (label i) := by
      apply sum_congr rfl
      intro i _
      simp [mem_range.mpr (done i)]
    _ = ∑ l, ∑ i, if label i=l then cost l else 0 := by
      rw [sum_comm]
      simp
    _ = _ := by
      apply sum_congr rfl
      intro l _
      rw [←sum_filter]
      simp

omit [Fintype I] [DecidableEq I] in
/-- An arbitrary family of Hermitian site blocks, with varying colors
and no invertibility requirement on any individual block. -/
theorem blocks_hermitian {J : Type*} [DecidableEq J]
    {B : J → Matrix I I ℂ} (h : ∀ j, (B j).IsHermitian) :
    (blockDiagonal B).IsHermitian := by
  unfold IsHermitian
  rw [blockDiagonal_conjTranspose]
  simp only [(h _).eq]

theorem npos_blocks {J : Type*} [Fintype J] [DecidableEq J]
    {B : J → Matrix I I ℂ} (h : ∀ j, (B j).IsHermitian) :
    npos (blocks_hermitian h)=∑ j, npos (h j) := by
  classical
  choose U V uv vu diagonal using fun j => spectral_congruent (h j)
  have equiv : Congruent (blockDiagonal (fun j => realDiag (h j).eigenvalues))
      (blockDiagonal B) := by
    refine ⟨blockDiagonal U,blockDiagonal V,?_,?_,?_⟩
    · simp [←blockDiagonal_mul,uv,←Pi.one_def]
    · simp [←blockDiagonal_mul,vu,←Pi.one_def]
    · simp only [blockDiagonal_conjTranspose,←blockDiagonal_mul]
      exact congrArg blockDiagonal (funext diagonal)
  have diag : blockDiagonal (fun j => realDiag (h j).eigenvalues) =
      realDiag (fun i : I×J => (h i.2).eigenvalues i.1) := by
    unfold realDiag
    rw [blockDiagonal_diagonal]
  rw [diag] at equiv
  rw [npos_of_diagonal _ _ equiv]
  let e : PosLabels (fun i : I×J => (h i.2).eigenvalues i.1) ≃
      (j : J) × PosLabels (h j).eigenvalues :=
    ⟨fun x => ⟨x.val.2,⟨x.val.1,x.property⟩⟩,
     fun x => ⟨(x.2.val,x.1),x.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans Fintype.card_sigma

omit [Fintype I] in
/-- Shifting each site block agrees exactly with shifting the entire auxiliary matrix. -/
theorem shifted_blocks {J : Type*} [DecidableEq J] (B : J → Matrix I I ℂ) (t : ℝ) :
    shift (blockDiagonal B) t=blockDiagonal (fun j => shift (B j) t) := by
  unfold shift
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,blockDiagonal_apply]
  by_cases same : i.2=j.2 <;> simp [same,Matrix.one_apply,Prod.ext_iff]

theorem npos_shift_in_gap {X : Matrix I I ℂ} (hx : X.IsHermitian) {t e : ℝ}
    (radius : |t| ≤ e) (gap : ∀ i, e < |hx.eigenvalues i|) :
    npos (shift_hermitian hx t)=npos hx := by
  have same (i : I) : 0 < hx.eigenvalues i + t ↔ 0 < hx.eigenvalues i := by
    rcases lt_abs.mp (gap i) with h | h <;> rcases abs_le.mp radius with ⟨l, r⟩ <;>
      constructor <;> intro v <;> linarith
  exact (npos_shift hx t).trans (Fintype.card_congr (Equiv.subtypeEquivRight same))

/-- Near the block direct sum of a particular batch, the positive inertia
equals the sum over those actual sites. The colors within a batch may differ. -/
theorem npos_near_color_blocks {J : Type*} [Fintype J] [DecidableEq J]
    {B : J → Matrix I I ℂ} (hb : ∀ j, (B j).IsHermitian)
    {E : Matrix (I × J) (I × J) ℂ} (he : E.IsHermitian) {e : ℝ}
    (close : ‖E - blockDiagonal B‖ ≤ e) (gap : ∀ j i, e < |(hb j).eigenvalues i|) :
    npos he=∑ j,npos (hb j) := by
  have pos := (norm_nonneg _).trans close
  have count (s : ℝ) (hs : |s|≤e) :
      npos (shift_hermitian (blocks_hermitian hb) s)=∑ j,npos (hb j) := by
    have rewrite_count {A D : Matrix (I×J) (I×J) ℂ} (eq : A=D)
        (ha : A.IsHermitian) (hd : D.IsHermitian) : npos ha=npos hd := by subst D; rfl
    rw [rewrite_count (shifted_blocks B s) _ (blocks_hermitian (fun j => shift_hermitian (hb j) s)),
      npos_blocks (fun j => shift_hermitian (hb j) s)]
    exact sum_congr rfl (fun j _ => npos_shift_in_gap (hb j) hs (gap j))
  obtain ⟨low,high⟩ := norm_sandwich (blocks_hermitian hb) he close
  have hl := npos_monotone (shift_hermitian (blocks_hermitian hb) (-e)) he low
  have hr := npos_monotone he (shift_hermitian (blocks_hermitian hb) e) high
  rw [count (-e) (by rw [abs_neg,abs_of_nonneg pos])] at hl
  rw [count e (by rw [abs_of_nonneg pos])] at hr
  exact le_antisymm hr hl

/-- Exact common-shift count after the two Schur eliminations. In particular
the site reference blocks may have positive eigenvalues and singular updates. -/
theorem schur_site_balance {Comp Win Aux Site : Type*}
    [Fintype Comp] [Fintype Win] [Fintype Aux] [Fintype Site]
    [DecidableEq Comp] [DecidableEq Win] [DecidableEq Aux] [DecidableEq Site]
    {X : Matrix I I ℂ} {W : Matrix Comp Comp ℂ} {E : Matrix Win Win ℂ}
    {base updated : Site → Matrix Aux Aux ℂ}
    (hx : X.IsHermitian) (hw : W.IsHermitian) (he : E.IsHermitian)
    (baseH : ∀ i, (base i).IsHermitian) (newH : ∀ i, (updated i).IsHermitian)
    (elim : Congruent (direct X (blockDiagonal base))
        (direct (direct W E) (blockDiagonal updated))) :
    (npos hx:ℤ)=npos hw+npos he+∑ i,((npos (newH i):ℤ)-npos (baseH i)) := by
  have eq := npos_congruent (direct_hermitian hx (blocks_hermitian baseH))
    (direct_hermitian (direct_hermitian hw he) (blocks_hermitian newH)) elim
  rw [npos_direct hx (blocks_hermitian baseH),
    npos_direct (direct_hermitian hw he) (blocks_hermitian newH),npos_direct hw he,
    npos_blocks baseH,npos_blocks newH] at eq
  have ieq := congrArg (fun n : ℕ => (n:ℤ)) eq
  simp only [Nat.cast_add,Nat.cast_sum] at ieq
  rw [sum_sub_distrib]
  omega

/-- A perturbation of the window block controls the true positive count
at the common shift after subtracting the actual signed site increments. -/
theorem window_sandwich {Win : Type*} [Fintype Win] [DecidableEq Win]
    {B E : Matrix Win Win ℂ} (hb : B.IsHermitian) (he : E.IsHermitian)
    {b : ℝ} (close : ‖E - B‖ ≤ b) (w c : ℤ) {actual : ℤ}
    (balance : actual = w + npos he + c) :
    w+(npos (shift_hermitian hb (-b)):ℤ)+c ≤ actual ∧
      actual ≤ w+(npos (shift_hermitian hb b):ℤ)+c := by
  obtain ⟨l,r⟩ := norm_sandwich hb he close
  have lower := npos_monotone (shift_hermitian hb (-b)) he l
  have upper := npos_monotone he (shift_hermitian hb b) r
  omega

/-- The full common-shift comparison after eliminating the off-window
and auxiliary blocks of a batch of noncommuting color changes. -/
theorem colored_schur_step {Comp Win Aux Site : Type*}
    [Fintype Comp] [Fintype Win] [Fintype Aux] [Fintype Site]
    [DecidableEq Comp] [DecidableEq Win] [DecidableEq Aux] [DecidableEq Site]
    {X : Matrix I I ℂ} {W : Matrix Comp Comp ℂ} {E B : Matrix Win Win ℂ}
    {G : Matrix (Aux × Site) (Aux × Site) ℂ} {base updated : Site → Matrix Aux Aux ℂ}
    (hx : X.IsHermitian) (hw : W.IsHermitian) (he : E.IsHermitian) (hb : B.IsHermitian)
    (hg : G.IsHermitian) (baseH : ∀ i, (base i).IsHermitian)
    (newH : ∀ i, (updated i).IsHermitian) {b e : ℝ}
    (window : ‖E - B‖ ≤ b) (aux : ‖G - blockDiagonal updated‖ ≤ e)
    (gaps : ∀ j i, e < |(newH j).eigenvalues i|)
    (elim : Congruent (direct X (blockDiagonal base)) (direct (direct W E) G)) :
    let c := ∑ i,((npos (newH i):ℤ)-npos (baseH i))
    (npos hw:ℤ)+npos (shift_hermitian hb (-b))+c ≤ npos hx ∧
      (npos hx:ℤ) ≤ npos hw+npos (shift_hermitian hb b)+c := by
  obtain count := npos_congruent (direct_hermitian hx (blocks_hermitian baseH))
    (direct_hermitian (direct_hermitian hw he) hg) elim
  rw [npos_direct hx (blocks_hermitian baseH),npos_direct (direct_hermitian hw he) hg,
    npos_direct hw he,npos_blocks baseH,npos_near_color_blocks newH hg aux gaps] at count
  have ic := congrArg (fun n : ℕ => (n:ℤ)) count
  simp only [Nat.cast_add,Nat.cast_sum] at ic
  apply window_sandwich hb he window
  rw [sum_sub_distrib]
  omega

/-- The auxiliary pivot after eliminating the spectral complement. -/
@[expose] def auxiliarySchur {C K : Type*} [Fintype C] [DecidableEq C]
    (W : Matrix C C ℂ) (G : Matrix C K ℂ) (T : Matrix K K ℂ) :=
  T-Gᴴ*W⁻¹*G

/-- Two eliminations of the actual same three-block matrix. This supplies
the congruence required by the one-step barrier directly from the matrices. -/
theorem two_schur_eliminations {C V K : Type*}
    [Fintype C] [Fintype V] [Fintype K] [DecidableEq C] [DecidableEq V] [DecidableEq K]
    (W : Matrix C C ℂ) (B : Matrix V V ℂ) (T : Matrix K K ℂ)
    (G : Matrix C K ℂ) (F : Matrix V K ℂ) [Invertible W] [Invertible T]
    [Invertible (auxiliarySchur W G T)] (hw : W.IsHermitian) (ht : T.IsHermitian) :
    let Y := stack G F
    let R := auxiliarySchur W G T
    let E := B-F*R⁻¹*Fᴴ
    Congruent (direct (direct W B-Y*T⁻¹*Yᴴ) T) (direct (direct W E) R) := by
  let Y := stack G F
  let Q := join (0:Matrix C V ℂ) G
  let R := auxiliarySchur W G T
  let E := B-F*R⁻¹*Fᴴ
  let border := fromBlocks W Q Qᴴ (fromBlocks B F Fᴴ T)
  have single := schur_right (direct W B) Y T ht
  have reindex : Congruent (fromBlocks (direct W B) Y Yᴴ T) border := by
    apply (congruent_reindex _ (Equiv.sumAssoc C V K)).trans
    convert Congruent.refl border using 1
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> first
      | rfl
      | exact (map_zero (starRingEnd ℂ)).symm
  have middle : fromBlocks B F Fᴴ T-Qᴴ*W⁻¹*Q=fromBlocks B F Fᴴ R := by
    rw [Matrix.mul_assoc,show W⁻¹*Q=join 0 (W⁻¹*G) by simp [Q,mul_join],
      show Q=join (0:Matrix C V ℂ) G by rfl,adjoint_join_mul_join]
    simp only [conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul]
    ext i j
    cases i <;> cases j <;> simp [R,auxiliarySchur,Matrix.mul_assoc]
  have w := schur_left W Q (fromBlocks B F Fᴴ T) hw
  rw [middle] at w
  have hr : R.IsHermitian := schur_left_hermitian W G T hw ht
  have rest := (Congruent.refl W).direct (schur_right B F R hr)
  have assoc : Congruent (direct (direct W E) R) (direct W (direct E R)) := by
    apply (congruent_reindex _ (Equiv.sumAssoc C V K)).trans
    convert Congruent.refl (direct W (direct E R)) using 1
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl
  exact single.trans (reindex.trans (w.symm.trans (rest.symm.trans assoc.symm)))

/-- Shifts in the unitary spectral chart shift both diagonal blocks. -/
theorem shifted_direct {C V : Type*} [DecidableEq C] [DecidableEq V]
    (W : Matrix C C ℂ) (B : Matrix V V ℂ) (s : ℝ) :
    shift (direct W B) s=direct (shift W s) (shift B s) := by
  ext i j
  cases i <;> cases j <;> simp [shift,direct,Matrix.one_apply]

theorem npos_spectral_shift {C V : Type*} [Fintype C] [Fintype V]
    [DecidableEq C] [DecidableEq V] {W : Matrix C C ℂ} {B : Matrix V V ℂ}
    (hw : W.IsHermitian) (hb : B.IsHermitian) {s e : ℝ}
    (bound : |s| ≤ e) (gap : ∀ i, e < |hw.eigenvalues i|) :
    npos (shift_hermitian (direct_hermitian hw hb) s)=npos hw+npos (shift_hermitian hb s) := by
  have count {X Y : Matrix (C⊕V) (C⊕V) ℂ} (eq : X=Y) (hx : X.IsHermitian)
      (hy : Y.IsHermitian) : npos hx=npos hy := by subst Y; rfl
  rw [count (shifted_direct W B s) _ (direct_hermitian (shift_hermitian hw s)
      (shift_hermitian hb s)),
    npos_direct (shift_hermitian hw s) (shift_hermitian hb s),npos_shift_in_gap hw bound gap]

/-- Applying the same unitary to both endpoints transports the common
spectral shift exactly. The two index types may be different. -/
theorem unitary_chart_shift {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (U : Matrix I J ℂ) (left : U * Uᴴ = 1)
    (right : Uᴴ * U = 1) (t : ℝ) :
    Congruent (shift A t) (shift (Uᴴ*A*U) t) := by
  refine ⟨U,Uᴴ,left,right,?_⟩
  simp [shift,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,right]

/-- A single batch with an explicit update matrix, true Schur auxiliary,
window-complement gap, genuine shifted pre-update inertia, and a correction
for the actual multiplicities in a heterogeneous auxiliary block. -/
theorem actual_colored_batch {C V Aux Site : Type*}
    [Fintype C] [Fintype V] [Fintype Aux] [Fintype Site]
    [DecidableEq C] [DecidableEq V] [DecidableEq Aux] [DecidableEq Site]
    (W : Matrix C C ℂ) (B : Matrix V V ℂ) (base updated : Site → Matrix Aux Aux ℂ)
    (G : Matrix C (Aux × Site) ℂ) (F : Matrix V (Aux × Site) ℂ)
    [Invertible W] [Invertible (blockDiagonal base)]
    [Invertible (auxiliarySchur W G (blockDiagonal base))]
    (hw : W.IsHermitian) (hb : B.IsHermitian)
    (baseH : ∀ i, (base i).IsHermitian) (newH : ∀ i, (updated i).IsHermitian) {b e : ℝ}
    (window : ‖F * (auxiliarySchur W G (blockDiagonal base))⁻¹ * Fᴴ‖ ≤ b)
    (aux : ‖auxiliarySchur W G (blockDiagonal base) - blockDiagonal updated‖ ≤ e)
    (gaps : ∀ j i, e < |(newH j).eigenvalues i|) (outside : ∀ i, b < |hw.eigenvalues i|) :
    let hNew := schur_right_hermitian (direct W B) (stack G F) (blockDiagonal base)
      (direct_hermitian hw hb) (blocks_hermitian baseH)
    let cost := ∑ i,((npos (newH i):ℤ)-npos (baseH i))
    (npos (shift_hermitian (direct_hermitian hw hb) (-b)):ℤ)+cost ≤ npos hNew ∧
      (npos hNew:ℤ) ≤ npos (shift_hermitian (direct_hermitian hw hb) b)+cost := by
  let T := blockDiagonal base
  let R := auxiliarySchur W G T
  let Y := stack G F
  have ht : T.IsHermitian := blocks_hermitian baseH
  have hr : R.IsHermitian := schur_left_hermitian W G T hw ht
  have he := schur_right_hermitian B F R hb hr
  have hx := schur_right_hermitian (direct W B) Y T (direct_hermitian hw hb) ht
  have close : ‖B-F*R⁻¹*Fᴴ-B‖≤b := by
    rw [show B-F*R⁻¹*Fᴴ-B= -(F*R⁻¹*Fᴴ) by abel,norm_neg]
    exact window
  have h := colored_schur_step hx hw he hb hr baseH newH close aux gaps
    (two_schur_eliminations W B T G F hw ht)
  have nonneg := (norm_nonneg _).trans window
  rw [npos_spectral_shift hw hb (by rw [abs_neg,abs_of_nonneg nonneg] : |-b|≤b) outside,
    npos_spectral_shift hw hb (by rw [abs_of_nonneg nonneg] : |b|≤b) outside]
  simpa only [Nat.cast_add] using h

/-- Assembly of the complete-exposure count on two explicit grids of
spacing 2b. All matrix hypotheses concern one common shift before absorption. -/
theorem finite_color_revelation {Site Color : Type*} [Fintype Site] [Fintype Color]
    [DecidableEq Color] (A : ℕ → ℝ → Matrix I I ℂ) (herm : ∀ j s, (A j s).IsHermitian)
    (J : ℕ) (b s : ℝ) (hb : 0 ≤ b) (batch : Site → ℕ) (label : Site → Color)
    (correction : Color → ℤ) (complete : ∀ i, batch i < J) (initial : ℕ)
    (slope : ∀ j < J, UnitSlopeOn (Set.Icc (s - 2 * b * J) (s + 2 * b * J)) (A j))
    (start : ∀ t ∈ Set.Icc (s - 2 * b * J) (s + 2 * b * J), npos (herm 0 t) = initial)
    (step : ∀ j < J, ∀ t : ℝ,
      (t=s+2*b*((J:ℝ)-(j+1)) ∨ t=s-2*b*((J:ℝ)-(j+1))) →
      let c := ∑ i∈univ.filter (fun i => batch i=j),correction (label i)
      (npos (shift_hermitian (herm j t) (-b)):ℤ)+c ≤ npos (herm (j+1) t) ∧
      (npos (herm (j+1) t):ℤ) ≤ npos (shift_hermitian (herm j t) b)+c) :
    (npos (herm J s):ℤ)=initial+∑ l, ((univ.filter (fun i => label i=l)).card:ℤ)*correction l := by
  let L (j : ℕ) := s+2*b*((J:ℝ)-j)
  let U (j : ℕ) := s-2*b*((J:ℝ)-j)
  let c (j : ℕ) := ∑ i∈univ.filter (fun i => batch i=j),correction (label i)
  have inside (j : ℕ) (hj : j≤J) : L j ∈ Set.Icc (s-2*b*J) (s+2*b*J) ∧
      U j ∈ Set.Icc (s-2*b*J) (s+2*b*J) := by
    have hreal : (j:ℝ)≤J := by exact_mod_cast hj
    have l := mul_nonneg (by linarith : 0≤2*b) (sub_nonneg.mpr hreal)
    have r := mul_nonneg (by linarith : 0≤2*b) (Nat.cast_nonneg (α:=ℝ) j)
    dsimp [L,U,Set.mem_Icc]
    constructor <;> constructor <;> nlinarith
  have between (j : ℕ) (_ : j<J) : L (j+1)+b≤L j ∧ U j+b≤U (j+1) := by
    dsimp [L,U]
    push_cast
    constructor <;> nlinarith
  have ltJ : L J=s := by simp [L]
  have utJ : U J=s := by simp [U]
  have result := hermitian_barriers _ A herm L U c b J hb slope inside between
    (fun j hj => (step j hj _ (Or.inl (by simp [L]))).1)
    (fun j hj => (step j hj _ (Or.inr (by simp [U]))).2)
    ((start _ (inside 0 (Nat.zero_le _)).1).trans (start _ (inside 0 (Nat.zero_le _)).2).symm)
    (ltJ.trans utJ.symm)
  rw [ltJ,start _ (inside 0 (Nat.zero_le _)).1] at result
  rw [←realized_color_counts J batch label correction complete]
  exact result

/-- Strict positive counts at two real shifts exclude every eigenvalue in
the half-open interval (l,r]. The endpoint convention is exact. -/
theorem equal_inertia_gap {A : Matrix I I ℂ} (ha : A.IsHermitian)
    {l r : ℝ} (lr : l ≤ r)
    (same : npos (shift_hermitian ha (-l)) = npos (shift_hermitian ha (-r))) :
    ∀ i, ¬(l<ha.eigenvalues i ∧ ha.eigenvalues i≤r) := by
  rw [npos_shift ha (-l), npos_shift ha (-r)] at same
  let emb : {i // 0<ha.eigenvalues i+-r} → {i // 0<ha.eigenvalues i+-l} :=
    fun i => ⟨i.val,by linarith [i.property]⟩
  have inj : Function.Injective emb := by
    intro x y eq
    exact Subtype.ext (congrArg (fun t : {i // 0<ha.eigenvalues i+-l} => t.val) eq)
  have onto := ((Fintype.bijective_iff_injective_and_card emb).mpr ⟨inj,same.symm⟩).2
  intro i h
  obtain ⟨j,hj⟩ := onto ⟨i,by linarith [h.1]⟩
  have eq : j.val=i := congrArg Subtype.val hj
  have pos := j.property
  rw [eq] at pos
  linarith [h.2]

/-- The actual real spectrum, including multiplicities in the preceding
inertia comparison, avoids the entire half-open gap. -/
theorem equal_inertia_spectrum_gap {A : Matrix I I ℂ} (ha : A.IsHermitian)
    {l r : ℝ} (lr : l ≤ r)
    (same : npos (shift_hermitian ha (-l)) = npos (shift_hermitian ha (-r))) :
    Disjoint (spectrum ℝ A) (Set.Ioc l r) := by
  rw [Set.disjoint_left,ha.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩ hit
  exact equal_inertia_gap ha lr same i hit

/-- Two exact barrier formulas with the same realized correction exclude
all spurious eigenvalues of the final, fully exposed pencil in the gap. -/
theorem two_color_formulas_gap {A : Matrix I I ℂ} (ha : A.IsHermitian)
    {l r : ℝ} (lr : l ≤ r) (value : ℤ)
    (left : (npos (shift_hermitian ha (-l)) : ℤ) = value)
    (right : (npos (shift_hermitian ha (-r)) : ℤ) = value) :
    Disjoint (spectrum ℝ A) (Set.Ioc l r) :=
  equal_inertia_spectrum_gap ha lr (by omega)

private def mean {E : Type*} [Fintype E] (p : E → ℝ) (a : E → ℤ) : ℝ :=
  ∑ i,p i*(a i:ℝ)

private def mixture {E : Type*} (t : ℝ) (p q : E → ℝ) (i : E) : ℝ :=
  (1-t)*p i+t*q i

private theorem mean_mixture {E : Type*} [Fintype E]
    (p q : E → ℝ) (a : E → ℤ) (t : ℝ) :
    mean (mixture t p q) a = (1-t)*mean p a+t*mean q a := by
  simp only [mean,mixture,add_mul,mul_assoc,sum_add_distrib,←mul_sum]

private theorem mixture_near {E : Type*} [Fintype E] (p q : E → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    {t e : ℝ} (ht : 0 < t) (ht1 : t < 1) (hte : t < e) :
    (∑ i, mixture t p q i=1) ∧ (∀ i, 0<mixture t p q i) ∧ (∀ i, |mixture t p q i-p i|<e) := by
  have ub (a : E → ℝ) (ha : ∀ i, 0≤a i) (sum : ∑ i,a i=1) (i : E) : a i≤1 := by
    rw [←sum]
    exact single_le_sum (fun j _ => ha j) (mem_univ i)
  refine ⟨?_,?_,?_⟩
  · simp [mixture,sum_add_distrib,←mul_sum,sp,sq]
  · intro i
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) (hp i)) (mul_nonneg ht.le (hq i))
  · intro i
    have hq1 := ub q hq sq i
    have hp1 := ub p (fun j => (hp j).le) sp i
    have ab : |q i-p i|≤1 := abs_le.mpr ⟨by linarith [hq i],by linarith [hp i]⟩
    rw [show mixture t p q i-p i=t*(q i-p i) by unfold mixture; ring,abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le ab).trans_lt hte

/-- On a product of finite probability simplices, agreement of two affine
count laws on an open neighborhood of positive weights forces agreement at
every pair of weights, including boundary weights and empirical frequencies. -/
theorem local_laws_global {E F : Type*} [Fintype E] [Fintype F]
    (p : E → ℝ) (q : F → ℝ) (a : E → ℤ) (b : F → ℤ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (mp : ∑ i, p i = 1) (mq : ∑ i, q i = 1) {e : ℝ} (he : 0 < e)
    (localEq : ∀ (x : E → ℝ) (y : F → ℝ), (∑ i, x i) = 1 → (∑ i, y i) = 1 →
      (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, |x i - p i| < e) → (∀ i, |y i - q i| < e) →
      (∑ i, x i * (a i : ℝ)) + (∑ i, y i * (b i : ℝ)) = 0)
    (x : E → ℝ) (y : F → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1) :
    (∑ i,x i*(a i:ℝ))+(∑ i,y i*(b i:ℝ))=0 := by
  let t := min (1/2:ℝ) (e/2)
  have tpos : 0<t := lt_min (by norm_num) (by linarith)
  have tl : t<1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have te : t<e := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have original : mean p a+mean q b=0 := localEq p q mp mq hp hq
    (fun _ => by simpa using he) (fun _ => by simpa using he)
  obtain ⟨mx,px,nx⟩ := mixture_near p x hp hx mp sx tpos tl te
  obtain ⟨my,py,ny⟩ := mixture_near q y hq hy mq sy tpos tl te
  have atmix : mean (mixture t p x) a + mean (mixture t q y) b=0 :=
    localEq _ _ mx my px py nx ny
  rw [mean_mixture,mean_mixture] at atmix
  have total : t*(mean x a+mean y b)=0 := by
    nlinarith only [atmix,congrArg (fun z : ℝ => (1-t)*z) original]
  exact (mul_eq_zero.mp total).resolve_left tpos.ne'

/-- The singular-mean bridge at actual integer multiplicities. Agreement
of the two endpoint formulas on nearby probabilities is used only in
'localEq'. No division is retained in the conclusion. -/
theorem local_laws_integer {E F : Type*} [Fintype E] [Fintype F]
    (p : E → ℝ) (q : F → ℝ) (a : E → ℤ) (b : F → ℤ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (mp : ∑ i, p i = 1) (mq : ∑ i, q i = 1) {e : ℝ} (he : 0 < e)
    (localEq : ∀ (x : E → ℝ) (y : F → ℝ), (∑ i, x i) = 1 → (∑ i, y i) = 1 →
      (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, |x i - p i| < e) → (∀ i, |y i - q i| < e) →
      (∑ i, x i * (a i : ℝ)) + (∑ i, y i * (b i : ℝ)) = 0)
    (w : E → ℕ) (z : F → ℕ) {n : ℕ} (hn : 0 < n)
    (sw : ∑ i, w i = n) (sz : ∑ i, z i = n) :
    (∑ i,(w i:ℤ)*a i)+(∑ i,(z i:ℤ)*b i)=0 := by
  have nn : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have wm : ∑ i,(w i:ℝ)/n=1 := by rw [←sum_div,←Nat.cast_sum,sw,div_self nn]
  have zm : ∑ i,(z i:ℝ)/n=1 := by rw [←sum_div,←Nat.cast_sum,sz,div_self nn]
  have result := local_laws_global p q a b hp hq mp mq he localEq
    (fun i => (w i:ℝ)/n) (fun i => (z i:ℝ)/n) (fun _ => by positivity)
    (fun _ => by positivity) wm zm
  simp only [div_mul_eq_mul_div,←sum_div,←add_div,div_eq_zero_iff] at result
  exact_mod_cast result.resolve_right nn

/-- Combine the local affine identity with two independently regular
spectral shifts, even if the operator-valued mean was singular between them. -/
theorem empirical_spectrum_gap {E F : Type*} [Fintype E] [Fintype F]
    {A : Matrix I I ℂ} (ha : A.IsHermitian) {l r : ℝ} (lr : l ≤ r)
    (p : E → ℝ) (q : F → ℝ) (a₁ a₂ : E → ℤ) (b₁ b₂ : F → ℤ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (mp : ∑ i, p i = 1) (mq : ∑ i, q i = 1)
    {e : ℝ} (he : 0 < e)
    (localEq : ∀ (x : E → ℝ) (y : F → ℝ), (∑ i, x i) = 1 → (∑ i, y i) = 1 →
      (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, |x i - p i| < e) → (∀ i, |y i - q i| < e) →
      (∑ i, x i * ((a₁ i - a₂ i : ℤ) : ℝ)) + (∑ i, y i * ((b₁ i - b₂ i : ℤ) : ℝ)) = 0)
    (w : E → ℕ) (z : F → ℕ) {n : ℕ} (hn : 0 < n) (sw : ∑ i, w i = n) (sz : ∑ i, z i = n)
    (left : (npos (shift_hermitian ha (-l)) : ℤ) =
      (∑ i, (w i : ℤ) * a₁ i) + (∑ i, (z i : ℤ) * b₁ i))
    (right : (npos (shift_hermitian ha (-r)) : ℤ) =
      (∑ i, (w i : ℤ) * a₂ i) + (∑ i, (z i : ℤ) * b₂ i)) :
    Disjoint (spectrum ℝ A) (Set.Ioc l r) := by
  have same := local_laws_integer p q (fun i => a₁ i-a₂ i) (fun i => b₁ i-b₂ i)
    hp hq mp mq he localEq w z hn sw sz
  simp only [mul_sub,sum_sub_distrib] at same
  apply equal_inertia_spectrum_gap ha lr
  omega

/-- The union of geometric single-site exposure tails has the advertised
polynomial scale after a logarithmic number of batches. -/
theorem geometric_exposure {n theta B : ℝ} (hn : 0 < n) (hθ : theta ≤ 1) (J : ℕ)
    (budget : (B + 4) * Real.log n ≤ (J : ℝ) * theta) :
    n*(1-theta)^J ≤ n^(-(B+3)) := by
  have step : 1-theta ≤ Real.exp (-theta) := by linarith [Real.add_one_le_exp (-theta)]
  have powers := pow_le_pow_left₀ (sub_nonneg.mpr hθ) step J
  rw [←Real.exp_nat_mul] at powers
  have order := Real.exp_le_exp.mpr (show (J:ℝ)*(-theta)≤-(B+4)*Real.log n by linarith)
  calc
    _ ≤ n*Real.exp (-(B+4)*Real.log n) := mul_le_mul_of_nonneg_left (powers.trans order) hn.le
    _ = n^(-(B+3)) := by
      rw [Real.rpow_def_of_pos hn]
      conv_lhs => lhs; rw [←Real.exp_log hn]
      rw [←Real.exp_add]
      congr 1
      ring

/-- Ceiling the batch count changes the total excursion by at most one
additional batch of radius 2b. -/
theorem grid_excursion {L theta C eps : ℝ} (hL : 0 ≤ L) (ht : 0 < theta)
    (hC : 0 ≤ C) (he : 0 ≤ eps) :
    2*(C*eps*theta)*(⌈L/theta⌉₊:ℝ) ≤ 2*C*eps*(L+theta) := by
  have count := (Nat.ceil_lt_add_one (div_nonneg hL ht.le)).le
  have time := mul_le_mul_of_nonneg_right count ht.le
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at time
  have scale := mul_le_mul_of_nonneg_left time (show 0≤2*C*eps by positivity)
  nlinarith only [scale]

/-- Probability assembly on any common probability space: neither the two
grids nor good events from different exposure stages must be independent. -/
theorem batch_failure_bound {Ω Stage Site : Type*} [MeasurableSpace Ω]
    [Fintype Stage] [Fintype Site] (μ : MeasureTheory.Measure Ω)
    (stage : Stage → Set Ω) (unseen : Site → Set Ω) (conclusion : Ω → Prop)
    (deterministic : ∀ ω, (∀ j, ω ∉ stage j) → (∀ i, ω ∉ unseen i) → conclusion ω) :
    μ {ω | ¬conclusion ω} ≤ (∑ j, μ (stage j)) + ∑ i, μ (unseen i) := by
  classical
  have subset : {ω | ¬conclusion ω} ⊆ (⋃ j, stage j) ∪ ⋃ i, unseen i := by
    intro ω bad
    by_contra h
    have parts := not_or.mp h
    exact bad (deterministic ω (fun j hj => parts.1 (Set.mem_iUnion.mpr ⟨j,hj⟩))
      (fun i hi => parts.2 (Set.mem_iUnion.mpr ⟨i,hi⟩)))
  calc
    _ ≤ μ ((⋃ j,stage j) ∪ ⋃ i,unseen i) := MeasureTheory.measure_mono subset
    _ ≤ μ (⋃ j,stage j)+μ (⋃ i,unseen i) := MeasureTheory.measure_union_le _ _
    _ ≤ _ := by
      apply add_le_add
      · simpa only [tsum_fintype] using (MeasureTheory.measure_iUnion_le (μ:=μ) stage)
      · simpa only [tsum_fintype] using (MeasureTheory.measure_iUnion_le (μ:=μ) unseen)

open Filter MeasureTheory in
/-- Summable failure bounds give an almost-sure eventual regular-gap law on
a shared probability space. No independence in matrix size is assumed. -/
theorem eventual_gap_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (holds : ℕ → Ω → Prop) (err : ℕ → ENNReal)
    (bound : ∀ n, μ {ω | ¬holds n ω} ≤ err n) (finite : (∑' n, err n) ≠ ⊤) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, holds n ω := by
  classical
  have hsum : (∑' n,μ {ω | ¬holds n ω})≠⊤ := ne_top_of_le_ne_top finite (tsum_le_tsum bound)
  simpa only [Set.mem_ofPred_eq,not_not] using
    (ae_eventually_notMem (s:=fun n => {ω | ¬holds n ω}) hsum)

end RandomColorBarrier

end

end Papers.fourier_ten_percent
