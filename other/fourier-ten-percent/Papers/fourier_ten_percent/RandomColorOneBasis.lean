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

public import Papers.fourier_ten_percent.RandomColorOpenPath
public import Papers.fourier_ten_percent.RandomHermitianGap
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! The complete finite one-basis model. Matrix-valued color functions are
represented by their sampled block diagonals, including their actual operator norm,
positive inertia and exact probability of missing a given color. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomColorOneBasis
open Matrix Finset RandomHermitianBorder RandomColorOpenPath
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {D I Ω : Type*} [Fintype D] [Fintype I] [Fintype Ω] [DecidableEq D] [DecidableEq I]

/-- Represent a color-indexed matrix family by its sampled block diagonal matrix. -/
@[expose] def representation (σ : I → Ω) : (Ω → Matrix D D ℂ) →⋆ₐ[ℂ] Matrix (D × I) (D × I) ℂ where
  toFun X := blockDiagonal (fun i => X (σ i))
  map_one' := blockDiagonal_one
  map_mul' X Y := blockDiagonal_mul _ _
  map_zero' := blockDiagonal_zero
  map_add' X Y := blockDiagonal_add _ _
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change blockDiagonal (fun _ : I => z • (1:Matrix D D ℂ)) = _
    simp [← Pi.smul_def,blockDiagonal_smul,←Pi.one_def]
  map_star' X := (blockDiagonal_conjTranspose _).symm

omit [Fintype Ω] in
theorem faithful_of_surjective (σ : I → Ω) (surj : Function.Surjective σ) :
    Function.Injective (representation (D:=D) σ) := by
  intro X Y eq
  funext c a b
  obtain ⟨i,rfl⟩ := surj c
  have entry := congrFun (congrFun eq (a,i)) (b,i)
  simpa [representation] using entry

/-- Every sampled color function has exactly its free finite-algebra norm
as soon as every positive-weight color appears. This holds simultaneously for
all matrix-valued color functions. -/
theorem norm_all_values (σ : I → Ω) (surj : Function.Surjective σ) (X : Ω → Matrix D D ℂ) :
    ‖representation σ X‖=‖X‖ := by
  exact NonUnitalStarAlgHom.norm_map (representation (D:=D) σ) (faithful_of_surjective σ surj) X

omit [Fintype D] [Fintype I] [DecidableEq D] in
theorem block_hermitian {A : I → Matrix D D ℂ} (h : ∀ i, (A i).IsHermitian) :
    (blockDiagonal A).IsHermitian := by
  unfold IsHermitian
  rw [blockDiagonal_conjTranspose]
  exact congrArg blockDiagonal (funext (fun i => (h i).eq))

omit [Fintype Ω] in
/-- The sample trace of an amplified color function is its empirical site average
after normalization by the block and site dimensions. -/
theorem sampled_trace (σ : I → Ω) (X : Ω → Matrix D D ℂ) :
    Matrix.trace (representation σ X)=∑ i, Matrix.trace (X (σ i)) := by
  change Matrix.trace (blockDiagonal (fun i:I => X (σ i))) = _
  exact Matrix.trace_blockDiagonal (fun i:I => X (σ i))

theorem unitary_basis_norm (σ : I → Ω) (surj : Function.Surjective σ)
    (U : unitary (Matrix (D × I) (D × I) ℂ)) (X : Ω → Matrix D D ℂ) :
    ‖(U:Matrix (D×I) (D×I) ℂ)*representation σ X*(U:Matrix (D×I) (D×I) ℂ)ᴴ‖=‖X‖ := by
  change ‖(U:Matrix (D×I) (D×I) ℂ)*representation σ X*star (U:Matrix (D×I) (D×I) ℂ)‖=_
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem U.2),CStarRing.norm_coe_unitary_mul]
  exact norm_all_values σ surj X

theorem block_congruent {A B : I → Matrix D D ℂ} (h : ∀ i, Congruent (A i) (B i)) :
    Congruent (blockDiagonal A) (blockDiagonal B) := by
  choose U V uv vu eq using h
  refine ⟨blockDiagonal U,blockDiagonal V,?_,?_,?_⟩
  · rw [←blockDiagonal_mul]
    convert (blockDiagonal_one : blockDiagonal (1:I→Matrix D D ℂ)=1) using 1
    exact congrArg blockDiagonal (funext uv)
  · rw [←blockDiagonal_mul]
    convert (blockDiagonal_one : blockDiagonal (1:I→Matrix D D ℂ)=1) using 1
    exact congrArg blockDiagonal (funext vu)
  · rw [blockDiagonal_conjTranspose,←blockDiagonal_mul,←blockDiagonal_mul]
    exact congrArg blockDiagonal (funext eq)

theorem block_npos {A : I → Matrix D D ℂ} (h : ∀ i, (A i).IsHermitian) :
    npos (block_hermitian h)=∑ i,npos (h i) := by
  let d (v:D×I) := (h v.2).eigenvalues v.1
  have con := block_congruent (fun i => spectral_congruent (h i))
  have diag : blockDiagonal (fun i => realDiag (h i).eigenvalues)=realDiag d := by
    unfold realDiag
    rw [blockDiagonal_diagonal]
  rw [diag] at con
  rw [npos_of_diagonal _ d con]
  let e : PosLabels d ≃ ((i:I) × PosLabels (h i).eigenvalues) :=
    ⟨fun x => ⟨x.1.2,⟨x.1.1,x.2⟩⟩,fun y => ⟨(y.2.1,y.1),y.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans Fintype.card_sigma

open Classical in
theorem sampled_npos (σ : I → Ω) {X : Ω → Matrix D D ℂ} (h : ∀ c, (X c).IsHermitian) :
    npos (block_hermitian (fun i => h (σ i))) =
      ∑ c, (univ.filter (σ · = c)).card*npos (h c) := by
  rw [block_npos]
  simpa [sum_const] using (univ.sum_fiberwise' σ (fun c => npos (h c))).symm

open Classical in
/-- Exact mass that a color is absent, including independent heterogeneous sites. -/
theorem mass_missing (P : Law I Ω) (c : Ω) :
    ∑ σ∈univ.filter (fun σ:I→Ω => ∀ i,σ i≠c), mass P σ = ∏ i,(1-P.p i c) := by
  classical
  let a (i : I) (ω : Ω) : ℝ := if ω=c then 0 else P.p i ω
  have factor (i : I) : ∑ ω,a i ω=1-P.p i c := by
    have eq := Finset.sum_erase_add (univ:Finset Ω) (fun ω => P.p i ω) (mem_univ c)
    rw [P.total i] at eq
    have same : ∑ ω∈univ.erase c,a i ω=∑ ω∈univ.erase c,P.p i ω := by
      apply sum_congr rfl
      intro ω h
      simp [a,(mem_erase.mp h).1]
    rw [←Finset.sum_erase_add _ _ (mem_univ c),same]
    simp only [a,ite_eq_left rfl,add_zero]
    exact eq_sub_of_add_eq eq
  calc
    _ = ∑ σ:I→Ω,∏ i,a i (σ i) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro σ _
      split_ifs with h
      · exact prod_congr rfl (fun i _ => by simp [a,h i])
      · push Not at h
        obtain ⟨i,hi⟩ := h
        exact (prod_eq_zero (mem_univ i) (by simp [a,hi])).symm
    _ = ∏ i,∑ ω,a i ω := by
      simpa using (prod_univ_sum (fun _:I => (univ:Finset Ω)) a).symm
    _ = _ := prod_congr rfl (fun i _ => factor i)

open Classical in
/-- A uniform finite bound on failure of the simultaneous norm conclusion. -/
theorem mass_nonsurjective (P : Law I Ω) :
    ∑ σ∈univ.filter (fun σ:I→Ω => ¬ Function.Surjective σ), mass P σ ≤
      ∑ c, ∏ i,(1-P.p i c) := by
  classical
  simp_rw [←mass_missing P,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro σ _
  by_cases h : Function.Surjective σ
  · simp only [h,not_true_eq_false,ite_false]
    exact sum_nonneg (fun c _ => by split_ifs <;> simp [mass_nonneg P σ])
  · rw [ite_eq_left h]
    simp only [Function.Surjective,not_forall,not_exists] at h
    obtain ⟨c,hc⟩ := h
    calc
      _ = (if ∀ i,σ i≠c then mass P σ else 0) := (ite_eq_left hc).symm
      _ ≤ _ := single_le_sum (f:=fun j:Ω => if ∀ i,σ i≠j then mass P σ else 0)
        (fun j _ => by split_ifs <;> simp [mass_nonneg P σ]) (mem_univ c)

open Classical in
theorem norm_failure_bound (P : Law I Ω) :
    ∑ σ∈univ.filter (fun σ:I→Ω => ∃ X:Ω→Matrix D D ℂ, ‖representation σ X‖≠‖X‖),mass P σ ≤
      ∑ c,∏ i,(1-P.p i c) := by
  classical
  apply le_trans _ (mass_nonsurjective P)
  apply sum_le_sum_of_subset_of_nonneg _ (fun σ _ _ => mass_nonneg P σ)
  intro σ hσ
  obtain ⟨X,hX⟩ := (mem_filter.mp hσ).2
  exact mem_filter.mpr ⟨mem_univ _,fun hs => hX (norm_all_values σ hs X)⟩

open Classical in
/-- If every site places at least α mass on each color, the probability that
any matrix-valued one-basis polynomial has a norm discrepancy is exponentially small. -/
theorem norm_failure_geometric (P : Law I Ω) {α : ℝ} (lb : ∀ i c, α ≤ P.p i c) :
    ∑ σ∈univ.filter (fun σ:I→Ω => ∃ X:Ω→Matrix D D ℂ, ‖representation σ X‖≠‖X‖),mass P σ ≤
      (Fintype.card Ω:ℝ)*(1-α)^Fintype.card I := by
  classical
  apply le_trans (norm_failure_bound P) _
  calc
    _ ≤ ∑ _c:Ω,∏ _i:I,(1-α) := by
      apply sum_le_sum
      intro c _
      apply prod_le_prod₀
      · intro i _
        apply sub_nonneg.mpr
        rw [←P.total i]
        exact single_le_sum (fun ω _ => P.nonneg i ω) (mem_univ c)
      · intro i _
        linarith [lb i c]
    _ = _ := by simp

open Classical in
/-- High-moment concentration for the empirical average of any centered
bounded observable, with nonidentical independent finite site laws. -/
theorem empirical_moment {I Ω : Type*} [Fintype I] [Nonempty I] [Fintype Ω]
    (P : Law I Ω) (f : I → Ω → ℝ) (center : ∀ i, ∑ ω, P.p i ω * f i ω = 0)
    (bound : ∀ i ω, |f i ω| ≤ 1) (r : ℕ) :
    (∑ σ:I→Ω,mass P σ*|(∑ i,f i (σ i))/(Fintype.card I:ℝ)|^(2*r)) ≤
      (r:ℝ)^(2*r)/(Fintype.card I:ℝ)^r := by
  classical
  let e : Unit×I ≃ I := Equiv.uniqueProd I Unit
  let P' : Law (Unit×I) Ω := ⟨fun x => P.p x.2,fun x => P.nonneg x.2,fun x => P.total x.2⟩
  let ψ : (I→Ω) ≃ (Unit×I→Ω) := e.symm.arrowCongr (Equiv.refl Ω)
  let n : ℝ := Fintype.card I
  have hn : 0<n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α:=I))
  let basis (_:Unit) := ()
  let letter (_:Unit) := f
  let c (_:Unit→I) : ℂ := (n⁻¹:ℝ)
  have entry (σ : I→Ω) : pathSum basis letter c (ψ σ) = (((∑ i,f i (σ i))/n:ℝ):ℂ) := by
    unfold pathSum
    have eq := (Equiv.funUnique Unit I).symm.sum_comp (fun g:Unit→I =>
      c g * (mono (fun a => letter a (g a)) (fun a => (basis a,g a)) (ψ σ):ℂ))
    rw [←eq]
    simp [c,mono,basis,letter,ψ,e,←Finset.mul_sum,div_eq_inv_mul]
  have mp (σ : I→Ω) : mass P' (ψ σ)=mass P σ := by
    simpa [mass,P',ψ,e] using e.prod_comp (fun i => P.p i (σ i))
  have estimate := absolute_moment P' basis letter (fun _ => center)
      (fun _ => bound) c (inv_nonneg.mpr hn.le)
    (fun g => by simp [c,Complex.norm_real,abs_of_nonneg hn.le]) r
  refine le_trans (le_of_eq ?transfer) (estimate.trans ?numeric)
  case transfer =>
    have eq := Fintype.sum_equiv ψ (fun σ:I→Ω => mass P σ*|(∑ i,f i (σ i))/n|^(2*r))
      (fun σ:Unit×I→Ω => mass P' σ*‖pathSum basis letter c σ‖^(2*r))
      (fun σ => by simp only [mp,entry,Complex.norm_real,Real.norm_eq_abs])
    refine eq.trans ?_
    exact Finset.sum_congr (by ext σ; simp) (fun _ _ => rfl)
  case numeric =>
    simp only [Fintype.card_unique,mul_one,Nat.cast_mul,Nat.cast_pow]
    change (r:ℝ)^(2*r)*n^r*n⁻¹^(2*r) ≤ (r:ℝ)^(2*r)/n^r
    have eq : n^r*n⁻¹^(2*r)=1/n^r := by
      rw [show 2*r=r+r by omega,pow_add,inv_pow,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hn.ne'),
        one_mul,one_div]
    rw [mul_assoc,eq]
    exact le_of_eq (by ring)

open Classical in
/-- The finite (2r)-moment gives arbitrary-power tails at any fixed positive
deviation for normalized empirical traces of centered color observables. -/
theorem empirical_tail {I Ω : Type*} [Fintype I] [Nonempty I] [Fintype Ω]
    (P : Law I Ω) (f : I → Ω → ℝ) (center : ∀ i, ∑ ω, P.p i ω * f i ω = 0)
    (bound : ∀ i ω, |f i ω| ≤ 1) (r : ℕ) {η : ℝ} (positive : 0 < η) :
    (∑ σ∈univ.filter (fun σ:I→Ω => η≤|(∑ i,f i (σ i))/(Fintype.card I:ℝ)|),mass P σ) ≤
      (r:ℝ)^(2*r)/(Fintype.card I:ℝ)^r/η^(2*r) := by
  classical
  let v (σ:I→Ω) := |(∑ i,f i (σ i))/(Fintype.card I:ℝ)|
  let bad := univ.filter (fun σ:I→Ω => η≤v σ)
  apply (le_div_iff₀ (pow_pos positive (2*r))).mpr
  change (∑ σ∈bad,mass P σ)*η^(2*r)≤_
  rw [sum_mul]
  calc
    _ ≤ ∑ σ∈bad,mass P σ*(v σ)^(2*r) := sum_le_sum (fun σ h => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ positive.le (mem_filter.mp h).2 _) (mass_nonneg P σ))
    _ ≤ ∑ σ:I→Ω,mass P σ*(v σ)^(2*r) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun σ _ _ => mul_nonneg (mass_nonneg P σ) (pow_nonneg (abs_nonneg _) _))
    _ ≤ _ := empirical_moment P f center bound r

open Classical in
/-- For every prescribed polynomial rate, the probability that a matrix-valued
function of the single color algebra has the wrong norm decays faster. The
representation acts simultaneously on all such functions. -/
theorem one_basis_strong_norm (P : ∀ n, Law (Fin n) Ω) {α : ℝ} (positive : 0 < α)
    (atMostOne : α ≤ 1) (lb : ∀ n i c, α ≤ (P n).p i c) (k : ℕ) :
    Filter.Tendsto (fun n:ℕ => (n:ℝ)^k *
      ∑ σ∈univ.filter (fun σ:Fin n→Ω => ∃ X:Ω→Matrix D D ℂ, ‖representation σ X‖≠‖X‖),
        mass (P n) σ) Filter.atTop (nhds 0) := by
  classical
  have geometric := tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (show |1-α|<1 by rw [abs_of_nonneg (sub_nonneg.mpr atMostOne)]; linarith)
  have bound : Filter.Tendsto (fun n:ℕ => (Fintype.card Ω:ℝ)*((n:ℝ)^k*(1-α)^n))
      Filter.atTop (nhds 0) := by
    simpa using geometric.const_mul (Fintype.card Ω:ℝ)
  apply squeeze_zero _ _ bound
  · intro n
    exact mul_nonneg (by positivity) (sum_nonneg (fun σ _ => mass_nonneg (P n) σ))
  · intro n
    have h := norm_failure_geometric (D:=D) (P n) (lb n)
    rw [Fintype.card_fin] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤(n:ℝ)^k)).trans_eq (by ring)

end RandomColorOneBasis

end

end Papers.fourier_ten_percent
