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

public import Papers.fourier_ten_percent.FourierMatrixConcentrationHistory
public import Papers.fourier_ten_percent.FourierProjectionPair
public import Papers.fourier_ten_percent.FourierBinaryBranch
public import Papers.fourier_ten_percent.RandomColorBarrier
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The identical-selector two-basis pencil on the finite common reveal-clock space. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarRevealPencil
open Matrix Finset RandomHermitianBorder RandomHermitianGap RandomColorBarrier
  FourierMatrixConcentrationHistory RandomDenseCompression
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ}

/-- The real value of a Boolean Bernoulli outcome. -/
@[expose] def atom (b : Bool) : ℝ := if b then 1 else 0

/-- At stage j, only clocks strictly before j have exposed their permanent bit. -/
@[expose] def values (τ : I → Fin (J + 1) × Bool) (e : ℝ → ℝ) (j : ℕ) (s : ℝ) (i : I) : ℝ :=
  (observed j (τ i)).elim (e s) atom

/-- Both bases use the same bit and the same effective value at every site. -/
@[expose] def pencil (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool) (e : ℝ → ℝ) (j : ℕ) (s : ℝ) :=
  let D := realDiag (values τ e j s)
  shift (D + Uᴴ * D * U) (-s)

omit [Fintype I] in
theorem diag_herm (f : I → ℝ) : (realDiag f).IsHermitian := by
  unfold IsHermitian realDiag
  simp [diagonal_conjTranspose]

theorem pencil_hermitian (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool)
    (e : ℝ → ℝ) (j : ℕ) (s : ℝ) : (pencil U τ e j s).IsHermitian :=
  shift_hermitian ((diag_herm _).add (isHermitian_conjTranspose_mul_mul _ (diag_herm _))) _

/-- The explicit spectral shift supplies unit slope even when some sites still
carry a nonconstant effective color. -/
theorem pencil_slope (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool)
    (e : ℝ → ℝ) (j : ℕ) {S : Set ℝ} (he : AntitoneOn e S) :
    UnitSlopeOn S (pencil U τ e j) := by
  intro u v hu hv huv
  let D (s : ℝ) := realDiag (values τ e j s)
  have pos : (D u-D v).PosSemidef := by
    unfold D realDiag
    rw [diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro i
    change 0 ≤ (values τ e j u i:ℂ) - (values τ e j v i:ℂ)
    rw [←Complex.ofReal_sub,Complex.zero_le_real,sub_nonneg]
    unfold values
    cases observed j (τ i) <;> simp [Option.elim, he hu hv huv]
  have pos' := pos.add (pos.conjTranspose_mul_mul_same U)
  convert pos' using 1
  unfold pencil shift
  change (D u+Uᴴ*D u*U+((-u:ℝ):ℂ) • 1) + ((u-v:ℝ):ℂ) • 1 -
    (D v+Uᴴ*D v*U+((-v:ℝ):ℂ) • 1) = _
  simp only [Complex.ofReal_neg, Complex.ofReal_sub, sub_smul, neg_smul,
      Matrix.mul_sub,Matrix.sub_mul]
  abel

/-- Effective initialization is a scalar matrix for every unitary second basis. -/
theorem initial_eq {U : Matrix I I ℂ} (hU : U ∈ unitary (Matrix I I ℂ))
    (τ : I → Fin (J + 1) × Bool) (e : ℝ → ℝ) (s : ℝ) :
    pencil U τ e 0 s = realDiag (fun _ : I => 2*e s-s) := by
  have D : realDiag (values τ e 0 s) = (e s:ℂ) • (1:Matrix I I ℂ) := by
    ext i k
    by_cases eq : i=k <;> simp [realDiag,values,observed, Option.elim, eq]
  have uu : Uᴴ*U=1 := Unitary.star_mul_self_of_mem hU
  simp only [pencil,D,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,uu,shift]
  ext i k
  by_cases eq : i=k <;> simp [realDiag, eq]
  ring

theorem scalar_npos (r : ℝ) (hr : r ≤ 0) (h : (realDiag (fun _ : I => r)).IsHermitian) :
    npos h = 0 := by
  rw [npos_of_diagonal h (fun _ : I => r) (Congruent.refl _)]
  let : IsEmpty (PosLabels (fun _ : I => r)) := ⟨fun i => (not_lt_of_ge hr) i.2⟩
  exact Fintype.card_of_isEmpty

theorem initial_npos {U : Matrix I I ℂ} (hU : U ∈ unitary (Matrix I I ℂ))
    (τ : I → Fin (J + 1) × Bool) (e : ℝ → ℝ) (s : ℝ) (initial : 2 * e s ≤ s) :
    npos (pencil_hermitian U τ e 0 s) = 0 := by
  have congruent : Congruent (realDiag (fun _ : I => 2*e s-s)) (pencil U τ e 0 s) := by
    rw [initial_eq hU τ e s]
    exact Congruent.refl _
  rw [npos_of_diagonal _ _ congruent]
  let : IsEmpty (PosLabels (fun _ : I => 2*e s-s)) :=
    ⟨fun i => (not_lt_of_ge (sub_nonpos.mpr initial)) i.2⟩
  exact Fintype.card_of_isEmpty

/-- The coordinate selector defined by the permanent bits, including sites
not yet exposed at an intermediate stage. -/
@[expose] def selector (τ : I → Fin (J + 1) × Bool) : Finset I := univ.filter (fun i => (τ i).2)

theorem final_eq (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool) (e : ℝ → ℝ) (s : ℝ)
    (complete : ∀ i, (τ i).1.val < J) :
    pencil U τ e J s = shift (coordP (selector τ) + Uᴴ * coordP (selector τ) * U) (-s) := by
  have D : realDiag (values τ e J s) = coordP (selector τ) := by
    ext i k
    by_cases eq : i=k
    · subst k
      cases hi : (τ i).2 <;>
        simp [realDiag,values,observed,complete,Option.elim,atom,coordP_apply,selector,hi]
    · simp [realDiag, eq,coordP_apply]
  simp [pencil,D]

/-- This is the actual signed update at the sites whose clocks ring at j. -/
def increment (τ : I → Fin (J + 1) × Bool) (e : ℝ → ℝ) (j : ℕ) (s : ℝ) : Matrix I I ℂ :=
  realDiag (fun i => (newTuple j (τ i)).elim 0 (fun b => atom b - e s))

theorem pencil_step (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool) (e : ℝ → ℝ) (j : ℕ) (s : ℝ) :
    pencil U τ e (j+1) s = pencil U τ e j s + increment τ e j s + Uᴴ*increment τ e j s*U := by
  have d : realDiag (values τ e (j+1) s) = realDiag (values τ e j s) + increment τ e j s := by
    unfold increment realDiag
    rw [diagonal_add]
    apply congrArg diagonal
    funext i
    by_cases old : (τ i).1.val < j
    · simp [values,observed,newTuple,old, show (τ i).1.val < j+1 by omega,
        show (τ i).1.val ≠ j by omega,Option.elim]
    · by_cases cur : (τ i).1.val = j
      · simp [values,observed,newTuple,cur,Option.elim]
      · simp [values,observed,newTuple,old,cur,show ¬ (τ i).1.val < j+1 by omega,Option.elim]
  simp only [pencil,d,Matrix.mul_add,Matrix.add_mul,shift]
  abel

theorem empty_batch (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool) (e : ℝ → ℝ) (j : ℕ)
    (none : ∀ i, (τ i).1.val ≠ j) (s : ℝ) : pencil U τ e (j+1) s = pencil U τ e j s := by
  rw [pencil_step]
  have empty : increment τ e j s = 0 := by
    simp [increment,realDiag,newTuple,none,Option.elim]
  simp [empty]

open FourierBinaryBranch

/-- The effective color on the upper regular branch, in the original spectral-shift variable. -/
@[expose] def upperEffective (ρ s : ℝ) := effective ρ (parameter ρ s)

theorem upperEffective_antitone {ρ : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2) :
    AntitoneOn (upperEffective ρ) (Set.Ioi (1+edge ρ)) := by
  intro u hu v hv huv
  change 1 + edge ρ < u at hu
  change 1 + edge ρ < v at hv
  have hvar : 0 ≤ variance ρ := by unfold variance; exact mul_nonneg hρ.le (by linarith)
  have hlow : 0 ≤ u-1 := by
    have edge0 : 0 ≤ edge ρ := by unfold edge; positivity
    linarith
  have hr := Real.sqrt_le_sqrt (sub_le_sub_right
    (pow_le_pow_left₀ hlow (by linarith : u-1 ≤ v-1) 2) (4*variance ρ))
  have hp : parameter ρ u ≤ parameter ρ v := by unfold parameter; linarith
  have hpu : 0 < parameter ρ u := (Real.sqrt_nonneg _).trans_lt (parameter_correct hρ half hu).1
  exact add_le_add le_rfl (div_le_div_of_nonneg_left hvar hpu hp)

theorem upperEffective_initial {ρ s : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hs : 1 + edge ρ < s) : 2*upperEffective ρ s < s := by
  obtain ⟨ht,hz⟩ := parameter_correct hρ half hs
  obtain ⟨_,hp,hV,hE,_⟩ := regular_parameters hρ half ht
  have hM := inv_pos.mpr hp
  change 2*effective ρ (parameter ρ s) < s
  linarith

/-- Both the genuine and effective scalar Schur reference counts vanish above the edge. -/
theorem upper_atom_correction {ρ s : ℝ} (hρ : 0 < ρ) (half : ρ < 1 / 2) (hs : 1 + edge ρ < s)
    (b : Bool) :
    let v := V ρ (parameter ρ s)
    let m := cauchy ρ v
    (npos (diag_herm (fun _ : Unit => atom b-v)) : ℤ) -
      npos (diag_herm (fun _ : Unit => -m⁻¹)) = 0 := by
  dsimp only
  have ht := (parameter_correct hρ half hs).1
  obtain ⟨hv,hpos,_,_,_,_⟩ := regular_parameters hρ half ht
  have hd : atom b - V ρ (parameter ρ s) ≤ 0 := by
    cases b <;> simp [atom] <;> linarith
  rw [scalar_npos _ hd,scalar_npos _ (neg_nonpos.mpr (inv_nonneg.mpr hpos.le))]
  simp

/-- Indices that actually arrive in the batch, with no inactive columns. -/
abbrev Batch (τ : I → Fin (J + 1) × Bool) (j : ℕ) := {i : I // (τ i).1.val = j}

/-- The difference between the revealed value at a site and its effective value. -/
@[expose]
def siteDelta (τ : I → Fin (J + 1) × Bool) (e : ℝ → ℝ) (j : ℕ) (s : ℝ) (i : Batch τ j) : ℝ :=
  atom (τ i.val).2 - e s

/-- The two columns for each new site are the coordinate and U-adjoint images. -/
@[expose] def siteFrame (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool) (j : ℕ) :
    Matrix I (Bool × Batch τ j) ℂ :=
  fun k a => if a.1 then Uᴴ k a.2.val else (1:Matrix I I ℂ) k a.2.val

private theorem restricted_diagonal_sum (B : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool)
    (e : ℝ → ℝ) (j : ℕ) (s : ℝ) (k l : I) :
    (B * increment τ e j s * Bᴴ) k l =
    ∑ i : Batch τ j, B k i.val * (siteDelta τ e j s i : ℂ) * star (B l i.val) := by
  let f (i : I) := B k i * ((atom (τ i).2-e s:ℝ):ℂ) * star (B l i)
  change _ = ∑ i : Batch τ j, f i.val
  rw [←sum_subtype (univ.filter (fun i => (τ i).1.val=j)) (by simp) f,sum_filter]
  rw [Matrix.mul_apply]
  simp only [increment,realDiag,mul_diagonal,conjTranspose_apply,f]
  apply sum_congr rfl
  intro i _
  by_cases hi : (τ i).1.val = j <;> simp [hi,newTuple,Option.elim]

/-- The exact signed step matrix in the two-column frame of the sites that arrive. -/
theorem pencil_step_frame (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool)
    (e : ℝ → ℝ) (j : ℕ) (s : ℝ) :
    pencil U τ e (j+1) s - pencil U τ e j s =
      siteFrame U τ j * blockDiagonal (fun i =>
        (siteDelta τ e j s i : ℂ) • (1 : Matrix Bool Bool ℂ)) * (siteFrame U τ j)ᴴ := by
  let M := increment τ e j s
  let d (i : Batch τ j) : ℂ := siteDelta τ e j s i
  have blocks : blockDiagonal (fun i => d i • (1 : Matrix Bool Bool ℂ)) =
      diagonal (fun a : Bool × Batch τ j => d a.2) := by
    rw [←blockDiagonal_diagonal (fun i : Batch τ j => fun _ : Bool => d i)]
    apply congrArg blockDiagonal
    funext i
    ext b c
    by_cases eq : b=c <;> simp [eq]
  rw [pencil_step]
  change _ = siteFrame U τ j * blockDiagonal (fun i => d i • (1 : Matrix Bool Bool ℂ)) * _
  rw [blocks]
  have lhs : pencil U τ e j s + M + Uᴴ * M * U - pencil U τ e j s =
      (1:Matrix I I ℂ) * M * (1:Matrix I I ℂ)ᴴ + Uᴴ * M * (Uᴴ)ᴴ := by
    simp only [conjTranspose_one,one_mul,mul_one,conjTranspose_conjTranspose]
    abel
  rw [lhs]
  ext k l
  rw [Matrix.add_apply]
  dsimp only [M]
  rw [restricted_diagonal_sum,restricted_diagonal_sum,Matrix.mul_apply]
  simp only [mul_diagonal,conjTranspose_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    siteFrame,Bool.false_eq_true,ite_false,ite_true,d]
  abel

end FourierScalarRevealPencil

end

end Papers.fourier_ten_percent
