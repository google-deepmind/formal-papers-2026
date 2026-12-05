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

public import Papers.fourier_ten_percent.FourierDilutedResolvent
public import Papers.fourier_ten_percent.FourierFreeModelTests
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One set of free polynomial comparison constants for the entire target-shift
grid and the entire exposure interval in the binary Fourier model. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierBinaryBranch
open FourierFreeModel Monoid.CoprodI RandomColorSpectralWindow
open scoped Topology

/-- Bounded operators on the reduced-word Hilbert space of the two three-atom factors. -/
abbrev DilutionOperator := Operator (Word (fun _ : Bool => Fin 3))

/-- The signed free pencil has the same orientation as the finite spectral window. -/
@[expose] def windowPencil (ρ x a : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2) (ha : 0 ≤ a)
    (ha' : a ≤ 1) : DilutionOperator :=
  scalarFreeSum (dilutedMass ρ a hρ.le (by linarith) ha ha')
    (dilutedValues ρ (parameter ρ x)) - algebraMap ℝ _ x

private theorem binary_color_expansion (p : Mass (Fin 3)) (s : Bool) (ρ u : ℝ) :
    colorOperator (repeatedMass p) s (fun j => (dilutedValues ρ u j:ℂ)) =
      (effective ρ u : ℂ) • atomProjection (repeatedMass p) s 0 +
          atomProjection (repeatedMass p) s 2 := by
  unfold atomProjection
  rw [← colorOperator_smul,← colorOperator_add]
  congr 1
  funext j; fin_cases j <;> simp (config := {decide := true}) [dilutedValues]

private abbrev Grid (lo hi : ℝ) := Set.Icc lo hi × Set.Icc (0:ℝ) 1

private theorem continuous_windowPencil (ρ lo hi : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hlo : 1 + edge ρ < lo) : Continuous (fun q : Grid lo hi =>
      windowPencil ρ q.1 q.2 hρ half q.2.2.1 q.2.2.2) := by
  let P (q : Grid lo hi) := dilutedMass ρ q.2 hρ.le (by linarith) q.2.2.1 q.2.2.2
  have hP : Continuous (fun q : Grid lo hi => repeatedMass (P q)) := by
    apply continuous_pi; intro s; apply Continuous.subtype_mk
    apply continuous_pi; intro j; fin_cases j <;> dsimp [P,dilutedMass] <;> fun_prop
  have atom (s : Bool) (j : Fin 3) :
      Continuous (fun q : Grid lo hi => atomProjection (repeatedMass (P q)) s j) :=
    (continuous_colorOperator (G:=fun _ : Bool => Fin 3) s (Pi.single j 1)).comp hP
  have hx : Continuous (fun q : Grid lo hi => (q.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  have uPos (q : Grid lo hi) : 0<parameter ρ q.1 :=
    (Real.sqrt_nonneg _).trans_lt (parameter_correct hρ half (hlo.trans_le q.1.2.1)).1
  have hE : Continuous (fun q : Grid lo hi => (effective ρ (parameter ρ q.1):ℂ)) := by
    apply Complex.continuous_ofReal.comp
    unfold effective; apply Continuous.add continuous_const
    apply Continuous.div continuous_const _ (fun q => (uPos q).ne')
    unfold parameter; fun_prop
  have color (s : Bool) : Continuous (fun q : Grid lo hi =>
      colorOperator (repeatedMass (P q)) s (fun j => (dilutedValues ρ (parameter ρ q.1) j:ℂ))) := by
    simpa only [binary_color_expansion] using (hE.fun_smul (atom s 0)).fun_add (atom s 2)
  exact ((color false).add (color true)).sub ((continuous_algebraMap ℝ _).comp hx)

/-- All spectra of the signed free pencil lie in the same compact annulus,
including every target in the closed interval and both endpoint exposures. -/
theorem uniform_grid_spectrum (ρ lo hi : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hlo : 1 + edge ρ < lo) :
    ∃ g K : ℝ, 0<g ∧ g≤K ∧ 2+max |lo| |hi| ≤ K ∧
      ∀ x ∈ Set.Icc lo hi, ∀ a (ha : 0≤a) (ha' : a≤1), ∀ ξ ∈ spectrum ℝ
        (windowPencil ρ x a hρ half ha ha'), g≤|ξ| ∧ |ξ|≤K := by
  let A (q : Grid lo hi) := windowPencil ρ q.1 q.2 hρ half q.2.2.1 q.2.2.2
  have hA := continuous_windowPencil ρ lo hi hρ half hlo
  change Continuous A at hA
  obtain ⟨C,hC⟩ := (isCompact_range hA.norm).bddAbove
  let pencil (q : ℝ × Grid lo hi) := algebraMap ℝ DilutionOperator q.1 - A q.2
  have hc : Continuous pencil :=
      ((continuous_algebraMap ℝ _).comp continuous_fst).sub (hA.comp continuous_snd)
  let O := pencil ⁻¹' {X : DilutionOperator | IsUnit X}
  have cover : ({(0:ℝ)} : Set ℝ) ×ˢ (Set.univ : Set (Grid lo hi)) ⊆ O := by
    rintro ⟨ξ,q⟩ ⟨rfl : ξ=0,_⟩
    let x : ℝ := q.1
    have ext := parameter_correct hρ half (hlo.trans_le q.1.2.1)
    have unit := diluted_actual_gap ρ (parameter ρ q.1) q.2 hρ half ext.1 q.2.2.1 q.2.2.2
    dsimp only at unit
    rw [ext.2,Algebra.algebraMap_eq_smul_one,op_ofReal_smul] at unit
    change IsUnit (algebraMap ℝ _ (0:ℝ) - (_ - algebraMap ℝ _ _))
    rw [map_zero,zero_sub,neg_sub,Algebra.algebraMap_eq_smul_one]; exact unit
  obtain ⟨U,B,hU,_,hz,hB,sub⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (Units.isOpen.preimage hc) cover
  obtain ⟨g,hg,gU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hz (Set.mem_singleton _)))
  let K := max (C*‖(1:DilutionOperator)‖) (max g (2+max |lo| |hi|))
  refine ⟨g,K,hg,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),?_⟩
  intro x hx a ha ha' ξ hξ
  let q : Grid lo hi := (⟨x,hx⟩,⟨a,ha,ha'⟩)
  constructor
  · apply le_of_not_gt; intro small
    apply spectrum.mem_iff.mp hξ
    exact sub (show (ξ,q) ∈ U ×ˢ B from ⟨gU (by simpa [Metric.mem_ball,Real.dist_eq] using small),
      hB (Set.mem_univ _)⟩)
  · calc
      |ξ| ≤ ‖A q‖*‖(1:DilutionOperator)‖ := spectrum.norm_le_norm_mul_of_mem hξ
      _ ≤ C*‖(1:DilutionOperator)‖ := mul_le_mul_of_nonneg_right (hC (Set.mem_range_self q))
          (norm_nonneg _)
      _ ≤ K := le_max_left _ _

theorem windowPencil_self (ρ x a : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : IsSelfAdjoint (windowPencil ρ x a hρ half ha ha') := by
  let p := dilutedMass ρ a hρ.le (by linarith) ha ha'
  let d := dilutedValues ρ (parameter ρ x)
  have part (s : Bool) : IsSelfAdjoint (colorOperator (repeatedMass p) s (fun j => (d j:ℂ))) := by
    change star _=_
    rw [colorOperator_star]; congr 1
    funext j; simp
  apply ((part false).add (part true)).sub
  rw [Algebra.algebraMap_eq_smul_one, ← op_ofReal_smul]
  change star ((x : ℂ) • (1 : DilutionOperator)) = _
  simp [star_smul]

private theorem signed_conditional (ρ x a : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hx : 1 + edge ρ < x) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let u:=parameter ρ x
    let p:=dilutedMass ρ a hρ.le (by linarith) ha ha'
    ∀ s j, 0<p.val j → conditionalValue (repeatedMass p) s j
      (Ring.inverse (windowPencil ρ x a hρ half ha ha')) =
      -(((V ρ u-dilutedValues ρ u j)⁻¹:ℝ):ℂ) := by
  dsimp only
  let p := dilutedMass ρ a hρ.le (by linarith) ha ha'
  let d := dilutedValues ρ (parameter ρ x)
  let A := windowPencil ρ x a hρ half ha ha'
  obtain ⟨hu,hx'⟩ := parameter_correct hρ half hx
  have unit := diluted_actual_gap ρ (parameter ρ x) a hρ half hu ha ha'
  have vals := (diluted_physical_resolvent ρ (parameter ρ x) a hρ half hu ha ha').2
  dsimp only at unit vals
  rw [hx', Algebra.algebraMap_eq_smul_one, op_ofReal_smul] at unit
  unfold resolvent at vals
  rw [hx', Algebra.algebraMap_eq_smul_one, op_ofReal_smul] at vals
  let T := x • (1 : DilutionOperator) - scalarFreeSum p d
  have negT : A= -T := by unfold A windowPencil T p d; rw [neg_sub,Algebra.algebraMap_eq_smul_one]
  obtain ⟨v,hv⟩ : IsUnit T := unit
  have negInv : Ring.inverse A = -Ring.inverse T := by
    rw [negT,← hv,← Units.val_neg,Ring.inverse_unit,Ring.inverse_unit]; rfl
  intro s j hj
  change conditionalValue (repeatedMass p) s j (Ring.inverse A) = _
  rw [negInv, map_neg]; exact congrArg Neg.neg (vals s j hj)

/-- The local cutoff and inverse polynomials have common exponential error
bounds on every grid point, every exposure, and every positive-mass color.
The power may be chosen as a function of the matrix dimension. -/
theorem uniform_grid_polynomial_tests (ρ lo hi : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hlo : 1 + edge ρ < lo) :
    ∃ g K : ℝ, 0<g ∧ g≤K ∧ 2+max |lo| |hi| ≤ K ∧
      (0 ≤ cutoff K (g/2) g ∧ cutoff K (g/2) g < 1) ∧
      (0 ≤ 1-g^2/K^2 ∧ 1-g^2/K^2 < 1) ∧
      ∀ x ∈ Set.Icc lo hi, ∀ a (ha : 0≤a) (ha' : a≤1),
        let A := windowPencil ρ x a hρ half ha ha'
        let p := dilutedMass ρ a hρ.le (by linarith) ha ha'
        let u := parameter ρ x
        ∀ (s : Bool) (j : Fin 3) (m : ℕ), 0 < p.val j →
          ‖conditionalValue (repeatedMass p) s j (cfc (fun y : ℝ => (cutoff K (g/2) y)^m) A)‖ ≤
            (cutoff K (g/2) g)^m ∧
          ‖conditionalValue (repeatedMass p) s j (cfc (fun y : ℝ => inverseTest K y m) A) -
            (((V ρ u-dilutedValues ρ u j)⁻¹:ℝ):ℂ)‖ ≤ (1-g^2/K^2)^m / g := by
  obtain ⟨g,K,hg,hgK,hKcap,bounds⟩ := uniform_grid_spectrum ρ lo hi hρ half hlo
  have hK := hg.trans_le hgK
  have ratios := outer_decay (by positivity : 0≤g/2) (by linarith : g/2<g) hgK
    (show |g|≤K by rwa [abs_of_pos hg]) (show g≤|g| by rw [abs_of_pos hg]) 0
  refine ⟨g,K,hg,hgK,hKcap,ratios.2,⟨?_,?_⟩,?_⟩
  · exact sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hK)).mpr (pow_le_pow_left₀ hg.le hgK 2))
  · exact sub_lt_self _ (div_pos (sq_pos_of_pos hg) (sq_pos_of_pos hK))
  intro x hx a ha ha'
  dsimp only
  intro s j m hj
  let p := dilutedMass ρ a hρ.le (by linarith) ha ha'
  let A := windowPencil ρ x a hρ half ha ha'
  let ℰ := conditionalValue (repeatedMass p) s j
  let u := parameter ρ x
  let target : ℂ := ((V ρ u-dilutedValues ρ u j)⁻¹ : ℝ)
  have spec : ∀ y ∈ spectrum ℝ A, g≤|y| ∧ |y|≤K := bounds x hx a ha ha'
  have test := conditional_inverseTest (repeatedMass p) s j A
    (windowPencil_self ρ x a hρ half ha ha') hg hgK spec m
  change ‖ℰ (cfc (fun y : ℝ => inverseTest K y m) A) + ℰ (Ring.inverse A)‖ ≤ _ at test
  have val : ℰ (Ring.inverse A) = -target :=
    signed_conditional ρ x a hρ half (hlo.trans_le hx.1) ha ha' s j hj
  change ‖ℰ (cfc (fun y : ℝ => (cutoff K (g/2) y)^m) A)‖ ≤ _ ∧
    ‖ℰ (cfc (fun y : ℝ => inverseTest K y m) A) - target‖ ≤ _
  exact ⟨conditional_cutoff (repeatedMass p) s j A (by positivity : 0≤g/2)
    (by linarith : g/2<g) hgK spec m, by simpa only [val,sub_eq_add_neg] using test⟩

end FourierBinaryBranch

end

end Papers.fourier_ten_percent
