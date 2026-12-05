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

public import Papers.fourier_ten_percent.FourierScalarActualBatch
public import Papers.fourier_ten_percent.FourierScalarWindowLeverage
public import Papers.fourier_ten_percent.FourierScalarExteriorUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite upper tail on one permanent selector, reduced to polynomial
observations of the old pencil at each reveal stage. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarFiniteEdge
open Finset Matrix RandomColorOpenPath RandomColorVariance RandomColorSpectralWindow
  RandomDenseCompression FourierMatrixConcentrationSites FourierMatrixConcentrationHistory
  FourierRevealGridProbability FourierScalarObservedFrame FourierScalarSparseAssembly
  FourierScalarWindowProbability FourierScalarRevealPencil FourierScalarRevealGrid
  FourierScalarActualBatch FourierScalarOldGeometry FourierScalarExteriorBatch FourierBinaryBranch
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ}

/-- Cutoff, off-diagonal and diagonal estimates for the old pencil at one reveal stage. -/
structure LocalTests (q : Budget) (U : Matrix I I ℂ) (r : Record I J)
    (ρ t K g d : ℝ) (m k : ℕ) : Prop where
  cutoff : ∀ i a, (((atSite (eligible U r) i)ᴴ *
    (spectral (oldHerm U r ρ t) (RandomColorSpectralWindow.cutoff K g))^m * atSite (eligible U r) i)
        a a).re ≤ q.leverage/2
  entries : ∀ a c i j, i≠j → ‖polynomial U r ρ t K k (a,i) (c,j)‖ ≤ q.entry
  diagonal : ∀ a c i, (r i).isNone →
    ‖polynomial U r ρ t K k (a,i) (c,i)-(mean ρ t:ℂ)*(1:Matrix Bool Bool ℂ) a c‖ ≤ d

theorem finite_upper (q : Budget) {ρ s b K g d : ℝ} (m k : ℕ)
    {U : Matrix I I ℂ} (hU : U ∈ unitary (Matrix I I ℂ))
    (hρ : 0 < ρ) (half : ρ < 1 / 2) (hb : 0 ≤ b)
    (inside : 1 + edge ρ < grid s b J 0) (hg : 0 < g) (hgK : g < K) (hbg : b ≤ g) (hd : 0 ≤ d)
    (β : q.frameBound = 2) (μ : 0 ≤ q.entry)
    (oldK : ∀ j : Fin J, 2+|grid s b J (j.val+1)| ≤ K)
    (coeff : ∀ (j : Fin J) a, |coefficient ρ (grid s b J (j.val+1)) a|≤q.coeffBound)
    (op : 4*(Real.sqrt k/K)≤q.operator)
    (small : calRadius q K g d k*q.coeffBound<1)
    (budget : (q.theta*q.frameBound+q.capture)*
      ((q.coeffBound/(1-calRadius q K g d k*q.coeffBound))*
          calRadius q K g d k*q.coeffBound)+q.drift≤b)
    (δ : Fin J → ℝ)
    (oldBound : ∀ j,prob (imageLaw (clockLaw (selectorLaw I hρ.le (by linarith : ρ≤1))
      q.hTheta q.hTheta' J) (fun _ => record j.val))
      (fun r => ¬LocalTests q U r ρ (grid s b J (j.val+1)) K g d m k) ≤ δ j) :
    prob (selectorLaw I hρ.le (by linarith : ρ≤1)) (fun σ => s-1 < principalNorm U (selected σ)) ≤
      (Fintype.card I:ℝ)*(1-q.theta)^J +
        ∑ z : Fin J × Bool,(δ z.1+q.error (Fintype.card I)) := by
  let t (j : Fin J) := grid s b J (j.val+1)
  have extT (j : Fin J) : 1+edge ρ<t j := by
    have hp := mul_nonneg hb (show 0≤(j.val:ℝ)+1 by positivity)
    unfold t grid at *
    push_cast at *
    linarith
  have eff (j : Fin J) := FourierScalarExteriorUniform.effective_interior hρ half (extT j)
  have eig (j : Fin J) (r : Record I J) (i : I) :
      |(oldHerm U r ρ (t j)).eigenvalues i|≤K :=
    (history_spectrum U hU r (eff j).1.le (eff j).2.le (t j) i).trans (oldK j)
  apply explicit_principal_tail q hρ half hU hb inside
    (fun j r => observedMatrices U r ρ (t j) K g k)
    (fun j r => LocalTests q U r ρ (t j) K g d m k) δ oldBound
  · intro j r tested
    let h := oldHerm U r ρ (t j)
    refine ⟨Fintype.card_subtype_le _,coeff j,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i
      have z := FourierScalarWindowLeverage.site_leverage_diagonal h U r hg.le hgK (eig j r)
        (div_nonneg q.hLeverage (by norm_num)) m i (tested.cutoff i)
      exact z.trans_eq (by ring)
    · rw [β]
      exact window_covariance h g U hU r
    · intro a c i
      simp [observedMatrices,FourierScalarWindowCalibration.offSite]
    · intro a c i l
      by_cases eq : i=l
      · subst l
        simpa [observedMatrices,FourierScalarWindowCalibration.offSite] using μ
      · simpa [observedMatrices,FourierScalarWindowCalibration.offSite,
            eq] using tested.entries a c i l eq
    · exact (offSite_polynomial_norm h U hU r (hg.trans hgK) (eig j r) k).trans op
    · exact inactive_window h g U r
    · exact inactive_offsite _ U r
  · intro τ j
    dsimp only
    intro tested good
    exact actual_batch q k τ j.val U hρ half (extT j) hg hgK.le hbg hd (eig j _)
        (eligible_norm_sq U hU _)
      tested.diagonal (coeff j) small budget good

end FourierScalarFiniteEdge

end

end Papers.fourier_ten_percent
