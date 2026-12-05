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

public import Papers.fourier_ten_percent.FourierTenPercentLocalTests
public import Papers.fourier_ten_percent.FourierFreeModelStageTests
public import Papers.fourier_ten_percent.FourierSimultaneousTailRates
import Mathlib.Tactic.ByContra

/-! The old-history probability input to the finite sparse upper theorem. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierTenPercentOldProbability

open Filter Finset Matrix FourierFreeModel FourierBinaryBranch FourierWordProbability
  FourierTenPercentStageLaw FourierTenPercentWordTail FourierMatrixConcentrationHistory
  FourierRevealGridProbability FourierScalarObservedFrame FourierScalarFiniteEdge
  FourierScalarSparseAssembly FourierTenPercentLocalTests RandomColorSpectralWindow
open scoped Matrix Matrix.Norms.L2Operator Topology

variable {I : Type*} [Fintype I] {J : ℕ}

open Classical in
theorem good_clock_of_record (U : Matrix I I ℂ) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1)
    (τ : I → Fin (J + 1) × Bool) (j m : ℕ) (η : ℝ)
    (good : ¬oldBad U lo hi j (2 * m) η (past τ j)) :
    StageWordGood (stageMass lo hi j false) U τ j m η := by
  let f := fun a (_ : I) (z : Fin (J+1) × Bool) => indicatorCentered
    (stageMass lo hi j) a (stageAtom j z)
  let d := fun a (_ : I) (z : Option (Fin (J+1) × Bool)) => indicatorCentered
    (stageMass lo hi j) a (recordAtom z)
  intro s t w hw hlen i l
  have notLarge : ¬η ≤ ‖observe (stageBases U) s t
      (word (stageBases U) d (past τ j) w) i l - referenceEntry s t d (past τ j) w i l‖ :=
    fun bad => good ⟨s,t,w,hlen,hw,i,l,bad⟩
  have ple : letter (stageBases U) d (past τ j) = letter (stageBases U) f τ := by
    funext a
    simp only [letter,f,d,past,recordAtom_eq]
  have ref : referenceEntry s t d (past τ j) w i l = referenceEntry s t f τ w i l := by
    simp only [referenceEntry,f,d,past,recordAtom_eq]
  have agree : word (stageBases U) d (past τ j) w = word (stageBases U) f τ w := by
    simp only [word,ple]
  rw [agree,ref] at notLarge
  exact (not_le.mp notLarge).le

open Classical in
theorem old_bad_le_words (q : Budget) (U : Matrix I I ℂ)
    (j m : ℕ) (η ρ t K g d : ℝ)
    (ok : ∀ τ : I → Fin (J+1) × Bool, StageWordGood
      (stageMass q.hTheta q.hTheta' j false) U τ j m η →
      LocalTests q U (past τ j) ρ t K g d m m) :
    prob (imageLaw (clockLaw (siteLaw I) q.hTheta q.hTheta' J) (fun _ => record j))
      (fun r => ¬LocalTests q U r ρ t K g d m m) ≤
    prob (imageLaw (clockLaw (siteLaw I) q.hTheta q.hTheta' J) (fun _ => record j))
      (oldBad U q.hTheta q.hTheta' j (2*m) η) := by
  simp only [← prob_image]
  apply prob_mono
  intro τ failure
  by_contra good
  exact failure (ok τ (good_clock_of_record U q.hTheta q.hTheta' τ j m η good))

open Classical in
/-- The uniform scalar errors fit the three local tests after identifying
the reference atom on exactly the eligible sites. -/
theorem entryTests_of_uniform (q : Budget) (U : Matrix I I ℂ) (τ : I → Fin (J + 1) × Bool)
    (j : ℕ) {ρ t K g d : ℝ} (m : ℕ) {a₀ a₁ : ℝ}
    (hρ : 0 < ρ) (half : ρ < 1 / 2) (above : 1 + edge ρ < t)
    (c0 : a₀ ≤ q.leverage / 2) (c1 : a₁ ≤ q.entry) (c2 : a₁ ≤ d)
    (test : ∀ a c i l,
      let H := FourierScalarRevealPencil.pencil_hermitian U τ
        (FourierScalarRevealPencil.upperEffective ρ) j t
      let L := entryObservation (stageBases U) a c i l
      let v := V ρ (parameter ρ t) - dilutedValues ρ (parameter ρ t) (stageAtom j (τ i))
      ‖L ((spectral H (cutoff K g)) ^ m)‖ ≤ a₀ ∧
      ‖L (spectral H (fun y => inverseTest K y m)) -
        (if a = c ∧ i = l then (v⁻¹ : ℝ) else (0 : ℝ))‖ ≤ a₁) :
    EntryTests q U τ j ρ t K g d m := by
  constructor
  · intro a i
    exact (test a a i i).1.trans c0
  · intro a c i l neq
    have h := (test a c i l).2
    simp only [neq,and_false,ite_false,Complex.ofReal_zero,sub_zero] at h
    exact h.trans c1
  · intro a c i hi
    have h := (test a c i i).2
    by_cases s : a=c
    · subst c
      simpa only [true_and,and_self,ite_true,
          effective_observation hρ half above τ j i hi] using h.trans c2
    · simpa only [s,false_and,ite_false,Complex.ofReal_zero] using h.trans c2

end FourierTenPercentOldProbability

end

end Papers.fourier_ten_percent
