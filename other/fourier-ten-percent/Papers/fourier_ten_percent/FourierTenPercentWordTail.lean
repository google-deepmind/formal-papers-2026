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

public import Papers.fourier_ten_percent.FourierTenPercentStageLaw
public import Papers.fourier_ten_percent.FourierRevealGridProbability
import Mathlib.Tactic.Bound
import Mathlib.Tactic.NormNum

/-! The finite simultaneous word tail on the distribution of one actual
old record of the shared Bernoulli clock. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierTenPercentWordTail

open Finset Matrix FourierWordProbability FourierFreeModel FourierTenPercentStageLaw
open FourierMatrixConcentrationHistory FourierRevealGridProbability RandomColorOpenPath

/-- Encode an unrevealed, false, or true selector as one of three atoms. -/
@[expose] def recordAtom {J : ℕ} (x : Option (Fin (J + 1) × Bool)) : Fin 3 :=
  x.elim 0 (fun z => if z.2 then 2 else 1)

theorem recordAtom_eq {J : ℕ} (j : ℕ) (z : Fin (J + 1) × Bool) :
    recordAtom (record j z) = stageAtom j z := by
  by_cases h : z.1.val < j <;> simp [recordAtom,record,stageAtom,observed,h]

variable {I : Type*} {J : ℕ} [Fintype I] [DecidableEq I]

/-- Failure of the simultaneous entry comparison up to degree K in
one old record. The reference is diagonal in the observation basis. -/
@[expose] def oldBad (U : Matrix I I ℂ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (j K : ℕ) (η : ℝ) (x : I → Option (Fin (J + 1) × Bool)) : Prop :=
  ∃ (s t : Bool) (w : List (Bool × Fin 3)), w.length≤K ∧
    (w.map Prod.fst).IsChain (· ≠ ·) ∧ ∃ i i',
    let f := fun a (_ : I) z => indicatorCentered (stageMass hθ hθ' j) a (recordAtom z)
    η≤‖observe (stageBases U) s t (word (stageBases U) f x w) i i' -
      referenceEntry s t f x w i i'‖

omit [DecidableEq I] in
private theorem prob_fail_eq {Ω : Type*} [Fintype Ω] (P : Law I Ω)
    (test : (I → Ω) → Prop) : prob P test = failMass P test := by
  classical
  unfold prob failMass
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : test x <;> simp [flag,hx]

/-- An old-stage failure has the stated explicit probability bound. The
two observation bases can be any pair with the stipulated flat transition. -/
theorem old_tail [Nonempty I] (U : Matrix I I ℂ)
    (unitU : U ∈ unitary (Matrix I I ℂ))
    (flat : ∀ a b, a ≠ b → ∀ i i', ‖((stageBases U a)ᴴ * stageBases U b) i i'‖ ≤
      1 / Real.sqrt (Fintype.card I))
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {j : ℕ} (hj : j ≤ J) (K r : ℕ)
    {η : ℝ} (hη : 0 < η) :
    prob (imageLaw (clockLaw (siteLaw I) hθ hθ' J) (fun _ => record j))
      (oldBad U hθ hθ' j K η) ≤
      4*((K:ℝ)+1)*6^K *
      ((Fintype.card I:ℝ)^2 * (((max 1 (r*K):ℕ):ℝ)^(2*r*K)/
        (Fintype.card I:ℝ)^r)/η^(2*r)) := by
  let P := clockLaw (siteLaw I) hθ hθ' J
  rw [← prob_image,prob_fail_eq]
  have eq : (fun σ : I → Fin (J+1) × Bool =>
      oldBad U hθ hθ' j K η (fun i => record j (σ i))) =
    (fun σ => ∃ (s t : Bool) (w : List (Bool×Fin 3)), w.length≤K ∧
      (w.map Prod.fst).IsChain (· ≠ ·) ∧ ∃ i i',
      let f := fun a (_ : I)
          (z : Fin (J+1) × Bool) => indicatorCentered (stageMass hθ hθ' j) a (stageAtom j z)
      η≤‖observe (stageBases U) s t (word (stageBases U) f σ w) i i' -
        referenceEntry s t f σ w i i'‖) := by
    funext σ
    have letter_eq (a : Bool × Fin 3) :
        FourierWordProbability.letter (stageBases U)
          (fun a (_ : I) z => indicatorCentered (stageMass hθ hθ' j) a (recordAtom z))
          (fun i => record j (σ i)) a =
        FourierWordProbability.letter (stageBases U)
          (fun a (_ : I) z => indicatorCentered (stageMass hθ hθ' j) a (stageAtom j z))
          σ a := by
      unfold FourierWordProbability.letter
      simp only [recordAtom_eq]
    simp only [oldBad,word,funext letter_eq,referenceEntry,recordAtom_eq]
  rw [eq]
  let f := fun a (_ : I)
      (z : Fin (J+1) × Bool) => indicatorCentered (stageMass hθ hθ' j) a (stageAtom j z)
  have center : ∀ a i, ∑ ω, P.p i ω * f a i ω=0 :=
    fun a i => diluted_centered hθ hθ' hj a i
  have bounded : ∀ a i ω, |f a i ω|≤1 :=
    fun a _ ω => diluted_bounded hθ hθ' a (stageAtom j ω)
  have unit (a : Bool) : (stageBases U a)ᴴ * stageBases U a =
      (@Matrix.one I ℂ (fun a b => Classical.propDecidable (a=b)) _ _).one :=
    (stageBases_unitary U unitU a).trans
      (congrArg (fun d : DecidableEq I => (@Matrix.one I ℂ d _ _).one) (Subsingleton.elim _ _))
  have h := simultaneous_tail P (stageBases U) unit f
    center bounded (C:=1) le_rfl flat K r hη
  norm_num [Fintype.card_prod] at h ⊢
  exact h

end FourierTenPercentWordTail

end

end Papers.fourier_ten_percent
