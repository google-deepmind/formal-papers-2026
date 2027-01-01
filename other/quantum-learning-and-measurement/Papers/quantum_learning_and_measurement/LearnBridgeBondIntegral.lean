/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.LearnBridgeContourBond

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Switching between two unrestricted times and one ordered pair
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

/-- `squareTerm` is given by `bond P a b z * f (addPair a b z l)`. -/
def squareTerm (P : Spectrum ι M) (a b : Slot ι) (f : List (Stamp ι) → ℂ)
    (l : List (Stamp ι)) (z : Domain) :=
  bond P a b z * f (addPair a b z l)

theorem Tested.square_strong (h : Tested f B) (P : Spectrum ι M) (a b : Slot ι)
    (l : List (Stamp ι)) : StronglyMeasurable (squareTerm P a b f l) := by
  let u : Timer ι Domain := ⟨some a,Prod.fst,measurable_fst⟩
  let v : Timer ι Domain := ⟨some b,Prod.snd,measurable_snd⟩
  have he (z : Domain) : read (u :: v :: l.map Timer.fixed) z = addPair a b z l := by
    change addPair a b z (read (l.map Timer.fixed) z) = _
    rw [read_fixed]
  have hm := h.regular (u :: v :: l.map Timer.fixed)
  simp_rw [he] at hm
  exact (bond_strong _ _ _).mul hm

theorem Tested.square_int (h : Tested f B) (P : Spectrum ι M) (a b : Slot ι)
    (l : List (Stamp ι)) : Integrable (squareTerm P a b f l) (single.prod single) := by
  refine (integrable_const (M*B)).mono'
    (h.square_strong _ _ _ _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [squareTerm,norm_mul]
  exact mul_le_mul (bond_bound _ _ _ _) (h.bounded _) (norm_nonneg _) P.nonneg

theorem Tested.square_split (h : Tested f B) (P : Spectrum ι M) (a b : Slot ι)
    (l : List (Stamp ι)) :
    (∫ z, squareTerm P a b f l z ∂single.prod single) =
      insertPair P a b f l + insertPair P b a f l := by
  have hi := h.square_int P a b l
  unfold single at hi ⊢
  rw [Measure.prod_restrict] at hi ⊢
  refine (ordered_split _ hi).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine setIntegral_congr_fun (triangle_measurable _ _) fun z hz => ?_
    rw [squareTerm,(bond_agree P a b z hz).1]
    rfl
  refine setIntegral_congr_fun (triangle_measurable _ _) fun z hz => ?_
  rw [squareTerm,(bond_agree P b a z hz).2]
  exact congrArg (_ * ·) (h.symmetric (List.Perm.swap _ _ _))

namespace Receiver

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Receiver ι H G)

theorem full_pair (P : Spectrum ι M) (h : Tested f B) (l : List (Stamp ι)) :
    (∑ v : Index ι, (R.charge v:ℂ) *
      ∫ z, squareTerm P v.1 v.2 f l z ∂single.prod single) = 2 * R.advance P f l := by
  simp_rw [h.square_split,mul_add]
  rw [sum_add_distrib,two_mul]
  refine congrArg (R.advance P f l + ·) ?_
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun v =>
    congrArg (fun c : ℝ => (c:ℂ) * insertPair P v.2 v.1 f l)
      (mul_comm _ _)


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
