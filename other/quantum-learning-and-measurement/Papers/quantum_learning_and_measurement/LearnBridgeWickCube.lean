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

public import Papers.quantum_learning_and_measurement.LearnBridgeBondIntegral
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extracting two coordinates of a symmetrized Dyson cube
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
variable {k N : ℕ}

/-- Abbreviation for `Fin k → α`. -/
abbrev Row (α : Type*) (k : ℕ) := Fin k → α

/-- `prepend` is given by `Fin.cons u.1 (Fin.cons u.2 r)`. -/
def prepend {α : Type*} (u : α × α) (r : Row α k) : Row α (k+2) :=
  Fin.cons u.1 (Fin.cons u.2 r)

theorem sum_prepend {α : Type*} [Fintype α] (F : Row α (k + 2) → ℂ) :
    ∑ r, F r = ∑ r : Row α k, ∑ u : α × α, F (prepend u r) := by
  let E : α × α × Row α k ≃ Row α (k+2) :=
    (Equiv.prodCongr (Equiv.refl _) (Fin.consEquiv (fun _ => α))).trans
      (Fin.consEquiv (fun _ => α))
  rw [← E.sum_comp F]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm (s := univ (α := Row α k))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  rfl

/-- `extend` is given by `(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm`. -/
def extend (k : ℕ) : ℝ × Row ℝ k ≃ᵐ Row ℝ (k+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm

theorem extend_preserves (k : ℕ) :
    MeasurePreserving (extend k) (single.prod (cube k)) (cube (k+1)) :=
  (measurePreserving_piFinSuccAbove (fun _ => single) 0).symm

theorem extend_apply (k : ℕ) (u : ℝ) (r : Row ℝ k) : extend k (u,r) = Fin.cons u r := by
  simp [extend,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

/-- `extendTwo` is given by `MeasurableEquiv.prodAssoc.trans (((MeasurableEquiv.refl ℝ).prodCongr
(extend k)).trans (extend (k+1)))`. -/
def extendTwo (k : ℕ) : Domain × Row ℝ k ≃ᵐ Row ℝ (k+2) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl ℝ).prodCongr (extend k)).trans (extend (k+1)))

theorem extendTwo_preserves (k : ℕ) :
    MeasurePreserving (extendTwo k) ((single.prod single).prod (cube k)) (cube (k+2)) :=
  (extend_preserves _).comp (((MeasurePreserving.id single).prod
    (extend_preserves k)).comp (measurePreserving_prodAssoc single single (cube k)))

theorem extendTwo_apply (k : ℕ) (u : Domain) (r : Row ℝ k) :
    extendTwo k (u,r) = prepend u r := by
  change extend (k+1) (u.1,extend k (u.2,r)) = _
  rw [extend_apply,extend_apply]
  rfl

theorem cube_integral {F : Row ℝ (k + 2) → ℂ} (hf : Integrable F (cube (k + 2))) :
    (∫ t, F t ∂cube (k+2)) =
      ∫ r, ∫ z, F (prepend z r) ∂single.prod single ∂cube k := by
  have hi := ((extendTwo_preserves k).integrable_comp_emb
    (extendTwo k).measurableEmbedding).mpr hf
  rw [← (extendTwo_preserves k).integral_comp' F]
  refine (integral_prod_symm _ hi).trans ?_
  simp only [Function.comp_apply,extendTwo_apply]


end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
