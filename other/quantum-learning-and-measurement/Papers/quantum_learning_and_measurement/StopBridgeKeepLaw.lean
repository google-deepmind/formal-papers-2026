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

public import Papers.quantum_learning_and_measurement.StopBridgeKeepStep

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor

variable {r t s m : ℕ} {H B R : Type} [Fintype H] [Fintype B] [Fintype R]
  {ks : List ℕ} {K : MatrixPath p r} {D : Matrix (Fin p) (Fin r) ℝ}
  {X : H → Params r → Direction t → ℂ}
variable {n q : Type} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
  {W : Matrix (n × q) (Direction p) ℂ}
  {f : Params r → Mat n} {A : Option (Fin r) → Mat n}

/-- `survivalLaw` in the companion construction. -/
def survivalLaw (Y : H → Params r → Direction 0 → ℂ) (θ : Params r) : Option H → ℝ
  | some h => ‖Y h θ none‖^2
  | none => 1 - ∑ h, ‖Y h θ none‖^2

variable {Y : H → Params r → Direction 0 → ℂ}

theorem survival_total (Y : H → Params r → Direction 0 → ℂ) (θ : Params r) :
    ∑ w, survivalLaw Y θ w = 1 := by
  simp [Fintype.sum_option,survivalLaw]

theorem Keeps.joint (hy : Keeps f m Y) (hu : Sensor f A) :
    ∃ J : Option H → Mat (Slots m n), JointTester J ∧ outputLaw J f = survivalLaw Y := by
  classical
  obtain ⟨R,hR,e,M,hn,hm⟩ := hy
  let J : Option H → Mat (Slots m n)
    | some h => (M (h,e))ᴴ * M (h,e)
    | none => ∑ h, ∑ u ∈ univ.erase e, (M (h,u))ᴴ * M (h,u)
  have hj : JointTester J := by
    constructor
    · rintro (_|h)
      · exact Matrix.posSemidef_sum _ (fun _ _ => Matrix.posSemidef_sum _
          (fun _ _ => Matrix.posSemidef_conjTranspose_mul_self _))
      exact Matrix.posSemidef_conjTranspose_mul_self _
    intro C hc
    rw [Fintype.sum_option,add_comm,← Finset.sum_add_distrib]
    have hsum (a : H) := add_sum_erase univ (fun u => (M (a,u))ᴴ * M (a,u)) (mem_univ e)
    simp only [J,hsum,Matrix.sum_mul,Matrix.trace_sum]
    simpa only [Fintype.sum_prod_type] using hn C hc
  refine ⟨J,hj,?_⟩
  funext θ
  have hs (a) : outputLaw J f θ (some a) = ‖Y a θ none‖^2 := by
    have hw : J (some a) = pureEffect (M (a,e)) none := by
      change (M (a,e))ᴴ * M (a,e) = _
      rw [← pureEffect_sum]
      simp only [Fintype.sum_unique,show (default : Direction 0) = none from rfl]
    rw [outputLaw,hw,product_outer, pureEffect_eval,hm]
  have ht := output_normalized hj hu θ
  rw [Fintype.sum_option] at ht
  simp only [hs] at ht
  funext a
  cases a with
  | none => exact eq_sub_of_add_eq ht
  | some a => exact hs a

theorem Controlled.joint (hy : Controlled (controlledGate W f) ks Y) (hu : Sensor f A)
    (hw : Wᴴ * W = 1) :
    ∃ J : Option H → Mat (Slots ks.length n), JointTester J ∧
      outputLaw J f = survivalLaw Y :=
  (hy.keep hu hw).joint hu

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
