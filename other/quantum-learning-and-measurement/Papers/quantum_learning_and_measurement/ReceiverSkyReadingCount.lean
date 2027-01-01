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

public import Papers.quantum_learning_and_measurement.ReceiverSkyFiveLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A sample lower bound with unknown complex stellar amplitudes and quadratic drift
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- Abbreviation for `(Fin n → ℂ) × (Fin 3 → ℂ)`. -/
abbrev SourceBook (n : ℕ) := (Fin n → ℂ) × (Fin 3 → ℂ)

section
variable {n : ℕ} {ι : Type}

/-- If all the stellar amplitudes can be recovered, and the available
readings detect all three polynomial coefficients, the entire parameter
vector is determined. No linearity of the recovery rule is assumed. -/
theorem recover_injective (L : SourceBook n →ₗ[ℂ] (ι → ℂ))
    (drift : Function.Injective (fun c => L (0, c)))
    (recover : ∀ a b, L a = L b → a.1 = b.1) : Function.Injective L := by
  intro a b hab
  have h := recover a b hab
  apply Prod.ext h
  apply drift
  change L (0,a.2) = L (0,b.2)
  have ha : (0,a.2) = a - (a.1,0) := by ext <;> simp
  have hb : (0,b.2) = b - (b.1,0) := by ext <;> simp
  rw [ha,hb,map_sub,map_sub,hab,h]

variable [Fintype ι]

theorem readings_lower_bound (L : SourceBook n →ₗ[ℂ] (ι → ℂ))
    (drift : Function.Injective (fun c => L (0, c)))
    (recover : ∀ a b, L a = L b → a.1 = b.1) : n+3 ≤ Fintype.card ι := by
  have h := LinearMap.finrank_le_finrank_of_injective (recover_injective L drift recover)
  simpa [SourceBook,Module.finrank_prod] using h

theorem ambiguous_if_short (L : SourceBook n →ₗ[ℂ] (ι → ℂ))
    (drift : Function.Injective (fun c => L (0, c)))
    (short : Fintype.card ι < n + 3) :
    ∃ a b, L a = L b ∧ a.1 ≠ b.1 := by
  by_contra! h
  exact (not_le_of_gt short) (readings_lower_bound L drift h)
end

/-- `gridSlot` has type `Fin 15 → Times` in A sample lower bound with unknown complex stellar
amplitudes and quadratic drift. -/
def gridSlot : Fin 15 → Times :=
  ![((99,2),false),
    ((86,0),false),
    ((72,0),false),
    ((58,0),false),
    ((44,0),false),
    ((30,0),false),
    ((16,0),false),
    ((2,0),false),
    ((12,0),true),
    ((26,0),true),
    ((40,0),true),
    ((54,0),true),
    ((68,0),true),
    ((82,0),true),
    ((96,0),true)]

theorem grid_time (i : Fin 15) : sampleTime (gridSlot i) = 7000*i.val := by
  fin_cases i <;> norm_num [gridSlot,sampleTime,delay]

theorem grid_weight (i : Fin 15) : mult (gridSlot i).1 = 1 := by
  fin_cases i <;> norm_num [gridSlot,mult]

theorem grid_injective : Function.Injective gridSlot := by
  intro i j h
  have e := congrArg sampleTime h
  rw [grid_time,grid_time,mul_right_inj' (by norm_num : (7000:ℝ) ≠ 0)] at e
  exact Fin.ext (by exact_mod_cast e)

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
