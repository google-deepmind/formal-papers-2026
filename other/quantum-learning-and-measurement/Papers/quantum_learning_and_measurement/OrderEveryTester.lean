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

public import Papers.quantum_learning_and_measurement.OrderExtend

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The original independent product domain has exactly the same attainable laws
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



open Metrology
variable {Ω k : Type} [Fintype Ω] [Fintype k] [DecidableEq k]

theorem recover_cut {E : Ω → CM} {B : Matrix k Ix ℂ} {M : Ω → Mat k}
    (h : Observable M) (e : ∀ y, Bᴴ * M y * B = E y) {D : Matrix k Triple ℂ}
    (c : D * copyBasis Ix = B) (q : NormalOnChannels (Dᴴ * D)) :
    ∃ H, FullTest H ∧ (fun i => cut (H i)) = E ∧ ∑ i, H i = Dᴴ * D := by
  let H := fun i => Dᴴ * M i * D
  have t : ∑ i, H i = Dᴴ * D := by
    simp only [H,← Matrix.sum_mul,← Matrix.mul_sum,h.2,Matrix.mul_one]
  refine ⟨H,⟨fun i => (h.1 i).conjTranspose_mul_mul_same D,t.symm ▸ q⟩,?_,t⟩
  funext i
  simp only [cut,H,← e, ← c, conjTranspose_mul, Matrix.mul_assoc]

theorem two_lifted {E : Ω → CM} (h : Circuit TwoOrders E) :
    ∃ H, FullTest H ∧ (fun i => cut (H i)) = E := by
  obtain ⟨B,M,hB,hM,e⟩ := h
  obtain ⟨D,c,n⟩ := lift_two hB
  obtain ⟨H,p,g,_⟩ := recover_cut hM e c n
  exact ⟨H,p,g⟩

/-- `allValues` is given by `{p : ℝ | ∃ (m : ℕ) (H : Fin m → Mat Triple), FullTest H ∧ S (∑ i, H
i) ∧ p = oneFisher (fun y => cut (H y)) phaseState phaseDerivative}`. -/
def allValues (S : Mat Triple → Prop) := {p : ℝ | ∃ (m : ℕ) (H : Fin m → Mat Triple),
    FullTest H ∧ S (∑ i, H i) ∧ p = oneFisher (fun y => cut (H y)) phaseState phaseDerivative}

theorem ordinary_values : allValues (fun _ => True) = valuesOf TwoOrders := by
  apply Set.Subset.antisymm
  · rintro _ ⟨m,H,h,_,rfl⟩
    rw [two_values]
    exact ⟨m,_,(full_domain h).1,(full_domain h).2,rfl⟩
  · rintro _ ⟨m,E,h,rfl⟩
    obtain ⟨H,p,e⟩ := two_lifted h
    exact ⟨m,H,p,trivial,by rw [e]⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
