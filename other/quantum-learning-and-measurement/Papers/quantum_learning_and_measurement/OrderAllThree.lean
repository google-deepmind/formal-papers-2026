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

public import Papers.quantum_learning_and_measurement.OrderBoundsDomain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strict bounds with the full independent product normalization in all three classes
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



open Metrology

theorem full_parallel : allValues noCross = valuesOf Parallel := by
  apply Set.Subset.antisymm
  · rintro _ ⟨m,H,t,h,rfl⟩
    rw [par_equal.2,← par_equal.1]
    refine ⟨m,_,(full_domain t).1,⟨(full_domain t).2,?_⟩,rfl⟩
    rw [cut_sum]
    intro i j ij
    rw [cut_entry,h _ _ ij]
  · rintro _ ⟨m,E,⟨B,M,h,hM,w⟩,rfl⟩
    obtain ⟨D,c,n,u⟩ := extend_par h
    obtain ⟨H,p,g,t⟩ := recover_cut hM w c n
    exact ⟨m,H,p,t.symm ▸ u,by rw [g]⟩

theorem full_last : allValues noLast = valuesOf HasLast := by
  apply Set.Subset.antisymm
  · rintro _ ⟨m,H,t,h,rfl⟩
    rw [fix_equal.2,← fix_equal.1]
    refine ⟨m,_,(full_domain t).1,⟨(full_domain t).2,?_⟩,rfl⟩
    rw [cut_sum]
    intro i j ij
    rw [cut_entry,h _ _ ij]
  · rintro _ ⟨m,E,⟨B,M,h,hM,w⟩,rfl⟩
    obtain ⟨D,c,n,u⟩ := extend_last h
    obtain ⟨H,p,g,t⟩ := recover_cut hM w c n
    exact ⟨m,H,p,t.symm ▸ u,by rw [g]⟩

theorem full_three_calls :
    (2113401/1000000 < sSup (allValues noCross) ∧ sSup (allValues noCross) < 2113403/1000000) ∧
    (2177865/1000000 < sSup (allValues noLast) ∧ sSup (allValues noLast) < 2177869/1000000) ∧
    (2187460/1000000 < sSup (allValues fun _ => True) ∧
      sSup (allValues fun _ => True) < 2187462/1000000) ∧
    allValues (fun _ => True) = valuesOf TwoOrders ∧
    sSup (valuesOf HasLast) < sSup (valuesOf TwoOrders) := by
  rw [full_parallel,full_last,ordinary_values]
  exact ⟨three_calls.1,three_calls.2.1,minimum_orders.2.1,rfl,minimum_orders.1⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
