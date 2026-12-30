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

public import Papers.quantum_learning_and_measurement.StopBridgePhaseRatios
public import Papers.quantum_learning_and_measurement.StopBridgeCapLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
noncomputable section
namespace QuantumLearning.StopBridge.Prices.Labs

open MeasurablePolicy
variable {m n : ℕ} {t : Tree} {B : Multiset ℕ} {F : Set (List ℕ)}
open CoherenceLimit
variable {L q r : ℕ}

theorem cap (q : ℕ) (hr : r < L) :
    IsGreatest (predeclared (fullSet L (q*L+r))) ((q:ℝ) * L^2 + (r:ℝ)^2) ∧
    IsGreatest (continuing (fullSet L (q*L+r)))
      (((q:ℝ)*L+r)*L - (r:ℝ) * ((L:ℝ) - r) / (q+1)) := by
  have hl : 0 < L := Nat.zero_lt_of_lt hr
  obtain ⟨t,ht⟩ := full_tree hl (q*L+r)
  obtain ⟨hs,hd⟩ := ht.exact_values hl
  rw [← StopCap.declared_eq q hr,← StopCap.stopped_eq q hr,← hs,← hd,← ht]
  exact ⟨declared t,stopped t⟩

theorem fixed_cap_achieves (hl : 0 < L) (m : ℕ) :
    gain (permutations (stock L m)) = gain (fullSet L m) := by
  obtain ⟨u,hu⟩ := stock_tree hl m
  obtain ⟨t,ht⟩ := full_tree hl m
  rw [stock_eq hu,← ht,gain_tree,gain_tree,Tree.ratio,Tree.ratio,
    (stock_exact hl hu).1,(stock_exact hl hu).2,(ht.exact_values hl).1,(ht.exact_values hl).2]

theorem cap_sup :
    IsLUB {z : ℝ | ∃ L m, 0 < L ∧ 0 < m ∧ gain (fullSet L m) = z}
      ((3 + √2) / 4) := by
  convert cap_supremum using 1
  ext x
  constructor
  · rintro ⟨l,m,hl,hm,rfl⟩
    obtain ⟨t,ht⟩ := full_tree hl m
    exact ⟨l,m,t,hl,hm,ht,by rw [← ht,gain_tree]⟩
  rintro ⟨l,m,t,hl,hm,ht,rfl⟩
  exact ⟨l,m,hl,hm,by rw [← ht,gain_tree]⟩

end QuantumLearning.StopBridge.Prices.Labs
end

end Papers.quantum_learning_and_measurement
