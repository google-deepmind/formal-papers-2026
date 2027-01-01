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

public import Papers.quantum_learning_and_measurement.DustFieldSum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two ways to remove the centre of mass
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


variable {ι : Type*}

/-- `mass` is given by `∑ i ∈ s, m i`. -/
def mass (s : Finset ι) (m : ι → ℂ) := ∑ i ∈ s, m i
/-- `dipole` is given by `∑ i ∈ s, m i * z i`. -/
def dipole (s : Finset ι) (m z : ι → ℂ) := ∑ i ∈ s, m i * z i
/-- `quad` is given by `∑ i ∈ s, m i * (z i)^2`. -/
def quad (s : Finset ι) (m z : ι → ℂ) := ∑ i ∈ s, m i * (z i)^2
/-- `pair` is given by `m i * m j * (z i-z j)^2`. -/
def pair (m z : ι → ℂ) (i j : ι) := m i * m j * (z i-z j)^2

theorem split_origin (s : Finset ι) (m z : ι → ℂ) (a : ℂ) :
    quad s m (fun i => z i-a) = quad s m z - 2*a*dipole s m z + a^2*mass s m := by
  unfold quad dipole mass
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem split_dipole (s : Finset ι) (m z : ι → ℂ) (a : ℂ) :
    dipole s m (fun i => z i-a) = dipole s m z - a*mass s m := by
  unfold dipole mass
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pair_total (s : Finset ι) (m z : ι → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, pair m z i j) =
      2*(mass s m*quad s m z - dipole s m z ^2) := by
  have hr (i : ι) : (∑ j ∈ s, pair m z i j) =
      m i * (quad s m z - 2*z i*dipole s m z + z i ^2*mass s m) := by
    rw [← split_origin]
    unfold quad
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold pair
    ring
  have hp : (fun i => m i * (quad s m z - 2*z i*dipole s m z + z i ^2*mass s m)) =
      (fun i => m i * quad s m z - (m i*z i)*(2*dipole s m z) +
        (m i*z i^2)*mass s m) := by funext i; ring
  simp only [hr]
  change (∑ i ∈ s, (fun i => m i * (quad s m z - 2*z i*dipole s m z + z i ^2*mass s m)) i) = _
  rw [hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,
    ← Finset.sum_mul]
  unfold quad mass dipole
  ring

theorem centered_pairs (s : Finset ι) (m z : ι → ℂ) (h : mass s m ≠ 0) :
    quad s m (fun i => z i-dipole s m z / mass s m) =
      (∑ i ∈ s, ∑ j ∈ s, pair m z i j)/(2*mass s m) := by
  rw [pair_total,split_origin]
  field_simp
  ring

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
