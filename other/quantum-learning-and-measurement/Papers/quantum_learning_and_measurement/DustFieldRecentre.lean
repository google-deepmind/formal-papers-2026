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

public import Papers.quantum_learning_and_measurement.DustFieldPointwise

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Removing one body from a mixed quadrupole moment
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate

variable {ι : Type*}

/-- `aboutCentre` is given by `x i - dipole s m x / mass s m`. -/
def aboutCentre (s : Finset ι) (m x : ι → ℂ) (i : ι) :=
  x i - dipole s m x / mass s m

/-- `internalProduct` is given by `mixed s m (aboutCentre s m x) (aboutCentre s m y)`. -/
def internalProduct (s : Finset ι) (m x y : ι → ℂ) :=
  mixed s m (aboutCentre s m x) (aboutCentre s m y)

theorem internal_formula (s : Finset ι) (m x y : ι → ℂ) (hm : mass s m ≠ 0) :
    internalProduct s m x y = mixed s m x y - dipole s m x * dipole s m y / mass s m := by
  let u := dipole s m x / mass s m
  let v := dipole s m y / mass s m
  calc
    _ = mixed s m x y - dipole s m x*v - u*dipole s m y + u*v*mass s m := by
      unfold internalProduct mixed aboutCentre
      change (∑ i ∈ s, m i * (x i-u) * (y i-v)) =
        (∑ i ∈ s, m i * x i * y i) - (∑ i ∈ s, m i*x i)*v -
        u*(∑ i ∈ s, m i*y i) + u*v*(∑ i ∈ s, m i)
      rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by unfold u v; field_simp; ring

lemma centred_zero (s : Finset ι) (m x : ι → ℂ) (hm : mass s m ≠ 0) :
    dipole s m (aboutCentre s m x) = 0 := by
  unfold aboutCentre
  rw [split_dipole,div_mul_cancel₀ _ hm,sub_self]

variable [DecidableEq ι]

theorem remove_mixed (s : Finset ι) (m x y : ι → ℂ) (k : ι)
    (hk : k ∉ s) (hm : mass s m ≠ 0)
    (hx : dipole (insert k s) m x = 0) (hy : dipole (insert k s) m y = 0) :
    mixed (insert k s) m x y = internalProduct s m x y +
      (m k * mass (insert k s) m / mass s m) * x k * y k := by
  have dd (z : ι → ℂ) (h : dipole (insert k s) m z = 0) :
      dipole s m z = -(m k * z k) := by
    rw [dipole,Finset.sum_insert hk] at h
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)
  have mm : mass (insert k s) m = m k + mass s m := Finset.sum_insert hk
  rw [internal_formula _ _ _ _ hm,dd x hx,dd y hy,mm]
  unfold mixed
  rw [Finset.sum_insert hk]
  field_simp
  ring

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
