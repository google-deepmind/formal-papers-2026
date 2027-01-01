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

public import Papers.quantum_learning_and_measurement.StopBridgeSpread

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}


variable {a : Counter p} {k j l : ℕ} {ks : List ℕ}
open Filter Topology

theorem any (p : ℕ) (ks : List ℕ) :
    ∃ f, IsGreatest {z | ∃ ls : List ℕ, ls.Perm ks ∧ precision p ls = z} f ∧
    (Real.sqrt p + supply p ks)^2 + deficit p ks - p ≤ f ∧
    f ≤ (supply p ks + Real.sqrt (deficit p ks))^2 := by
  have hex : ks.permutations.toFinset.Nonempty := ⟨ks,by simp⟩
  obtain ⟨ls,hm,hs⟩ := Finset.exists_max_image _ (precision p) hex
  have hl := List.mem_permutations.mp (List.mem_toFinset.mp hm)
  refine ⟨_,⟨⟨ls,hl,rfl⟩,?_⟩,?_,?_⟩
  · rintro z ⟨ts,ht,rfl⟩
    exact hs _ (List.mem_toFinset.mpr (List.mem_permutations.mpr ht))
  · obtain ⟨ts,ht,hd⟩ := descending_order ks
    rw [← supply_perm ht,← deficit_perm ht]
    exact (spread_lower p hd).trans
      (hs _ (List.mem_toFinset.mpr (List.mem_permutations.mpr ht)))
  rw [← supply_perm hl,← deficit_perm hl]
  exact spread_upper _ _

theorem normalized_lower (h : ks.Pairwise (· ≥ ·)) (hs : 0 < supply p ks) :
    1 ≤ precision p ks / supply p ks ^ 2 := by
  rw [one_le_div (by positivity)]
  have hu := pow_le_pow_left₀ hs.le
    (le_add_of_nonneg_left (a:=supply p ks) (Real.sqrt_nonneg p)) 2
  linarith only [hu,deficit_ge p ks,spread_lower p h]

theorem normalized_upper (hs : 0 < supply p ks) :
    precision p ks / supply p ks ^ 2 ≤
      (1 + (supply p ks / Real.sqrt (((ks.length:ℝ)+1)*p))⁻¹)^2 := by
  have hd := Real.sqrt_le_sqrt (deficit_le p ks)
  have he := (spread_upper p ks).trans (pow_le_pow_left₀
    (add_nonneg hs.le (Real.sqrt_nonneg _)) (add_le_add_right hd _) 2)
  rw [inv_div]
  nth_rw 1 [← div_self hs.ne']
  rw [← add_div,div_pow]
  exact div_le_div_of_nonneg_right he (sq_nonneg _)

theorem decreasing_limit {R : ℕ → ℕ} {s : ℕ → List ℕ}
    (hs : ∀ᶠ n in atTop, (s n).Pairwise (· ≥ ·))
    (h : Tendsto (fun n =>
      supply (R n) (s n) / Real.sqrt ((((s n).length : ℝ) + 1) * R n)) atTop atTop) :
    Tendsto (fun n => precision (R n) (s n) / supply (R n) (s n)^2) atTop (𝓝 1) := by
  have hp : ∀ᶠ n in atTop, 0 < supply (R n) (s n) := by
    filter_upwards [h.eventually_gt_atTop 0] with n hn
    exact lt_of_not_ge fun he => hn.not_ge
      (div_nonpos_of_nonpos_of_nonneg he (Real.sqrt_nonneg _))
  have hu := ((tendsto_const_nhds (x:=(1:ℝ))).add h.inv_tendsto_atTop).pow 2
  simp only [add_zero,one_pow] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hp,hs] with n hn hh
    exact normalized_lower hh hn
  filter_upwards [hp] with n hn
  exact normalized_upper hn

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
