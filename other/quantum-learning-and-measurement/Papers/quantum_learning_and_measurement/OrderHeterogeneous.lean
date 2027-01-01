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

public import Papers.quantum_learning_and_measurement.OrderControlled

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two orders reproduce the whole finite law for three independently set phase channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



open Metrology
variable {Ω : Type} [Fintype Ω]

theorem sum_mirror (E : Ω → CM) :
    ∑ i, mirror (E i) = mirror (∑ i, E i) := by
  ext i j
  simp only [mirror,reflect,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.submatrix_apply,Matrix.transpose_apply,Finset.smul_sum,← Finset.sum_add_distrib]

theorem two_simulation {E : Ω → CM} (he : Realizes E jointRaw) :
    Circuit TwoOrders (fun i => mirror (E i)) := by
  have hn : Normal (∑ i, E i) := he.2
  have h : Normal (mirror (∑ i, E i)) := by
    apply (normal_iff _).mpr
    intro x y z hx hy hz
    rw [eval_mirror]
    exact (normal_iff _).mp hn x y z hx hy hz
  have hp := Matrix.posSemidef_sum Finset.univ (fun i _ => he.1 i)
  obtain ⟨B,hb,g⟩ := make_two (mirror_psd hp) h (mirror_symm _)
  have := normalized_nonempty hn
  rw [← sum_mirror] at g
  obtain ⟨M,hM,hm⟩ := realize_split (fun i => mirror_psd (he.1 i)) g
  exact ⟨B,M,hb,hM,hm⟩

theorem heterogeneous (H : Ω → Mat (Ix × Ix)) (p : ∀ i, (H i).PosSemidef)
    (n : ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
      ((∑ i, H i)*ordinary (state3 x y z)).trace = 1) :
    ∃ B M, TwoOrders B ∧ Observable M ∧ ∀ i (x y z : ℂ),
      (M i * (B * state3 x y z * Bᴴ)).trace = (H i * ordinary (state3 x y z)).trace := by
  obtain ⟨B,M,c,h,e⟩ := full_output (two_simulation (compressed_three H p n))
  refine ⟨B,M,c,h,fun i x y z => ?_⟩
  rw [e,eval_mirror,cut_law,eval3]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
