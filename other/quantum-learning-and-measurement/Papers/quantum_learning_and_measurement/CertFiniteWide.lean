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

public import Papers.quantum_learning_and_measurement.CertFiniteEnclose

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite common compression with no matrix-dependent choice of the plane
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)

omit [DecidableEq D] in
theorem enclose (F G : Matrix D T ℂ) (hf : Fᴴ * F = 1) (hg : Gᴴ * G = 1)
    (hj : 2 * Fintype.card T ≤ Fintype.card J)
    (hd : Fintype.card J ≤ Fintype.card D) :
    ∃ V : Matrix D J ℂ, Vᴴ*V=1 ∧ ∀ A : Mat D, ‖Fᴴ*A*G‖ ≤ ‖Vᴴ*A*V‖ := by
  classical
  obtain ⟨P,he,hl,hr⟩ := shared_plane F G hj hd
  obtain ⟨V,hv,h⟩ := realize_plane P he
  exact ⟨V,hv,inside hf hg (fixes_plane hv (fun x => h _ (hl x)))
    (fixes_plane hv (fun x => h _ (hr x)))⟩

theorem wide (hk : 2 ≤ Fintype.card J) (hd : Fintype.card J ≤ Fintype.card D) :
    ∃ V : Draw D × Draw D → Matrix D J ℂ, (∀ s, (V s)ᴴ*V s = 1) ∧
    ∀ A : Mat D, Often (16/169) (fun s =>
      dim J / (9*dim D) * ‖A‖ ≤ ‖(V s)ᴴ*A*V s‖) := by
  let T := Fin (Fintype.card J / 2)
  have ht : Fintype.card T = Fintype.card J / 2 := Fintype.card_fin _
  let : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  let : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F,h,g⟩ := flat_columns (D := D) (T := T) (by omega)
  have hn : 2*Fintype.card T ≤ Fintype.card J := by omega
  choose V hv he using fun s : Draw D × Draw D =>
    enclose (frame F s.1) (frame F s.2) (frame_gram g _) (frame_gram g _) hn hd
  refine ⟨V,hv,fun A => (two_sides h A).mono fun s hs => ?_⟩
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hs.trans (he s A))
  have hi : dim J ≤ 3*dim T := by unfold dim; exact_mod_cast (by omega :
    Fintype.card J ≤ 3*Fintype.card T)
  have hh := dim_pos (n := D)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hi hh.le]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
