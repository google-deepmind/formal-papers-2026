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

public import Papers.quantum_learning_and_measurement.ResetBridgeDeclaration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Stopping cannot create a new perfect decision
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Tree
variable {a d : Bool} {m : Menu} {next : Fin m.L → Tree}
variable {G H : Gram} {t : Tree} {ι : Type} [Fintype ι]


theorem value_lt (t : Tree) (a d : Bool) (G : Gram)
    (ht : 0 < t.overlap) (hc : 0 < G.c) : t.value a d G < G.mass := by
  induction t generalizing G with
  | done =>
    rw [terminal]
    exact lt_of_le_of_ne (G.score_le 1) (fun h => ((G.score_perfect 1).mp h).elim
      one_ne_zero hc.ne')
  | node m next ih =>
    have hp (j) (hj : m.allowed j) := ht.trans_le ((overlap_node m next).2 j hj)
    have hf (j) (hj : m.allowed j) : 0 < factor m.γ j :=
      pos_of_mul_pos_left (hp j hj) (next j).overlap_minimum.2.1
    obtain ⟨P,p,hP,hr,he⟩ := recursion m next a d G
    have bound (i : Fin 3) : after next a d (P i) (p i) ≤ (P i).mass :=
      (Finset.sum_le_sum fun j _ => (next j).bounded a d _).trans_eq
        (((p i).mass_sum _).trans ((P i).to_keep a).mass_eq.symm)
    rw [he,← hP.relaxed.mass]
    refine Finset.sum_lt_sum (fun i _ => bound i) ?_
    obtain ⟨i,hi'⟩ : ∃ i, 0 < (P i).c := by
      by_contra! hn
      rw [hP.cross] at hc
      exact hc.not_ge (Finset.sum_nonpos fun i _ => hn i)
    refine ⟨i,Finset.mem_univ _,?_⟩
    unfold after
    rw [((P i).to_keep a).mass_eq,← (p i).mass_sum]
    refine Finset.sum_lt_sum (fun j _ => (next j).bounded _ _ _) ?_
    obtain ⟨j,hj,hj'⟩ := (p i).positive_ending m.available hf
    exact ⟨j,Finset.mem_univ _,ih j _ (pos_of_mul_pos_right (hp j hj) (factor_nonneg _ _))
      (mul_pos (hi'.trans_le ((P i).to_keep a).cross) hj')⟩

theorem perfect (t : Tree) (a d : Bool) (G : Gram) :
    t.value a d G = G.mass ↔ t.overlap = 0 ∨ G.c = 0 := by
  constructor
  · contrapose!
    exact fun h => (t.value_lt a d G (lt_of_le_of_ne t.overlap_minimum.2.1 h.1.symm)
      (lt_of_le_of_ne G.hc h.2.symm)).ne
  · intro h
    have hh := t.stopping a d G
    rw [declared,(G.score_perfect _).mpr h] at hh
    exact (t.bounded _ _ _).antisymm hh

/-- `wide` in stopping cannot create a new perfect decision. -/
def wide : Tree → Prop
  | .done => False
  | .node m next => ∃ j, m.allowed j ∧
      (Real.pi/2 ≤ width m.γ j.succ ∨ (next j).wide)

theorem zero_iff_wide (t : Tree) : t.overlap = 0 ↔ t.wide := by
  induction t with
  | done => simp [overlap,wide]
  | node m next ih =>
    rw [wide]
    obtain ⟨⟨j,hj,he⟩,hu⟩ := overlap_node m next
    constructor
    · intro h
      rw [he,mul_eq_zero,factor,capped_zero (width_nonneg _ _),ih j] at h
      exact ⟨j,hj,h⟩
    · rintro ⟨i,hi,h⟩
      have hk := hu i hi
      rw [← capped_zero (width_nonneg _ _),← ih i,← mul_eq_zero] at h
      exact (hk.trans_eq h).antisymm (node m next).overlap_minimum.2.1

theorem perfect_iff (t : Tree) (a d : Bool) :
    t.value a d prior = 1 ↔ t.wide := by
  have hm : prior.mass = 1 := by change (1/2)*1 + (1/2)*1 = (1:ℝ);norm_num
  have hc : prior.c ≠ 0 := by change (1/2)*1 ≠ (0:ℝ);norm_num
  rw [← hm,perfect,zero_iff_wide,or_iff_left hc]

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
