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

public import Papers.quantum_learning_and_measurement.ResetBridgeCoordinates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Symmetry and homogeneity of the binary value
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram
variable {G H P Q : Gram} {p d x : ℝ}


/-- `swap` is given by `⟨G.b,G.a,G.c,G.hb,G.ha,G.hc,G.bound.trans_eq (mul_comm ..)⟩`. -/
def swap (G : Gram) : Gram :=
  ⟨G.b,G.a,G.c,G.hb,G.ha,G.hc,G.bound.trans_eq (mul_comm ..)⟩

lemma swap_swap (G : Gram) : G.swap.swap = G := rfl
lemma swap_step (G : Gram) (γ : Angle) : G.swap.step γ = (G.step γ).swap := by
  refine Gram.ext rfl rfl ?_
  change G.swap.cut γ = G.cut γ
  simp only [cut,swap,mul_comm G.b G.a]

lemma swap_keep (G : Gram) (a : Bool) : G.swap.keep a = (G.keep a).swap := by
  cases a
  · exact Gram.ext rfl rfl (congrArg Real.sqrt (mul_comm _ _))
  · rfl

lemma swap_score (G : Gram) (k : ℝ) : G.swap.score k = G.score k := by
  simp only [score,mass,swap,add_comm G.b G.a]

lemma Represents.swap (h : G.Represents p d x) : G.swap.Represents p (-d) x :=
  ⟨(add_comm _ _).trans h.1,(neg_sub G.a G.b).symm.trans (congrArg Neg.neg h.2.1),h.2.2⟩

lemma Split.swap (h : G.Split P Q) : G.swap.Split P.swap Q.swap :=
  ⟨h.right,h.left,h.cross⟩

end Gram

/-- `Plan.swap` in symmetry and homogeneity of the binary value. -/
def Plan.swap {L : ℕ} {γ : Fin L → Angle} {S : Fin L → Prop}
    (p : Plan γ S) : Plan γ S where
  live k := (p.live k).swap
  stop i := (p.stop i).swap
  first := by rw [p.first];rfl
  last := by rw [p.last];rfl
  split i := by rw [Gram.swap_step];exact (p.split i).swap
  forbidden i hi := by rw [p.forbidden i hi];rfl

namespace Tree

lemma swap_le (t : Tree) (a : Bool) (G : Gram) :
    t.value a false G ≤ t.value a false G.swap := by
  induction t generalizing G with
  | done => rw [terminal,terminal,Gram.swap_score]
  | node m next ih =>
    obtain ⟨P,p,hP,_,he⟩ := recursion m next a false G
    have h : G.swap.Parts (fun i => (P i).swap) := ⟨hP.right,hP.left,hP.cross⟩
    rw [he]
    refine le_trans ?_ (finite_labels (next := next) (p := fun i => (p i).swap)
      (a := a) (d := false) h (fun _ h' => (Bool.false_ne_true h').elim))
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [Gram.swap_keep]
    exact ih j _

theorem swap_eq (t : Tree) (a : Bool) (G : Gram) :
    t.value a false G.swap = t.value a false G := (t.swap_le a G.swap).antisymm (t.swap_le a G)

lemma scale_le (t : Tree) (a d : Bool) (G : Gram) {r : ℝ} (hr : 0 ≤ r) :
    r*t.value a d G ≤ t.value a d (G.scale r hr) := by
  induction t generalizing G with
  | done => rw [terminal,terminal,Gram.score_scale]
  | node m next ih =>
    obtain ⟨P,p,hP,hp,he⟩ := recursion m next a d G
    rw [he,Finset.mul_sum]
    refine le_trans ?_ (finite_labels (next := next) (a := a) (hP.scale hr) hp)
    apply Finset.sum_le_sum
    intro i _
    rw [after,Finset.mul_sum,after]
    apply Finset.sum_le_sum
    intro j _
    rw [Gram.keep_scale,Gram.scale_schur]
    exact ih j _

theorem scale_eq (t : Tree) (a d : Bool) (G : Gram) {r : ℝ} (hr : 0 ≤ r) :
    t.value a d (G.scale r hr) = r*t.value a d G := by
  refine le_antisymm ?_ (t.scale_le a d G hr)
  rcases hr.eq_or_lt with rfl|hp
  · rw [Gram.scale_zero,at_zero,zero_mul]
  have he : (G.scale r hp.le).scale r⁻¹ (inv_nonneg.mpr hp.le) = G :=
    Gram.ext (inv_mul_cancel_left₀ hp.ne' _) (inv_mul_cancel_left₀ hp.ne' _)
      (inv_mul_cancel_left₀ hp.ne' _)
  have hh := t.scale_le a d (G.scale r hp.le) (inv_nonneg.mpr hp.le)
  rwa [he,inv_mul_le_iff₀ hp] at hh

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
