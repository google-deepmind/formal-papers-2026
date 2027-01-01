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

public import Papers.quantum_learning_and_measurement.ResetBridgeThree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Three-call maximum in both storage models, including perfect separation
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


theorem Legal.realize (h : Legal γ p s) :
    ∃ S T, (window γ).opening.Split S T ∧
      (window γ).objective [2] [1] S T = result γ p s := by
  let S := Gram.common h.stop h.short
  let T := Gram.common h.live h.long
  have he : (window γ).opening.Split S T := by
    refine ⟨?_,?_,?_⟩
    · change (1:ℝ) = (1-p)+p
      ring
    · change (1:ℝ) = (1-p)+p
      ring
    · rw [opening]
      change γ.k = s + (γ.k-s)
      ring
  refine ⟨S,T,he,?_⟩
  have hw : T.weight = p := by
    change (p+p)/2 = p
    ring
  have hc : T.cut γ = cut γ p (γ.k-s) := by
    rw [cut,sq p]
    rfl
  rw [objective he,hw,hc]
  rfl

theorem maximum (γ : Angle) (a : Bool) :
    IsGreatest {x | ∃ p s, Legal γ p s ∧ result γ p s = x}
      ((tree γ).value a false Tree.prior) := by
  have h := (window γ).root_maximum [2] [1] a
  have hu (p s) (hp : Legal γ p s) : result γ p s ≤ (tree γ).value a false Tree.prior :=
    h.2 hp.realize
  constructor
  · obtain ⟨S,T,hs,he⟩ := h.1
    have hp := legal_of_split hs
    exact ⟨T.weight,S.c,hp,(hu _ _ hp).antisymm (he.symm.trans_le (mean_bound hs))⟩
  · rintro _ ⟨p,s,hp,rfl⟩
    exact hu _ _ hp

theorem same (γ : Angle) (a b : Bool) :
    (tree γ).value a false Tree.prior = (tree γ).value b false Tree.prior :=
  (maximum γ a).unique (maximum γ b)

theorem below (h : γ.θ ≤ Real.pi / 4) (a : Bool) :
    IsGreatest {x | ∃ p s, p ∈ Set.Icc (0:ℝ) 1 ∧
      s ∈ Set.Icc (max 0 (γ.k-p)) (min γ.k (1-p)) ∧
      Real.sqrt ((1-p)^2 - (Real.cos (2*γ.θ)*s)^2) +
      Real.sqrt (p^2 - (γ.k*cut γ p (γ.k-s))^2) = x}
      ((tree γ).value a false Tree.prior) := by
  have he : γ.ks 2 = Real.cos (2*γ.θ) := by
    rw [Angle.ks,capped,Nat.cast_ofNat,min_eq_right (by linarith)]
  simpa only [legal_iff,result,he,and_assoc] using maximum γ a

lemma overlap (γ : Angle) : (tree γ).overlap = γ.k * γ.ks 2 := by
  let w := window γ
  let A := Tree.chain γ [2]
  let B := Tree.chain γ [1]
  have hA : A.overlap = γ.ks 2 := by
    simp [A,Tree.chain,Tree.series_overlap,Tree.product,Tree.overlap]
  have hB : B.overlap = γ.k := by
    simp [B,Tree.chain,Tree.series_overlap,Tree.product,Tree.overlap,γ.ks_one]
  obtain ⟨i,hi,he⟩ := (Tree.overlap_node w.menu (w.next A B)).1
  refine he.trans ?_
  have hf (j : Fin w.L) : factor w.menu.γ j = γ.ks (j.val+1) := by
    have hh := Tree.repeated_width (m := w.menu) (γ := γ) (fun _ => rfl) j
    exact congrArg capped (hh.trans (by rw [Nat.cast_add_one]))
  change i = w.early ∨ i = w.late at hi
  rcases hi with rfl|rfl
  · rw [hf,w.early_succ]
    have h' : w.next A B w.early = A := ite_eq_left rfl
    rw [h',hA,show w.J = 1 from rfl,γ.ks_one]
  · rw [hf,w.late_succ]
    have h' : w.next A B w.late = B := by
      rw [Window.next,ite_eq_right w.ordered.ne',ite_eq_left rfl]
    rw [h',hB,show w.L = 2 from rfl,mul_comm]

theorem perfect (h : Real.pi / 4 ≤ γ.θ) (a d : Bool) :
    (tree γ).value a d Tree.prior = 1 := by
  have he : γ.ks 2 = 0 := by
    rw [Angle.ks,Nat.cast_ofNat]
    exact (capped_zero (by linarith [γ.nonneg])).mpr (by linarith)
  have hh := (tree γ).stopping a d Tree.prior
  rw [Tree.declared_contrast,overlap,he] at hh
  exact ((tree γ).sine_upper a d |>.trans (Real.sin_le_one _)).antisymm (by simpa using hh)

end Three
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
