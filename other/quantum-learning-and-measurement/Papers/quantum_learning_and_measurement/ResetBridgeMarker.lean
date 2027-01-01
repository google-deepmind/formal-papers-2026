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

public import Papers.quantum_learning_and_measurement.ResetBridgeFixedPlane

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two marker durations can themselves be chosen by stopping
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P Q : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


/-- `mark` is given by `γ.k*γ.ks 2-(1-γ.k)/2`. -/
def mark (γ : Angle) := γ.k*γ.ks 2-(1-γ.k)/2

lemma marker_le (γ : Angle) (hc : 0 < 1 - γ.k) {p h : ℝ}
    (hp : 0 ≤ p) (hh : p ≤ h + (1 - γ.k)) (hz : 0 ≤ h) (he : h ≤ p) :
    γ.k*γ.s*Real.sqrt (p^2-h^2) ≤ γ.s^2*h+(1-γ.k)/2 := by
  let e := 1-γ.k
  let r := Real.sqrt (p^2-h^2)
  have hu : r^2 ≤ 2*e*h+e^2 := by
    rw [show r^2 = p^2-h^2 from Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hz he 2))]
    change p ≤ h+e at hh
    linarith only [pow_le_pow_left₀ hp hh 2]
  change 0 < e at hc
  change γ.k*γ.s*r ≤ γ.s^2*h+e/2
  apply le_of_mul_le_mul_left _ hc
  linarith only [sq_nonneg (γ.s*r-γ.k*e),mul_le_mul_of_nonneg_left hu (sq_nonneg γ.s),
    congrArg (fun x => x*e^2) γ.unit]

lemma double_angle (hl : 2 * γ.θ ≤ Real.pi / 2) : γ.ks 2 = γ.k^2-γ.s^2 := by
  rw [Angle.ks,capped,Nat.cast_ofNat,min_eq_right hl,Angle.k,Angle.s,
    show 2*γ.θ=γ.θ+γ.θ by ring,Real.cos_add,sq,sq]

theorem marker_overlap (hγ : 0 < γ.θ) (hl : 2 * γ.θ ≤ Real.pi / 2)
    (h : (Three.window γ).opening.Split P Q) :
    mark γ ≤ γ.ks 2 * P.c + γ.k * (Q.step γ).c := by
  have hp := Three.legal_of_split h
  have he := marker_le γ (Three.deficit_pos hγ) hp.pos
    (show Q.weight ≤ γ.k-P.c+(1-γ.k) by linarith only [hp.short]) hp.live hp.long
  have hcut := (le_max_right 0 ((γ.k-P.c)*γ.k-
    Real.sqrt (Q.weight^2-(γ.k-P.c)^2)*γ.s)).trans (Three.mean_cut h)
  change mark γ ≤ γ.ks 2*P.c + γ.k*Q.cut γ
  rw [mark,double_angle hl]
  linarith only [he,mul_le_mul_of_nonneg_left hcut γ.hk]

/-- `marker` is given by `(Three.window γ).tree (Tree.delay γ 2 L) (Tree.delay γ 1 H)`. -/
def marker (γ : Angle) (L H : Tree) :=
  (Three.window γ).tree (Tree.delay γ 2 L) (Tree.delay γ 1 H)

theorem marker_plane {f : Face} {L H : Tree}
    (hγ : 0 < γ.θ) (hl : 2 * γ.θ ≤ Real.pi / 2) (hm : 0 ≤ mark γ)
    (hf : 0 ≤ f.B) (hL : f.Bound L) (hH : f.Bound H) :
    (f.pull (mark γ)).Bound (marker γ L H) := by
  let w := Three.window γ
  refine Face.lift (m := w.menu) (next := w.next (Tree.delay γ 2 L) (Tree.delay γ 1 H))
    (mul_nonneg hf hm) ?_
  intro G hr hG
  obtain ⟨p,he⟩ := Tree.ray_max (m := w.menu)
    (w.next (Tree.delay γ 2 L) (Tree.delay γ 1 H)) false hr hG
  obtain ⟨hs,ht⟩ := w.path_split p
  rw [he,w.after_eq _ _ _ _ p,Gram.keep_rank_one false hr,ht]
  refine (add_le_add (hL.delay hf γ 2 _) (hH.delay hf γ 1 _)).trans ?_
  let S := p.stop w.early
  let T := p.live w.early.succ
  change (f.pull (γ.ks 2)).fee (G.schur S) + (f.pull (γ.ks 1)).fee (G.schur (T.step γ)) ≤ _
  have hh := marker_overlap hγ hl (P := S) (Q := T) hs
  have ha : S.a+T.a=1 := hs.left.symm
  have hb : S.b+T.b=1 := hs.right.symm
  have hk := mul_le_mul_of_nonneg_left hh (mul_nonneg hf G.hc)
  simp only [Face.fee,Face.amount,Face.pull,Gram.mass,Gram.link,Gram.bias,Gram.schur,
    Gram.step,γ.ks_one] at hk ⊢
  linarith only [hk,congrArg (fun x => f.A*G.a*x) ha,congrArg (fun x => f.A*G.b*x) hb,
    congrArg (fun x => f.E*G.a*x) ha,congrArg (fun x => f.E*G.b*x) hb]

end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
