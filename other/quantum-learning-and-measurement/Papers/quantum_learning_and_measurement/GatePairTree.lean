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

public import Papers.quantum_learning_and_measurement.GatePairDecision
public import Papers.quantum_learning_and_measurement.GatePairDeclared
public import Papers.quantum_learning_and_measurement.GatePairSurvive
public import Papers.quantum_learning_and_measurement.GatePairThree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite trees of permitted durations

Each nonterminal history specifies the angles, allowed endings and
next history for every duration. Forbidden durations are filled by
zero-mass paths. The recursion depends on no other gate data.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

/-- Fields of `Menu` for finite trees of permitted durations: `L`, `γ`, `permitted`, `available`. -/
structure Menu where
  /-- `Menu.L` has type `ℕ`. -/
  L : ℕ
  /-- `Menu.γ` has type `Fin L → Angle`. -/
  γ : Fin L → Angle
  /-- The set of durations that may be used in a test. -/
  permitted : Set (Fin L)
  /-- There is at least one permissible duration. -/
  available : ∃ j, j ∈ permitted

/-- Membership in the set of permissible durations, in predicate form. -/
def Menu.allowed (m : Menu) (j : Fin m.L) : Prop := j ∈ m.permitted

/-- Abbreviation for `Plan m.γ m.allowed`. -/
abbrev Menu.Path (m : Menu) := Plan m.γ m.allowed

/-- Tree in finite trees of permitted durations. -/
inductive Tree where
  | done
  | node (m : Menu) (next : Fin m.L → Tree)

/-- Abbreviation for `Gram → ℝ → Prop`. -/
abbrev Reward := Gram → ℝ → Prop

/-- The choices after a single instruction. The first mode flag permits
an archive, the second requires a declaration before the block starts. -/
def Continue (a d : Bool) (m : Menu) (K : Fin m.L → Reward) : Reward :=
  fun G v => ∃ (p : m.Path) (w : Fin m.L → ℝ), Restrict d m.allowed p.stop ∧
    (∀ j, K j ((G.keep a).schur (p.stop j)) (w j)) ∧ v = ∑ j, w j

/-- `Round` is given by `fun G v => ∃ (P : Fin 3 → Gram) (w : Fin 3 → ℝ), G.Parts P ∧ (∀ i, F (P
i) (w i)) ∧ v = ∑ i, w i`. -/
def Round (F : Reward) : Reward :=
  fun G v => ∃ (P : Fin 3 → Gram) (w : Fin 3 → ℝ),
    G.Parts P ∧ (∀ i, F (P i) (w i)) ∧ v = ∑ i, w i

/-- `Tree.returns` in finite trees of permitted durations. -/
def Tree.returns (a d : Bool) : Tree → Reward
  | .done => fun G v => v = G.score 1
  | .node m next => Round (Continue a d m (fun j => (next j).returns a d))

/-- Fields of `Good` for finite trees of permitted durations: `possible`, `nonneg`, `bound`,
`scale`. -/
structure Good (F : Reward) : Prop where
  /-- `Good.possible` has type `∀ G, ∃ v, F G v`. -/
  possible : ∀ G, ∃ v, F G v
  /-- `Good.nonneg` has type `∀ {G v}, F G v → 0 ≤ v`. -/
  nonneg : ∀ {G v}, F G v → 0 ≤ v
  /-- `Good.bound` has type `∀ {G v}, F G v → v ≤ G.mass`. -/
  bound : ∀ {G v}, F G v → v ≤ G.mass
  /-- `Good.scale` has type `∀ {G v x} (hx : 0 ≤ x), F G v → F (G.scale x hx) (x*v)`. -/
  scale : ∀ {G v x} (hx : 0 ≤ x), F G v → F (G.scale x hx) (x*v)

namespace Good

variable {F : Reward} {m : Menu} {K : Fin m.L → Reward}

theorem family (h : Good F) : Gram.Family F := by
  obtain ⟨v,hv⟩ := h.possible 0
  have he := (h.nonneg hv).antisymm ((h.bound hv).trans_eq (zero_add 0))
  exact ⟨he.symm ▸ hv,h.bound,h.scale⟩

theorem round (h : Good F) : Good (Round F) := by
  constructor
  · intro G
    let P : Fin 3 → Gram := fun i => if i = 0 then G else 0
    choose v hv using fun i => h.possible (P i)
    exact ⟨_,P,v,Gram.Parts.single G 0,hv,rfl⟩
  · rintro _ _ ⟨P,w,_,hw,rfl⟩
    exact Finset.sum_nonneg fun i _ => h.nonneg (hw i)
  · rintro _ _ ⟨P,w,hP,hw,rfl⟩
    exact (Finset.sum_le_sum fun i _ => h.bound (hw i)).trans_eq hP.relaxed.mass
  · rintro _ _ x hx ⟨P,w,hP,hw,rfl⟩
    exact ⟨_,fun i => x*w i,hP.scale hx,fun i => h.scale hx (hw i),Finset.mul_sum ..⟩

theorem next (a d : Bool) (h : ∀ j, Good (K j)) : Good (Continue a d m K) := by
  constructor
  · intro G
    obtain ⟨j,hj⟩ := m.available
    let p := declare m.γ hj
    choose w hw using fun i => (h i).possible ((G.keep a).schur (p.stop i))
    exact ⟨_,p,w,declared_restrict m.γ hj d,hw,rfl⟩
  · rintro _ _ ⟨p,w,_,hw,rfl⟩
    exact Finset.sum_nonneg fun i _ => (h i).nonneg (hw i)
  · rintro G _ ⟨p,w,_,hw,rfl⟩
    exact (Finset.sum_le_sum fun i _ => (h i).bound (hw i)).trans_eq
      ((p.mass_sum _).trans (G.to_keep a).mass_eq.symm)
  · rintro _ _ x hx ⟨p,w,hp,hw,rfl⟩
    refine ⟨p,fun i => x*w i,hp,fun i => ?_,Finset.mul_sum ..⟩
    rw [Gram.keep_scale,Gram.scale_schur]
    exact (h i).scale hx (hw i)

end Good

theorem Tree.good (t : Tree) (a d : Bool) : Good (t.returns a d) := by
  induction t with
  | done =>
    rw [returns]
    exact ⟨fun _ => ⟨_,rfl⟩,fun {G _} h => h.symm ▸ G.score_nonneg _,
      fun {G _} h => h.trans_le (G.score_le _),
      fun {G v _} hx hv => (congrArg (_ * ·) hv).trans (G.score_scale _ hx).symm⟩
  | node m next ih =>
    rw [returns]
    exact (Good.next a d ih).round

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
