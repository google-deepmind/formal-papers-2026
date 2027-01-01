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

public import Papers.quantum_learning_and_measurement.ResetBridgeGraph

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The attained Bellman recursion

An arbitrary finite instruction alphabet cannot improve upon three
labels. Passing to smaller overlap is always favorable.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Tree
variable {a d : Bool} {m : Menu} {next : Fin m.L → Tree}
variable {G H : Gram} {t : Tree} {ι : Type} [Fintype ι]


theorem nonnegative (t : Tree) (a d : Bool) (G : Gram) : 0 ≤ t.value a d G :=
  (t.good a d).nonneg (t.attains a d G).1

theorem bounded (t : Tree) (a d : Bool) (G : Gram) : t.value a d G ≤ G.mass :=
  (t.good a d).bound (t.attains a d G).1

theorem at_zero (t : Tree) (a d : Bool) : t.value a d 0 = 0 :=
  ((t.bounded a d _).trans_eq (zero_add _)).antisymm (t.nonnegative a d _)

theorem terminal (a d : Bool) (G : Gram) : done.value a d G = G.score 1 :=
  (done.attains a d G).1

/-- `after` is given by `∑ j, (next j).value a d ((G.keep a).schur (p.stop j))`. -/
def after (next : Fin m.L → Tree) (a d : Bool) (G : Gram) (p : m.Path) : ℝ :=
  ∑ j, (next j).value a d ((G.keep a).schur (p.stop j))

theorem after_return (next : Fin m.L → Tree) (G : Gram) {p : m.Path}
    (hp : Restrict d m.allowed p.stop) :
    Continue a d m (fun j => (next j).returns a d) G (after next a d G p) :=
  ⟨p,_,hp,fun j => ((next j).attains a d _).1,rfl⟩

theorem finite_labels {P : ι → Gram} {p : ι → m.Path}
    (h : G.Parts P) (hp : ∀ i, Restrict d m.allowed (p i).stop) :
    ∑ i, after next a d (P i) (p i) ≤ (node m next).value a d G := by
  have hf : Good (Continue a d m (fun j => (next j).returns a d)) :=
    Good.next _ _ fun j => (next j).good _ _
  obtain ⟨Q,w,hq,hw,he⟩ := hf.family.three P _ h (fun i => after_return next (P i) (hp i))
  exact he.trans (((node m next).attains a d G).2 ⟨Q,w,hq,hw,rfl⟩)

theorem recursion (m : Menu) (next : Fin m.L → Tree) (a d : Bool) (G : Gram) :
    ∃ (P : Fin 3 → Gram) (p : Fin 3 → m.Path), G.Parts P ∧
      (∀ i, Restrict d m.allowed (p i).stop) ∧
      (node m next).value a d G = ∑ i, after next a d (P i) (p i) := by
  obtain ⟨P,w,hP,hw,he⟩ := ((node m next).attains a d G).1
  choose p v hp hv he' using hw
  refine ⟨P,p,hP,hp,le_antisymm (he.trans_le ?_) (finite_labels hP hp)⟩
  refine Finset.sum_le_sum fun i _ => (he' i).trans_le ?_
  exact Finset.sum_le_sum fun j _ => ((next j).attains _ _ _).2 (hv i j)

theorem single {p : m.Path} (hp : Restrict d m.allowed p.stop) :
    after next a d G p ≤ (node m next).value a d G := by
  have h : G.Parts (fun _ : Unit => G) := by constructor <;> simp
  simpa using finite_labels (next := next) (a := a) (p := fun _ => p) h (fun _ => hp)

theorem better (t : Tree) (a d : Bool) (h : G.Covers H) :
    t.value a d H ≤ t.value a d G := by
  induction t generalizing G H with
  | done => rw [terminal,terminal];exact h.score _
  | node m next ih =>
    obtain ⟨P,p,hP,hp,he⟩ := recursion m next a d H
    obtain ⟨R,hr,hR⟩ := (hP.relaxed.pre h).exact_split
    rw [he]
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      ih j (((hR i).keep a).schur (Gram.Covers.refl _))).trans
        (finite_labels (p := p) hr hp)

theorem arbitrary {P : ι → Gram} {p : ι → m.Path} (h : G.Relaxed P)
    (hp : ∀ i, Restrict d m.allowed (p i).stop) :
    ∑ i, after next a d (P i) (p i) ≤ (node m next).value a d G := by
  obtain ⟨R,hr,hR⟩ := h.exact_split
  refine le_trans ?_ (finite_labels (p := p) hr hp)
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (next j).better a d (((hR i).keep a).schur (Gram.Covers.refl _))

theorem storage (t : Tree) (a d : Bool) (G : Gram) :
    t.value false d G ≤ t.value a d G := by
  induction t generalizing G with
  | done => rw [terminal,terminal]
  | node m next ih =>
    obtain ⟨P,p,hP,hp,he⟩ := recursion m next false d G
    rw [he]
    refine le_trans ?_ (finite_labels (p := p) hP hp)
    have hk (H : Gram) : (H.keep a).Covers (H.keep false) := by
      cases a
      · exact .refl _
      · exact H.to_keep false
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (ih j _).trans ((next j).better a d ((hk _).schur (Gram.Covers.refl _)))

theorem stopping (t : Tree) (a d : Bool) (G : Gram) :
    t.value a true G ≤ t.value a d G := by
  induction t generalizing G with
  | done => rw [terminal,terminal]
  | node m next ih =>
    obtain ⟨P,p,hP,hp,he⟩ := recursion m next a true G
    rw [he]
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ih j _).trans
      (finite_labels (p := p) hP fun i _ => hp i rfl)

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
