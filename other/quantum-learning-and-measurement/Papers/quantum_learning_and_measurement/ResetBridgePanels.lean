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

public import Papers.quantum_learning_and_measurement.ResetBridgeRationalFaces

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A verified interval checker for any two-ending subtree
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


/-- Fields of `Trio` for A verified interval checker for any two-ending subtree: `left`, `right`,
`support`. -/
structure Trio where
  /-- `Trio.left` has type `Cost`. -/
  left : Cost
  /-- `Trio.right` has type `Cost`. -/
  right : Cost
  /-- `Trio.support` has type `Cost`. -/
  support : Cost

/-- Fields of `Job` for A verified interval checker for any two-ending subtree: `short`, `extra`,
`planes`, `read`, `legal`. -/
structure Job (α : Type) where
  /-- `Job.short` has type `ℕ`. -/
  short : ℕ
  /-- `Job.extra` has type `ℕ`. -/
  extra : ℕ
  /-- `Job.planes` has type `List Cost`. -/
  planes : List Cost
  /-- `Job.read` has type `α → Trio`. -/
  read : α → Trio
  /-- `Job.legal` has type `α → Bool`. -/
  legal : α → Bool

/-- Fields of `Spot` for A verified interval checker for any two-ending subtree: `atQ`, `data`. -/
structure Spot (α : Type) where
  /-- `Spot.atQ` has type `Q`. -/
  atQ : Q
  /-- `Spot.data` has type `α`. -/
  data : α

variable {α : Type} {J : Job α} {w : Window} {A B : Tree} {a b c : Q} {u v : Spot α}

/-- `Cost.ready` has type `Bool` in A verified interval checker for any two-ending subtree. -/
def Cost.ready (f : Cost) : Bool :=
  (0:Q).le f.B && (0:Q).le f.E && (1:Q).le (f.due 1 (⟨3,5,by decide⟩ : Q).x)

/-- `Job.usable` is given by `J.planes.all Cost.ready`. -/
def Job.usable (J : Job α) := J.planes.all Cost.ready

/-- `Job.good` has type `Bool` in A verified interval checker for any two-ending subtree. -/
def Job.good (J : Job α) (u : Spot α) : Bool :=
  let R := J.read u.data
  J.legal u.data && R.left.dual R.right R.support J.extra

/-- `Job.margin` is given by `J.planes.all fun f => f.charge (J.read u.data).support J.short a b
u.atQ`. -/
def Job.margin (J : Job α) (a b : Q) (u : Spot α) :=
  J.planes.all fun f => f.charge (J.read u.data).support J.short a b u.atQ

/-- `Job.interval` is given by `(0:Q).le u.atQ && u.atQ.lt v.atQ && v.atQ.lt 1 && J.margin u.atQ
v.atQ u && J.margin u.atQ v.atQ v`. -/
def Job.interval (J : Job α) (u v : Spot α) :=
  (0:Q).le u.atQ && u.atQ.lt v.atQ && v.atQ.lt 1 &&
    J.margin u.atQ v.atQ u && J.margin u.atQ v.atQ v

/-- `Job.chain` in A verified interval checker for any two-ending subtree. -/
def Job.chain (J : Job α) (b : Q) (u : Spot α) : List (Spot α) → Bool
  | [] => J.good u && u.atQ.eq b
  | v::l => J.good u && J.interval u v && J.chain b v l

/-- `Job.piece` is given by `u.atQ.eq a && J.chain b u (v::l)`. -/
def Job.piece (J : Job α) (a b : Q) (u v : Spot α) (l : List (Spot α)) : Bool :=
  u.atQ.eq a && J.chain b u (v::l)

/-- Fields of `Fits` for A verified interval checker for any two-ending subtree: `phase`, `early`,
`later`, `count`, `valid`. -/
structure Fits (J : Job α) (w : Window) (A B : Tree) : Prop where
  /-- `Fits.phase` has type `w.γ = pulse`. -/
  phase : w.γ = pulse
  /-- `Fits.early` has type `J.short = w.J`. -/
  early : J.short = w.J
  /-- `Fits.later` has type `J.extra = w.B`. -/
  later : J.extra = w.B
  /-- `Fits.count` has type `w.L ≤ 86`. -/
  count : w.L ≤ 86
  /-- `Fits.valid` in A verified interval checker for any two-ending subtree. -/
  valid : ∀ y, J.legal y = true →
    (J.read y).left.val.Bound A ∧ (J.read y).right.val.Bound B

/-- `Span` is given by `∀ f ∈ J.planes, f.val.Covers (w.tree A B) a.val b.val`. -/
def Span (J : Job α) (w : Window) (A B : Tree) (a b : Q) : Prop :=
  ∀ f ∈ J.planes, f.val.Covers (w.tree A B) a.val b.val

lemma Span.join (h : Span J w A B a b) (h' : Span J w A B b c) :
    Span J w A B a c := fun f hf => (h f hf).join (h' f hf)

lemma usable {f : Cost} (h : J.usable = true) (hf : f ∈ J.planes) :
    0 ≤ f.val.B ∧ 0 ≤ f.val.E ∧ 1 ≤ f.val.amount 1 1 (X (3/5)) := by
  have hh := List.all_eq_true.mp h f hf
  have he : (⟨3,5,by decide⟩ : Q).val = 3/5 := by norm_num [Q.val]
  simp only [Cost.ready,Bool.and_eq_true,Q.le_iff,Q.zero,Q.one,Cost.due_val,Q.x_val,he,
    and_assoc] at hh
  exact hh

lemma Fits.margin (h : Fits J w A B) (h₀ : 0 ≤ b.val) (h₁ : b.val < 1)
    (hg : J.good u = true) (hm : J.margin a b u = true) (f : Cost) (hf : f ∈ J.planes) :
    f.val.Margin (w.tree A B) a.val b.val u.atQ.val := by
  have hj := w.lt.le.trans h.count
  have hb : w.B ≤ 86 := (Nat.le_add_left _ _).trans h.count
  have ha := List.all_eq_true.mp hm f hf
  have hc := Cost.charge_le (h.early.trans_le hj) h₀ h₁ ha
  simp only [Job.good,Bool.and_eq_true,Cost.dual_iff] at hg
  obtain ⟨hl,hr⟩ := h.valid u.data hg.1
  rw [h.early,← h.phase] at hc
  have hd := hg.2
  rw [h.later,← h.phase] at hd
  exact hd.margin hl hr (by rw [h.phase]; exact (pulse_short hb).le) hc

lemma Fits.interval (h : Fits J w A B) (hu : J.usable = true)
    (h₁ : J.good u = true) (h₂ : J.good v = true) (hi : J.interval u v = true) :
    Span J w A B u.atQ v.atQ := by
  simp only [Job.interval,Bool.and_eq_true,Q.le_iff,Q.lt_iff,Q.zero,Q.one,and_assoc] at hi
  obtain ⟨ha,hb,hc,hl,hr⟩ := hi
  intro f hf
  have hp := ha.trans hb.le
  exact Face.segment (usable hu hf).1 ha hb hc
    (h.margin hp hc h₁ hl f hf) (h.margin hp hc h₂ hr f hf)

lemma Fits.chain (h : Fits J w A B) (hu : J.usable = true)
    {l : List (Spot α)} (he : J.chain b u (v::l) = true) :
    Span J w A B u.atQ b := by
  induction l generalizing u v with
  | nil =>
    simp only [Job.chain,Bool.and_eq_true,Q.eq_iff] at he
    obtain ⟨⟨h₁,hi⟩,h₂,hv⟩ := he
    intro f hf
    rw [← hv]
    exact h.interval hu h₁ h₂ hi f hf
  | cons z l ih =>
    rw [Job.chain,Bool.and_eq_true,Bool.and_eq_true] at he
    have hv := he.2
    rw [Job.chain,Bool.and_eq_true,Bool.and_eq_true] at hv
    exact (h.interval hu he.1.1 hv.1.1 he.1.2).join (ih he.2)

theorem Fits.piece (h : Fits J w A B) (hu : J.usable = true)
    {l : List (Spot α)} (he : J.piece a b u v l = true) :
    Span J w A B a b := by
  rw [Job.piece,Bool.and_eq_true,Q.eq_iff] at he
  intro f hf
  rw [← he.1]
  exact h.chain hu he.2 f hf

theorem Span.closed (h : Span J w A B 0 ⟨3, 5, by decide⟩) (hu : J.usable = true)
    (f : Cost) (hf : f ∈ J.planes) : f.val.Bound (w.tree A B) := by
  obtain ⟨ha,hb,hc⟩ := usable hu hf
  have he := h f hf
  rw [Q.zero,show (⟨3,5,by decide⟩ : Q).val = 3/5 by norm_num [Q.val]] at he
  exact Face.complete ha hb he hc

end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
