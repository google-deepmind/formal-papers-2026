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

public import Papers.quantum_learning_and_measurement.ResetBridgePanels

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The three seventh-block subtrees of the six-order experiment
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


/-- `eightPlaces` has type `Q` in the three seventh-block subtrees of the six-order experiment. -/
def eightPlaces (n : ℤ) : Q := ⟨n,100000000,by decide⟩
/-- `fine` has type `Q` in the three seventh-block subtrees of the six-order experiment. -/
def fine (n : ℤ) : Q := ⟨n,1000000000000000000,by decide⟩

/-- `stop₁` is given by `⟨eightPlaces 115588050,eightPlaces 29068036,0⟩`. -/
def stop₁ : Cost := ⟨eightPlaces 115588050,eightPlaces 29068036,0⟩
/-- `stop₂` is given by `⟨eightPlaces 115860076,eightPlaces 29335626,eightPlaces 60000⟩`. -/
def stop₂ : Cost := ⟨eightPlaces 115860076,eightPlaces 29335626,eightPlaces 60000⟩
/-- `go₁` is given by `⟨eightPlaces 115305676,eightPlaces 28777356,0⟩`. -/
def go₁ : Cost := ⟨eightPlaces 115305676,eightPlaces 28777356,0⟩
/-- `go₃` is given by `⟨eightPlaces 116444291,eightPlaces 29940077,0⟩`. -/
def go₃ : Cost := ⟨eightPlaces 116444291,eightPlaces 29940077,0⟩

/-- `stopped` is given by `[stop₁,stop₂]`. -/
def stopped := [stop₁,stop₂]
/-- `continued` is given by `[go₁,stop₁,go₃]`. -/
def continued := [go₁,stop₁,go₃]

/-- Fields of `Row` for the three seventh-block subtrees of the six-order experiment: `w`, `l`,
`r`, `planes`. -/
structure Row where
  /-- `Row.w` has type `Window`. -/
  w : Window
  /-- `Row.l` has type `List ℕ`. -/
  l : List ℕ
  /-- `Row.r` has type `List ℕ`. -/
  r : List ℕ
  /-- `Row.planes` has type `List Cost`. -/
  planes : List Cost

/-- `rowL` has type `Row` in the three seventh-block subtrees of the six-order experiment. -/
def rowL : Row := ⟨⟨pulse,65,21,by decide,by decide⟩,[9,38,86],[9,38,65],stopped⟩
/-- `rowH` has type `Row` in the three seventh-block subtrees of the six-order experiment. -/
def rowH : Row := ⟨⟨pulse,9,77,by decide,by decide⟩,[38,65,86],[9,38,65],stopped⟩
/-- `rowC` has type `Row` in the three seventh-block subtrees of the six-order experiment. -/
def rowC : Row := ⟨⟨pulse,38,27,by decide,by decide⟩,[9,65,86],[9,38,86],continued⟩

/-- Fields of `Ticket` for the three seventh-block subtrees of the six-order experiment: `fA`,
`fB`, `gA`, `gB`, `hA`, `hB`, `hE`. -/
structure Ticket where
  /-- `Ticket.fA` has type `ℤ`. -/
  fA : ℤ
  /-- `Ticket.fB` has type `ℤ`. -/
  fB : ℤ
  /-- `Ticket.gA` has type `ℤ`. -/
  gA : ℤ
  /-- `Ticket.gB` has type `ℤ`. -/
  gB : ℤ
  /-- `Ticket.hA` has type `ℤ`. -/
  hA : ℤ
  /-- `Ticket.hB` has type `ℤ`. -/
  hB : ℤ
  /-- `Ticket.hE` has type `ℤ`. -/
  hE : ℤ

/-- `Ticket.decode` is given by `⟨⟨fine y.fA,fine y.fB,0⟩,⟨fine y.gA,fine y.gB,0⟩,⟨fine y.hA,fine
y.hB,fine y.hE⟩⟩`. -/
def Ticket.decode (y : Ticket) : Trio :=
  ⟨⟨fine y.fA,fine y.fB,0⟩,⟨fine y.gA,fine y.gB,0⟩,⟨fine y.hA,fine y.hB,fine y.hE⟩⟩

namespace Row

/-- `left` is given by `Tree.chain pulse r.l`. -/
def left (r : Row) := Tree.chain pulse r.l
/-- `right` is given by `Tree.chain pulse r.r`. -/
def right (r : Row) := Tree.chain pulse r.r
/-- `tree` is given by `r.w.tree r.left r.right`. -/
def tree (r : Row) := r.w.tree r.left r.right

/-- `task` is given by `⟨r.w.J,r.w.B,r.planes,Ticket.decode,fun y => y.decode.left.tangent r.l &&
y.decode.right.tangent r.r⟩`. -/
def task (r : Row) : Job Ticket :=
  ⟨r.w.J,r.w.B,r.planes,Ticket.decode,fun y =>
    y.decode.left.tangent r.l && y.decode.right.tangent r.r⟩

/-- `Covers` is given by `Span r.task r.w r.left r.right a b`. -/
def Covers (r : Row) (a b : Q) := Span r.task r.w r.left r.right a b

theorem fits (r : Row) (he : r.w.γ = pulse) (hc : r.w.L ≤ 86)
    (hl : ∀ n ∈ r.l, n ≤ 86) (hr : ∀ n ∈ r.r, n ≤ 86) :
    Fits r.task r.w r.left r.right := by
  refine ⟨he,rfl,rfl,hc,?_⟩
  intro y hy
  change (y.decode.left.tangent r.l && y.decode.right.tangent r.r) = true at hy
  rw [Bool.and_eq_true,Cost.tangent_iff _ _ hl,Cost.tangent_iff _ _ hr] at hy
  exact ⟨hy.1.chain,hy.2.chain⟩

theorem piece {r : Row} (h : Fits r.task r.w r.left r.right) (hu : r.task.usable = true)
    {a b : Q} (u v : Spot Ticket) (l : List (Spot Ticket))
    (he : r.task.piece a b u v l = true) : r.Covers a b :=
  h.piece hu he

theorem Covers.join {r : Row} {a b c : Q} (h : r.Covers a b) (h' : r.Covers b c) :
    r.Covers a c := Span.join h h'

theorem Covers.bound {r : Row} (h : r.Covers 0 ⟨3, 5, by decide⟩)
    (hu : r.task.usable = true) (f : Cost) (hf : f ∈ r.planes) :
    f.val.Bound r.tree := Span.closed h hu f hf

end Row

lemma fitsL : Fits rowL.task rowL.w rowL.left rowL.right :=
  rowL.fits rfl (by decide) (by simp [rowL]) (by simp [rowL])

lemma fitsH : Fits rowH.task rowH.w rowH.left rowH.right :=
  rowH.fits rfl (by decide) (by simp [rowH]) (by simp [rowH])

lemma fitsC : Fits rowC.task rowC.w rowC.left rowC.right :=
  rowC.fits rfl (by decide) (by simp [rowC]) (by simp [rowC])

lemma readyL : rowL.task.usable = true := by decide +kernel
lemma readyH : rowH.task.usable = true := by decide +kernel
lemma readyC : rowC.task.usable = true := by decide +kernel

end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
