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

public import Papers.quantum_learning_and_measurement.ResetBridgePanelsL
public import Papers.quantum_learning_and_measurement.ResetBridgePanelsH
public import Papers.quantum_learning_and_measurement.ResetBridgePanelsC

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Propagating the seventh-block bounds back to the second block
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


/-- `markerK` is given by `factor [1,2]`. -/
def markerK : Q := factor [1,2]
/-- `reduced` has type `Q` in propagating the seventh-block bounds back to the second block. -/
def reduced : Q := markerK-(1-(spin 1).cos)*⟨1,2,by decide⟩
/-- `stopFactor` is given by `factor [4,5]*reduced`. -/
def stopFactor := factor [4,5]*reduced
/-- `goFactor` is given by `factor [1,4,1,2]`. -/
def goFactor := factor [1,4,1,2]
/-- `slope` is given by `eightPlaces 29003060`. -/
def slope := eightPlaces 29003060
/-- `limit` is given by `eightPlaces 87289950`. -/
def limit := eightPlaces 87289950
/-- `firstPlane` is given by `⟨limit+slope*(spin 23).cos,slope,0⟩`. -/
def firstPlane : Cost := ⟨limit+slope*(spin 23).cos,slope,0⟩

/-- `onStop` is given by `Tree.series pulse [4,5] (marker pulse rowL.tree rowH.tree)`. -/
def onStop := Tree.series pulse [4,5] (marker pulse rowL.tree rowH.tree)
/-- `onGo` is given by `Tree.series pulse [1,4,1,2] rowC.tree`. -/
def onGo := Tree.series pulse [1,4,1,2] rowC.tree
/-- `parent` has type `Window` in propagating the seventh-block bounds back to the second block.
-/
def parent : Window := ⟨pulse,1,4,by decide,by decide⟩
/-- `second` is given by `parent.tree onStop onGo`. -/
def second := parent.tree onStop onGo
/-- `exam` is given by `Tree.delay pulse 23 second`. -/
def exam := Tree.delay pulse 23 second

lemma markerK_val : markerK.val = pulse.k*pulse.ks 2 := by
  rw [markerK,factor_val (by simp)]
  simp [Tree.product,Angle.ks_one]

lemma reduced_val : reduced.val = mark pulse := by
  rw [reduced,Q.sub_val,Q.mul_val,Q.sub_val,Q.one,k_value (by decide),
    Angle.ks_one,markerK_val,mark,show (⟨1,2,by decide⟩ : Q).val = 1/2 by norm_num [Q.val]]
  ring

lemma reduced_pos : 0 ≤ mark pulse := by
  have h : (0:Q).le reduced = true := by decide +kernel
  rwa [Q.le_iff,Q.zero,reduced_val] at h

lemma twice_short : 2*pulse.θ ≤ Real.pi/2 := by
  simpa using (pulse_short (by decide : 2 ≤ 86)).le

theorem stop_plane (f : Cost) (hf : f ∈ stopped) :
    (f.pull stopFactor).val.Bound onStop := by
  have hb := (usable readyL (f := f) hf).1
  have h := marker_plane pulse_pos twice_short reduced_pos hb (boundL f hf) (boundH f hf)
  have he := h.series (mul_nonneg hb reduced_pos) pulse [4,5]
  rw [Face.pull_mul] at he
  rw [Cost.pull_val,stopFactor,Q.mul_val,reduced_val,factor_val (by simp)]
  exact he

theorem go_plane (f : Cost) (hf : f ∈ continued) :
    (f.pull goFactor).val.Bound onGo := by
  have hb := (usable readyC (f := f) hf).1
  rw [Cost.pull_val,goFactor,factor_val (by simp)]
  exact (boundC f hf).series hb pulse [1,4,1,2]

/-- Fields of `Card` for propagating the seventh-block bounds back to the second block: `i`, `j`,
`hA`, `hB`, `hE`. -/
structure Card where
  /-- `Card.i` has type `ℕ`. -/
  i : ℕ
  /-- `Card.j` has type `ℕ`. -/
  j : ℕ
  /-- `Card.hA` has type `ℤ`. -/
  hA : ℤ
  /-- `Card.hB` has type `ℤ`. -/
  hB : ℤ
  /-- `Card.hE` has type `ℤ`. -/
  hE : ℤ

/-- `selectStop` in propagating the seventh-block bounds back to the second block. -/
def selectStop : ℕ → Cost
  | 0 => stop₁
  | _+1 => stop₂

/-- `selectGo` in propagating the seventh-block bounds back to the second block. -/
def selectGo : ℕ → Cost
  | 0 => go₁
  | 1 => stop₁
  | _+2 => go₃

lemma selectStop_mem (n : ℕ) : selectStop n ∈ stopped := by
  cases n <;> simp [selectStop,stopped]

lemma selectGo_mem (n : ℕ) : selectGo n ∈ continued := by
  match n with
  | 0 | 1 | _+2 => simp [selectGo,continued]

/-- `Card.decode` is given by `⟨(selectStop y.i).pull stopFactor,(selectGo y.j).pull
goFactor,⟨fine y.hA,fine y.hB,fine y.hE⟩⟩`. -/
def Card.decode (y : Card) : Trio :=
  ⟨(selectStop y.i).pull stopFactor,(selectGo y.j).pull goFactor,⟨fine y.hA,fine y.hB,fine y.hE⟩⟩

/-- `testP` is given by `⟨1,4,[firstPlane],Card.decode,fun _ => true⟩`. -/
def testP : Job Card := ⟨1,4,[firstPlane],Card.decode,fun _ => true⟩

theorem fitsP : Fits testP parent onStop onGo :=
  ⟨rfl,rfl,rfl,by decide,fun y _ =>
    ⟨stop_plane _ (selectStop_mem y.i),go_plane _ (selectGo_mem y.j)⟩⟩

lemma readyP : testP.usable = true := by decide +kernel

/-- `CoversP` is given by `Span testP parent onStop onGo a b`. -/
def CoversP (a b : Q) := Span testP parent onStop onGo a b

theorem pieceP {a b : Q} (u v : Spot Card) (l : List (Spot Card))
    (he : testP.piece a b u v l = true) : CoversP a b := fitsP.piece readyP he

theorem CoversP.join {a b c : Q} (h : CoversP a b) (h' : CoversP b c) :
    CoversP a c := Span.join h h'

theorem CoversP.bound (h : CoversP 0 ⟨3, 5, by decide⟩) :
    firstPlane.val.Bound second := Span.closed h readyP _ List.mem_cons_self

end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
