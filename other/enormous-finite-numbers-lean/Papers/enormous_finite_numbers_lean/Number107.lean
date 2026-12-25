module

/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

/- Source paper attribution:
Brian Mingus, "Enormous Finite Numbers in Lean",
Zenodo 25637764 (2026), DOI 10.83249/s0ay-7c70, https://zenodo.org/records/25637764, CC BY 4.0.
Adapted from https://github.com/mingusb/enormous-numbers
-/

/-!
# Record 107: Return-Law Network Definition
-/

namespace Papers.enormous_finite_numbers_lean.Record107

@[expose] public section

/- Record 107. The minimum exact deck for a family of return histories. -/

/- TaggedData.lean -/
/-! Two raw datatypes. The first stores tagged values and pairs.
The second is a labelled tree with four possible arities. No functions,
interpretation of nodes, reactions, algorithms or numbers are defined here.
The namespace keeps the original kernel names of the constructors. -/

namespace Fusion

/-- Inductive definition of `Dot`. -/
inductive Dot where
  | blank
  | space (A : Type 8)
  | point {A : Type 8} (a : A)
  | pair (x y : Dot)

/-- Inductive definition of `Shape`. -/
inductive Shape (A B C D : Type 8) where
  | atom (x : A)
  | pendant (y : B) (s : Shape A B C D)
  | bridge (z : C) (s t : Shape A B C D)
  | spray (w : D) (parts : Nat → Shape A B C D)

end Fusion

/- ReturnBase.lean -/
namespace ReturnLaw

/-- Type abbreviation `Tape`. -/
abbrev Tape := List Bool
/-- Type abbreviation `Ticket`. -/
abbrev Ticket := List Tape

/-- Definition of `words`. -/
def words : Nat → List Tape
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

/-- Definition of `heads`. -/
def heads : Tape → Nat
  | [] => 0
  | b :: bs => b.toNat + heads bs

/-- Definition of `home`. -/
def home (w : Tape) (i : Nat) : Bool :=
  decide (heads (w.take (2 * i)) = i)

/-- Definition of `report`. -/
def report (n : Nat) (w : Tape) : Tape :=
  (List.range n).map fun i => home w (i+1)

/-- Definition of `pool`. -/
def pool : List Nat → List Ticket
  | [] => [[]]
  | n :: ns =>
    (words (2*n)).flatMap fun w => (pool ns).map (report n w :: ·)

/-- Definition of `hits`. -/
def hits {α : Type} (xs : List α) (q : α → Bool) : Nat :=
  (xs.filter q).length

/-- Definition of `Exact`. -/
def Exact {α : Type} (xs ys : List α) : Prop :=
  0 < ys.length ∧ ∀ q : α → Bool, hits xs q * ys.length = hits ys q * xs.length

/-- Definition of `Feasible`. -/
def Feasible (ns : List Nat) (m : Nat) : Prop :=
  ∃ ys, Exact (pool ns) ys ∧ ys.length = m

/-- Definition of `price`. -/
noncomputable def price (ns : List Nat) : Nat := by
  classical
  exact ((List.range ((pool ns).length + 1)).find? fun m =>
    decide (Feasible ns m)).getD 0

end ReturnLaw

/- ClockFields.lean -/
namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

/-- A wire carries a value along with its type, or has no signal. -/
inductive Field.{i} where
  | dark
  | lit {A : Type i} (value : A)

/-- Type abbreviation `Signal`. -/
abbrev Signal.{i} := List Field.{i} → Field.{i}
/-- Type abbreviation `Gate`. -/
abbrev Gate.{i} := Signal.{i} → Signal.{i} → Signal.{i} → Signal.{i} → Signal.{i}

/-- Definition of `light`. -/
def light.{i,j} {X : Sort j} (x : X) : Field.{max i j} :=
  .lit (ULift.up.{i} (PLift.up x))

/-- Definition of `detect`. -/
def detect.{i,j} (X : Sort j) (y : Field.{max i j})
    (on : X → Field.{max i j}) : Field.{max i j} :=
  if h : ∃ x : X, light.{i,j} x = y then on (choose h) else .dark

/-- Definition of `fieldOf`. -/
def fieldOf.{i,j,k} (X : Sort j) (Y : Signal.{max i j (k+1)})
    (s : List Field.{max i j (k+1)})
    (on : (X → Sort k) → Field.{max i j (k+1)}) : Field.{max i j (k+1)} :=
  if h : ∃ B : X → Sort k, ∀ a, light.{max i j (k+1),k+1} (B a) =
      Y (light.{max i j (k+1),j} a :: s) then on (choose h) else .dark

/-- Definition of `window`. -/
def window.{i,j,k} (x y : Signal.{max i (j+1) (k+1) ((imax j k)+1)})
    (s : List Field.{max i (j+1) (k+1) ((imax j k)+1)})
    (on : (X : Sort j) → (X → Sort k) → Field.{max i (j+1) (k+1) ((imax j k)+1)}) :=
  detect.{max i (j+1) (k+1) ((imax j k)+1),j+1} (Sort j) (x s) fun X =>
    fieldOf.{max i (j+1) (k+1) ((imax j k)+1),j,k} X y s (on X)

-- Domain and codomain levels select gates even when the field level is fixed.

/-- Definition of `prodGate`. -/
def prodGate.{i,j,k} (_ : PUnit.{i+1}) (_ : PUnit.{j+1}) (_ : PUnit.{k+1}) :
    Gate.{max i (j+1) (k+1) ((imax j k)+1)} :=
  fun x y _ _ s => window.{i,j,k} x y s fun X Y =>
    light.{max i (j+1) (k+1) ((imax j k)+1),_} ((a : X) → Y a)

/-- Definition of `fnGate`. -/
def fnGate.{i,j,k} (_ : PUnit.{i+1}) (_ : PUnit.{j+1}) (_ : PUnit.{k+1}) :
    Gate.{max i (j+1) (k+1) ((imax j k)+1)} :=
  fun x y b _ s => window.{i,j,k} x y s fun X Y =>
    if h : ∃ f : (a : X) → Y a, ∀ a, light.{max i (j+1) (k+1) ((imax j k)+1),k} (f a) =
        b (light.{max i (j+1) (k+1) ((imax j k)+1),j} a :: s)
    then light.{max i (j+1) (k+1) ((imax j k)+1),_} (choose h) else .dark

/-- Definition of `feedGate`. -/
def feedGate.{i,j,k} (_ : PUnit.{i+1}) (_ : PUnit.{j+1}) (_ : PUnit.{k+1}) :
    Gate.{max i (j+1) (k+1) ((imax j k)+1)} :=
  fun x y f t s => window.{i,j,k} x y s fun X Y =>
    detect.{max i (j+1) (k+1) ((imax j k)+1),_} ((a : X) → Y a) (f s) fun g =>
    detect.{max i (j+1) (k+1) ((imax j k)+1),j} X (t s) fun a =>
    light.{max i (j+1) (k+1) ((imax j k)+1),k} (g a)

end
end ReturnLaw.Clock

/- ClockNetwork.lean -/
namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

/-- Definition of `constant`. -/
def constant.{i,j} {A : Sort j} (a : A) : Signal.{max i j} := fun _ => light.{i,j} a

/-- Definition of `tip`. -/
def tip.{i} : Signal.{i} := fun e => e.headD .dark
/-- Definition of `advance`. -/
def advance.{i} : Gate.{i} := fun p _ _ _ e => p e.tail

/-- Record structure for `Kit`. -/
structure Kit.{i} where
  /-- Initial signal wires. -/
  seeds : List Signal.{i}
  /-- Four-input signal gates available at each layer. -/
  gates : List Gate.{i}

/-- Every ordered choice of four inputs receives a distinct place. -/
def cross (gs : List Gate.{u}) (xs : List Signal.{u}) : List Signal.{u} :=
  gs.flatMap fun g => xs.flatMap fun a => xs.flatMap fun b =>
    xs.flatMap fun c => xs.map fun d => g a b c d

/-- Definition of `network`. -/
def network (K : Kit.{u}) : Nat → List Signal.{u}
  | 0 => tip :: K.seeds
  | k+1 => let xs := network K k
           xs ++ cross (advance :: K.gates) xs

/-- Definition of `duration`. -/
def duration.{i} (f : Signal.{i+1}) : Nat :=
  if h : ∃ n : Nat, light.{i+1,1} n = f [] then choose h else 0

/-- Definition of `lengths`. -/
def lengths.{i} (K : Kit.{i+1}) (n : Nat) := (network K n).map duration

end
end ReturnLaw.Clock

/- ClockPalette.lean -/
namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z

/-! The palette is closed across a rectangle of universe levels.
A sort gate, a function gate and an application gate are available
for every ordered choice of a domain and a fibre. -/


/-- Definition of `trio`. -/
def trio.{i,j} (_ : PUnit.{i+1}) (_ : PUnit.{j+1}) :
    List Gate.{max 16 (i+1) (j+1) ((imax i j)+1)} :=
  [prodGate.{16,i,j} .unit .unit .unit, fnGate.{16,i,j} .unit .unit .unit,
   feedGate.{16,i,j} .unit .unit .unit]

/-- Definition of `row`. -/
def row.{i} (_ : PUnit.{i+1}) : List (List Gate.{max 16 (i+1)}) :=
  [trio.{i,0} .unit .unit,
   trio.{i,1} .unit .unit,
   trio.{i,2} .unit .unit,
   trio.{i,3} .unit .unit,
   trio.{i,4} .unit .unit,
   trio.{i,5} .unit .unit,
   trio.{i,6} .unit .unit,
   trio.{i,7} .unit .unit,
   trio.{i,8} .unit .unit,
   trio.{i,9} .unit .unit,
   trio.{i,10} .unit .unit,
   trio.{i,11} .unit .unit,
   trio.{i,12} .unit .unit,
   trio.{i,13} .unit .unit,
   trio.{i,14} .unit .unit,
   trio.{i,15} .unit .unit]

/-- Definition of `grid`. -/
def grid : List (List (List Gate.{16})) :=
  [row.{0} .unit, row.{1} .unit, row.{2} .unit, row.{3} .unit,
   row.{4} .unit, row.{5} .unit, row.{6} .unit, row.{7} .unit,
   row.{8} .unit, row.{9} .unit, row.{10} .unit, row.{11} .unit,
   row.{12} .unit, row.{13} .unit, row.{14} .unit, row.{15} .unit]

/-- Definition of `basics`. -/
def basics : List Signal.{16} :=
  [constant.{16,_} (Sort 0),
   constant.{16,_} (Sort 1),
   constant.{16,_} (Sort 2),
   constant.{16,_} (Sort 3),
   constant.{16,_} (Sort 4),
   constant.{16,_} (Sort 5),
   constant.{16,_} (Sort 6),
   constant.{16,_} (Sort 7),
   constant.{16,_} (Sort 8),
   constant.{16,_} (Sort 9),
   constant.{16,_} (Sort 10),
   constant.{16,_} (Sort 11),
   constant.{16,_} (Sort 12),
   constant.{16,_} (Sort 13),
   constant.{16,_} (Sort 14),
   constant.{16,_} (Nat),
   constant.{16,_} (Bool),
   constant.{16,_} (Int),
   constant.{16,_} (Unit),
   constant.{16,_} (Empty),
   constant.{16,_} (True),
   constant.{16,_} (False),
   constant.{16,_} (true),
   constant.{16,_} (false),
   constant.{16,_} (()),
   constant.{16,_} (0),
   constant.{16,_} (1),
   constant.{16,_} (2),
   constant.{16,_} (Nat.succ),
   constant.{16,_} (Nat.pred),
   constant.{16,_} (Nat.add),
   constant.{16,_} (Nat.mul),
   constant.{16,_} (Nat.sub),
   constant.{16,_} (Nat.div),
   constant.{16,_} (Nat.mod),
   constant.{16,_} (Nat.pow),
   constant.{16,_} (Nat.le),
   constant.{16,_} (Nat.lt),
   constant.{16,_} ((max : Nat → Nat → Nat)),
   constant.{16,_} ((min : Nat → Nat → Nat)),
   constant.{16,_} (List.range),
   constant.{16,_} ((fun l : List Nat => l.sum)),
   constant.{16,_} (And),
   constant.{16,_} (Or),
   constant.{16,_} (Not),
   constant.{16,_} (Iff),
   constant.{16,_} (Decidable),
   constant.{16,_} (Classical.propDecidable),
   constant.{16,_} (@Decidable.decide),
   constant.{16,_} (Fusion.Dot),
   constant.{16,_} (Fusion.Dot.blank),
   constant.{16,_} (Fusion.Dot.space),
   constant.{16,_} (@Fusion.Dot.point),
   constant.{16,_} (Fusion.Dot.pair),
   constant.{16,_} (@Fusion.Shape),
   constant.{16,_} (@Fusion.Shape.atom),
   constant.{16,_} (@Fusion.Shape.pendant),
   constant.{16,_} (@Fusion.Shape.bridge),
   constant.{16,_} (@Fusion.Shape.spray)]

end
end ReturnLaw.Clock

/- ClockBasis.lean -/
namespace ReturnLaw.Clock
open Classical
noncomputable section
universe u v w z


/-- Definition of `unaryBasis`. -/
def unaryBasis.{i} (_ : PUnit.{i+1}) : List Signal.{max 16 (i+3)} :=
  [constant.{max 16 (i+3),_} (@List.{i}),
   constant.{max 16 (i+3),_} (@List.nil.{i}),
   constant.{max 16 (i+3),_} (@List.cons.{i}),
   constant.{max 16 (i+3),_} (@List.append.{i}),
   constant.{max 16 (i+3),_} (@List.length.{i}),
   constant.{max 16 (i+3),_} (@List.headD.{i}),
   constant.{max 16 (i+3),_} (@List.tail.{i}),
   constant.{max 16 (i+3),_} (@List.flatten.{i}),
   constant.{max 16 (i+3),_} (@List.reverse.{i}),
   constant.{max 16 (i+3),_} (@List.replicate.{i}),
   constant.{max 16 (i+3),_} (@List.drop.{i}),
   constant.{max 16 (i+3),_} (@List.take.{i}),
   constant.{max 16 (i+3),_} (@List.filter.{i}),
   constant.{max 16 (i+3),_} (@List.getD.{i}),
   constant.{max 16 (i+3),_} (@Option.{i}),
   constant.{max 16 (i+3),_} (@Option.none.{i}),
   constant.{max 16 (i+3),_} (@Option.some.{i}),
   constant.{max 16 (i+3),_} (@Option.getD.{i}),
   constant.{max 16 (i+3),_} (@List.Mem.{i}),
   constant.{max 16 (i+3),_} (@Eq.{i+1}),
   constant.{max 16 (i+3),_} (@Eq.refl.{i+1}),
   constant.{max 16 (i+3),_} (@Exists.{i+1}),
   constant.{max 16 (i+3),_} (@Classical.choose.{i+1}),
   constant.{max 16 (i+3),_} (@ite.{i+1}),
   constant.{max 16 (i+3),_} (@dite.{i+1}),
   constant.{max 16 (i+3),_} (@cast.{i+1}),
   constant.{max 16 (i+3),_} (@Subtype.{i+1}),
   constant.{max 16 (i+3),_} (@Subtype.mk.{i+1}),
   constant.{max 16 (i+3),_} (@Subtype.val.{i+1}),
   constant.{max 16 (i+3),_} (@Nat.rec.{i+1}),
   constant.{max 16 (i+3),_} (@Nat.strongRecOn.{i+1}),
   constant.{max 16 (i+3),_} (@Fusion.Dot.casesOn.{i+1}),
   constant.{max 16 (i+3),_} (fun (A : Type i) (l : List A) (j : Nat) (a : A) => (l[j]?).getD a),
   constant.{max 16 (i+3),_} (fun (A : Type i) (a : A) (l : List A) => a ∈ l)]

/-- Definition of `logic`. -/
def logic : List Signal.{16} :=
  [constant.{16,_} (@Eq.{0}),
   constant.{16,_} (@Eq.refl.{0}),
   constant.{16,_} (@Exists.{0}),
   constant.{16,_} (@Classical.choose.{0}),
   constant.{16,_} (@ite.{0}),
   constant.{16,_} (@dite.{0}),
   constant.{16,_} (@cast.{0}),
   constant.{16,_} (@Subtype.{0}),
   constant.{16,_} (@Subtype.mk.{0}),
   constant.{16,_} (@Subtype.val.{0}),
   constant.{16,_} (@Nat.rec.{0}),
   constant.{16,_} (@Nat.strongRecOn.{0}),
   constant.{16,_} (@Fusion.Dot.casesOn.{0})]

/-- Definition of `binaryBasis`. -/
def binaryBasis.{i,j} (_ : PUnit.{i+1}) (_ : PUnit.{j+1}) :
    List Signal.{max 16 (i+2) (j+2)} :=
  [constant.{max 16 (i+2) (j+2),_} (@ULift.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@ULift.up.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@ULift.down.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.mk.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.fst.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Prod.snd.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sum.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sum.inl.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sum.inr.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.mk.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.fst.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@Sigma.snd.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@List.map.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@List.flatMap.{i,j}),
   constant.{max 16 (i+2) (j+2),_} (@List.foldl.{i,j})]

/-- Definition of `singles`. -/
def singles : List (List Signal.{16}) :=
  [logic,unaryBasis.{0} .unit,
   unaryBasis.{1} .unit,
   unaryBasis.{2} .unit,
   unaryBasis.{3} .unit,
   unaryBasis.{4} .unit,
   unaryBasis.{5} .unit,
   unaryBasis.{6} .unit,
   unaryBasis.{7} .unit,
   unaryBasis.{8} .unit,
   unaryBasis.{9} .unit,
   unaryBasis.{10} .unit,
   unaryBasis.{11} .unit,
   unaryBasis.{12} .unit,
   unaryBasis.{13} .unit]

/-- Definition of `group`. -/
def group.{i} (_ : PUnit.{i+1}) : List (List Signal.{max 16 (i+2)}) :=
  [binaryBasis.{i,0} .unit .unit,
   binaryBasis.{i,1} .unit .unit,
   binaryBasis.{i,2} .unit .unit,
   binaryBasis.{i,3} .unit .unit,
   binaryBasis.{i,4} .unit .unit,
   binaryBasis.{i,5} .unit .unit,
   binaryBasis.{i,6} .unit .unit,
   binaryBasis.{i,7} .unit .unit,
   binaryBasis.{i,8} .unit .unit,
   binaryBasis.{i,9} .unit .unit,
   binaryBasis.{i,10} .unit .unit,
   binaryBasis.{i,11} .unit .unit,
   binaryBasis.{i,12} .unit .unit,
   binaryBasis.{i,13} .unit .unit]

/-- Definition of `doubles`. -/
def doubles : List (List (List Signal.{16})) :=
  [group.{0} .unit, group.{1} .unit, group.{2} .unit, group.{3} .unit,
   group.{4} .unit, group.{5} .unit, group.{6} .unit, group.{7} .unit,
   group.{8} .unit, group.{9} .unit, group.{10} .unit, group.{11} .unit,
   group.{12} .unit, group.{13} .unit]

/-- Definition of `palette`. -/
def palette : Kit.{16} :=
  ⟨basics ++ singles.flatten ++ doubles.flatten.flatten, grid.flatten.flatten⟩

end
end ReturnLaw.Clock

/- ColorReturnLaw.lean -/
namespace ReturnLaw
noncomputable section

/-- Give each network output its own walk, even when two lengths agree. -/
def survey (height : Nat) : Nat :=
  price (Clock.lengths Clock.palette height)

/-- A depth for each unsigned 64-bit word. -/
def first := survey (2^64)

end
end ReturnLaw

namespace TreeColors

/-- Give the second network one level per ticket of a minimum first sample. -/
noncomputable def hundredSeventhEntry : Nat := ReturnLaw.survey ReturnLaw.first

end TreeColors

end

end Papers.enormous_finite_numbers_lean.Record107
