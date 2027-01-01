module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime

/-!
# Running time with a budget computed from the input

A polynomial-time computation on a pair `(x, K)`, where `K` is unary, gives a machine on
`x` alone whenever `K` can be computed from `x` in binary in polynomial time. Computing
`K` and expanding it to unary are both charged to the time bound.
-/

public section
namespace Papers.arxiv_2610_40510.BitCounting

open Turing.MultiTapeTM

variable {α β : Type} {ei : α ↪ List Bool} {eo : β ↪ List Bool}

/-- A single multi-tape machine with time and space polynomial in `size`, including
the cost of writing the encoded result. -/
@[expose] def PolyTimeIn (f : α → β) (input : α ↪ List Bool) (output : β ↪ List Bool)
    (size : α → ℕ) : Prop :=
  ∃ t s, PolyBounded size t ∧ PolyBounded size s ∧
    ComputableInTimeAndSpace f input output t s

theorem with_budget {K : α → ℕ} {g : α × ℕ → β}
    (hk : ComputableInPolyTime K ei encNat)
    (hg : ComputableInPolyTime g (encPair ei encUnary) eo) :
    PolyTimeIn (fun x => g (x, K x)) ei eo (fun x => (ei x).length + K x) := by
  obtain ⟨t, s, ht, hs, h⟩ := hk.exists_computableInO
  obtain ⟨u, v, hu, hv, h'⟩ := hg.exists_computableInO
  have hcopy := ComputableInO.of_eq (encIn := ei) (encMid := ei) (f := fun x => x)
    (fun _ => rfl)
  obtain ⟨c, hc, _⟩ := h'.comp (hcopy.prod (ComputableInO.natToUnary.comp h))
  let size (x : α) := (ei x).length + K x
  have hi : PolyBounded size (fun x => (ei x).length) :=
    PolyBounded.self.mono fun _ => Nat.le_add_right _ _
  have hb : PolyBounded size K := PolyBounded.self.mono fun _ => Nat.le_add_left _ _
  have hp : PolyBounded size (fun x => (encPair ei encUnary (x, K x)).length) := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    exact (((PolyBounded.const 2).mul hi).add (.const 1)).add hb
  refine ⟨_, _, ?_, ?_, hc⟩
  · exact (PolyBounded.const c).mul (((hi.add ((ht.comp (g := id) hi).add hb)).add
      (hu.comp (g := fun x => (x, K x)) hp)).add (.const 1))
  · exact (PolyBounded.const c).mul (((hi.add ((hs.comp (g := id) hi).add hb)).add
      (hv.comp (g := fun x => (x, K x)) hp)).add (.const 1))

end Papers.arxiv_2610_40510.BitCounting
