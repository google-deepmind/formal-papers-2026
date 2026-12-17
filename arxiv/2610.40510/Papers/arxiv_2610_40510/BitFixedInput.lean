module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BitCountingTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Fixed rational parameters in the counting corollaries

Specializing the three-input machine to one rational model parameter gives a
machine with just two binary inputs, the adjacency matrix and the accuracy.
The accuracy can be given either as an arbitrary rational or as a binary
integer `R` requesting error `1/R`. The latter gives the bound polynomial
in `n + R` without any term for the length of an arbitrary rational.
-/

public section
namespace Papers.arxiv_2610_40510

open Turing.MultiTapeTM BitCounting

namespace BitCounting

/-- Polynomial-time preprocessing for a size bound that also charges a precision.
The size must cover both the original input and the transformed budget. -/
theorem PolyTimeIn.precomp {α β γ : Type} {ei : α ↪ List Bool} {em : β ↪ List Bool}
    {eo : γ ↪ List Bool} {f : β → γ} {g : α → β} {L : α → ℕ} {K : β → ℕ}
    (hf : PolyTimeIn f em eo K) (hg : ComputableInPolyTime g ei em)
    (hL : PolyBounded L (fun x => (ei x).length))
    (hK : PolyBounded L (fun x => K (g x))) : PolyTimeIn (f ∘ g) ei eo L := by
  obtain ⟨t, s, ht, hs, h⟩ := hf
  obtain ⟨u, v, hu, hv, h'⟩ := hg.exists_computableInO
  have hfs : ComputableInO f em eo t (fun x => t x + s x) :=
    .of_bounds h 1 (fun _ => by omega) (fun _ => by omega) fun x => by
      have := h.length_le x
      omega
  obtain ⟨c, hc, _⟩ := hfs.comp h'
  exact ⟨_, _, (PolyBounded.const c).mul (((hu.comp (g := id) hL).add
      (ht.comp (g := g) hK)).add (.const 1)),
    (PolyBounded.const c).mul (((hv.comp (g := id) hL).add
      ((ht.add hs).comp (g := g) hK)).add (.const 1)), hc⟩

lemma precision_reciprocal (R : ℕ) : precision (1 / (R : ℚ)) = R := by
  simp [precision]

end BitCounting

namespace FPTASTime

variable {f : List Bool → ℚ → ℚ → ℚ}

private theorem fixed_encode {α : Type} (z : ℚ) {enc : α ↪ List Bool} {ε : α → ℚ}
    (hε : ComputableInPolyTime ε enc encRat) :
    ComputableInPolyTime (fun x : List Bool × α => (x.1, z, ε x.2))
      (encPair encBits enc) encInstance := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encBits enc)
  have hz : ComputableInPolyTime (fun _ : List Bool × α => z)
      (encPair encBits enc) encRat := .const z
  exact hid.fst'.prod (hz.prod (hε.comp hid.snd'))

private theorem fixed_input {α : Type} (hf : FPTASTime f) (z : ℚ)
    {enc : α ↪ List Bool} {ε : α → ℚ} {B : α → ℕ}
    (hε : ComputableInPolyTime ε enc encRat)
    (hlen : ∀ x, (enc x).length ≤ B x) (hpre : ∀ x, precision (ε x) ≤ B x) :
    PolyTimeIn (fun x : List Bool × α => f x.1 z (ε x.2)) (encPair encBits enc) encRat
      (fun x => gOrder x.1 + B x.2) := by
  let L (x : List Bool × α) := gOrder x.1 + B x.2
  have hN : PolyBounded L (fun x => gOrder x.1) :=
    PolyBounded.self.mono fun _ => Nat.le_add_right _ _
  have hB : PolyBounded L (fun x => B x.2) :=
    PolyBounded.self.mono fun _ => Nat.le_add_left _ _
  have hA : PolyBounded L (fun x => x.1.length) :=
    ((hN.add (.const 1)).pow 2).mono fun x => (Nat.lt_succ_sqrt' x.1.length).le
  have hi : PolyBounded L (fun x => (encPair encBits enc x).length) := by
    simp only [length_encPair, encBits_apply]
    exact (((PolyBounded.const 2).mul hA).add (.const 1)).add (hB.mono fun x => hlen x.2)
  have hg := fixed_encode z hε
  unfold FPTASTime at hf
  have hC : PolyBounded L (fun x => (encInstance (x.1, z, ε x.2)).length) :=
    hg.polyBounded_length.comp (g := id) hi
  have hP : PolyBounded L (fun x => precision (ε x.2)) := hB.mono fun x => hpre x.2
  have result := hf.precomp hg hi (hC.add hP)
  exact result

/-- Freeze the rational model parameter and retain the binary rational accuracy. -/
theorem fixed (hf : FPTASTime f) (z : ℚ) :
    PolyTimeIn (fun x : List Bool × ℚ => f x.1 z x.2) (encPair encBits encRat) encRat
      (fun x => gOrder x.1 + ((encRat x.2).length + precision x.2)) :=
  fixed_input hf z (ε := id) (B := fun e => (encRat e).length + precision e)
    ComputableInPolyTime.id' (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_left _ _)

private theorem reciprocal_pt :
    ComputableInPolyTime (fun R : ℕ => 1 / (R : ℚ)) encNat encRat :=
  ComputableInPolyTime.rat_div' (input := encNat)
    (left := fun _ : ℕ => (1 : ℚ)) (right := fun n : ℕ => (n : ℚ))
    (ComputableInPolyTime.const 1) ComputableInPolyTime.rat_natCast

/-- For binary reciprocal precision `R`, time and space are polynomial in `n+R`.
The bound holds for every bit matrix, irrespective of the zero-free event. -/
theorem fixed_reciprocal (hf : FPTASTime f) (z : ℚ) :
    PolyTimeIn (fun x : List Bool × ℕ => f x.1 z (1 / (x.2 : ℚ))) (encPair encBits encNat) encRat
      (fun x => gOrder x.1 + x.2) := by
  refine fixed_input hf z (B := id) (enc := encNat) (ε := fun R : ℕ => 1 / (R : ℚ))
    reciprocal_pt (fun R => ?_) (fun R => (precision_reciprocal R).le)
  simpa only [encNat_apply, Nat.size_eq_bits_len, id_eq] using Nat.size_le_self R

end FPTASTime
end Papers.arxiv_2610_40510
