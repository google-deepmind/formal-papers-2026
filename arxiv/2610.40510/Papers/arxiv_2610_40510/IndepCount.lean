module

/-
Formalization of Lemma 4.28 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ProfileMoments
public import Papers.arxiv_2610_40510.IndepRate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Independent sets in a regular pairing

A marked vertex is a selected member of the set. Counting Boolean markings
handles loops and multiple edges directly. The equivalent half-edge criterion
lets us read off the constraints on the oriented edge counts.
-/

public section
namespace Papers.arxiv_2610_40510

open Finset
open scoped Finset Papers.arxiv_2610_40510

variable {d n k : ℕ}

namespace IndepMoment

/-- Independent vertex markings of size `k` in the multigraph of a pairing. -/
@[expose] noncomputable def marked (g : RegPairing d n) (k : ℕ) : Finset (Fin n → Bool) :=
  open scoped Classical in
  univ.filter fun σ : Fin n → Bool =>
    #(univ.filter fun v : Fin n => σ v = true) = k ∧
    ∀ e ∈ pairingEdges g,
      Sym2.lift ⟨fun x y : RegHalfEdge d n => ¬ (σ x.1 = true ∧ σ y.1 = true),
        fun _ _ => propext (not_congr and_comm)⟩ e

lemma mem_marked {g : RegPairing d n} {σ : Fin n → Bool} :
    σ ∈ marked g k ↔ #(univ.filter fun v => σ v = true) = k ∧
      ∀ h : RegHalfEdge d n, ¬ (σ h.1 = true ∧ σ (g h).1 = true) := by
  classical
  simp only [marked, mem_filter, mem_univ, true_and]
  refine and_congr_right fun _ => ⟨fun h x => ?_, fun h e he => ?_⟩
  · exact h _ (mem_pairingEdges_iff.mpr ⟨x, rfl⟩)
  · obtain ⟨x, rfl⟩ := mem_pairingEdges_iff.mp he
    exact h x

/-- Assignments with a given integer spin profile. -/
@[expose] def fiber {m : ℕ} (g : RegPairing d n)
    (p : (Fin m → ℕ) × (Fin m → Fin m → ℕ)) : Finset (Fin n → Fin m) :=
  univ.filter fun σ => spinProfile σ g = p

lemma edge_positive {m : ℕ} (g : RegPairing d n) (σ : Fin n → Fin m) (i j : Fin m) :
    0 < (spinProfile σ g).2 i j ↔ ∃ h : RegHalfEdge d n, σ h.1 = i ∧ σ (g h).1 = j := by
  simp only [spinProfile, halfEdgeEdgeCount, card_pos, Finset.Nonempty, mem_filter,
    mem_univ, true_and]

/-- Pair type, ordered as neither, first only, second only, both. -/
@[expose] def code : Bool → Bool → Fin 4
  | false, false => 0
  | true, false => 1
  | false, true => 2
  | true, true => 3

/-- Encode two Boolean markings at every vertex. -/
@[expose] def encode (z : (Fin n → Bool) × (Fin n → Bool)) (v : Fin n) : Fin 4 :=
  code (z.1 v) (z.2 v)

private lemma code_inj {a b c e : Bool} (h : code a b = code c e) : a = c ∧ b = e := by
  cases a <;> cases b <;> cases c <;> cases e <;> simp_all [code]

lemma encode_injective (n : ℕ) : Function.Injective (encode (n := n)) := by
  intro z w he
  have h v := code_inj (show code (z.1 v) (z.2 v) = code (w.1 v) (w.2 v) from congrFun he v)
  exact Prod.ext (funext fun v => (h v).1) (funext fun v => (h v).2)

private lemma code_allowed {a b c e : Bool} (ha : ¬(a = true ∧ c = true))
    (hb : ¬(b = true ∧ e = true)) : allowed (code a b) (code c e) := by
  cases a <;> cases b <;> cases c <;> cases e <;> simp_all [code, allowed]

lemma marked_allowed {g : RegPairing d n} {z : (Fin n → Bool) × (Fin n → Bool)}
    (hz : z ∈ marked g k ×ˢ marked g k) {i j : Fin 4}
    (he : 0 < (spinProfile (encode z) g).2 i j) : allowed i j := by
  obtain ⟨h1, h2⟩ := mem_product.mp hz
  obtain ⟨h, rfl, rfl⟩ := (edge_positive _ _ _ _).mp he
  exact code_allowed ((mem_marked.mp h1).2 h) ((mem_marked.mp h2).2 h)

end IndepMoment

/-- Number `N_n(α)` of independent sets of size `⌊α n⌋` in the multigraph of a `d`-regular
pairing `g` (Section 4.5, Lemma 4.28). -/
@[expose] noncomputable def indepSetSizeCount {d n : ℕ} (g : RegPairing d n) (α : ℝ) : ℕ :=
  #(IndepMoment.marked g (Nat.floor (α * (n : ℝ))))

end Papers.arxiv_2610_40510
