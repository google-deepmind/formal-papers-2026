module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2612_09406.Moves

/-!
# The setting of the proof by contradiction

The interfaces between the sections of the proof of Theorem 1.1 of `arXiv:2612.09406v1`.

* `Setting G d`: `G` is a strongly connected oriented graph of minimum outdegree `d ≥ 1` in which
  every path has order at most `2d`, and the theorem holds (on every vertex subset) for all
  smaller degrees. This is the situation of Section 3 ("take the least failing degree `d` ...
  choose a component with no outgoing arc").
* `Threshold G d a F W`: the threshold `a`, the reserved set `F` of order-`a` cycles and the
  support `W` of a largest legal system outside `F` (Section 3).
* `Prefix G d a W P σ h k b p`: the chosen witness system on `W` (path `P` ending at `h`, spare
  cycles `σ`), the lower bound `k` on legal path orders on `W`, the excess `b = |P| - k`, and the
  (`0`-indexed) position `p` of the return from `h` closing the cycle `J` (Section 4).
* `CommonDeg G d a U A Y`: the degree hypothesis of Lemma 6.1 (Claim 5.1).
* `Spares G d a b U A Y σ`: the spare cycles `σ` on `U` and the two sets of starts `A`, `Y`
  together with the size bounds of Section 5.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The standing hypotheses of the proof by contradiction (Section 3): `G` is a strongly
connected oriented graph of minimum outdegree `d ≥ 1`, every directed path has order at most
`2d`, and every vertex subset of minimum outdegree `d' < d` has a path of order `2d' + 1`. -/
structure Setting (G : Digraph V) [DecidableRel G.Adj] (d : ℕ) : Prop where
  oriented : G.IsOriented
  one_le : 1 ≤ d
  nonempty : Nonempty V
  conn : ∀ x y, Relation.ReflTransGen G.Adj x y
  deg : ∀ x, d ≤ #(univ.filter (G.Adj x))
  short : ∀ P : List V, G.IsDirectedPath P → P.length ≤ 2 * d
  ih : ∀ d' < d, ∀ T : Finset V, T.Nonempty → (∀ x ∈ T, d' ≤ #(T.filter (G.Adj x))) →
    ∃ P : List V, G.IsDirectedPath P ∧ (∀ x ∈ P, x ∈ T) ∧ 2 * d' + 1 ≤ P.length

/-- The outcome of Section 3: the threshold `a`, the reserved set `F` (a union of vertex-disjoint
cycles of order `a`), and the support `W` of a legal system outside `F` whose ends keep all their
outneighbors in `W`. -/
structure Threshold (G : Digraph V) [DecidableRel G.Adj] (d a : ℕ) (F W : Finset V) :
    Prop where
  three_le : 3 ≤ a
  add_two_le : a + 2 ≤ d
  legal : ∀ s : Sys V, s.Valid G → LongCycles a s.cyc → #s.supp ≤ 2 * d
  cycF : ∃ τ : Perm V, IsArcPerm G τ ∧ τ.support = F ∧ ∀ x ∈ F, #(τ.cycleOf x).support = a
  F_nonempty : F.Nonempty
  disj : Disjoint W F
  sysW : ∃ s : Sys V, s.Valid G ∧ LongCycles a s.cyc ∧ s.supp = W
  heads : ∀ s : Sys V, s.Valid G → LongCycles a s.cyc → s.supp = W →
    ∀ w, s.path.getLast? = some w → ∀ y, G.Adj w y → y ∈ W
  noCover : ∀ τ : Perm V, IsArcPerm G τ → LongCycles a τ → τ.support ≠ W

/-- The outcome of Section 4: a legal system `⟨P, σ⟩` on `W` whose path `P` ends at `h`, the
lower bound `k = |W| + a - 2d ≥ 2` on legal path orders on `W`, the excess `b = |P| - k ≥ 1`,
and the `0`-indexed position `p < k - 1` of the first head of `h` on `P`. The cycle `J` closed by
the return `h → P[p]` has order `f = k + b - p ≤ a`. -/
structure Prefix (G : Digraph V) [DecidableRel G.Adj] (d a : ℕ) (W : Finset V) (P : List V)
    (σ : Perm V) (h : V) (k b p : ℕ) : Prop where
  valid : (⟨P, σ⟩ : Sys V).Valid G
  legal : LongCycles a σ
  supp : (⟨P, σ⟩ : Sys V).supp = W
  last : P.getLast? = some h
  k_eq : k + 2 * d = #W + a
  len : P.length = k + b
  one_le_b : 1 ≤ b
  p_add_two_le : p + 2 ≤ k
  f_le : k + b ≤ a + p
  ret : ∃ y, P[p]? = some y ∧ G.Adj h y
  headsJ : ∀ (j : ℕ) (hj : j < P.length), G.Adj h P[j] → p ≤ j
  pathLower : ∀ s : Sys V, s.Valid G → LongCycles a s.cyc → s.supp = W → k ≤ s.path.length

/-- The degree hypothesis of Lemma 6.1 (`local`): every vertex that is the end of a legal system
on `U` starting in `A` and also the end of a legal system on `U` starting in `Y` has at least `d`
outneighbors in `U`. -/
@[expose] def CommonDeg (G : Digraph V) [DecidableRel G.Adj] (d a : ℕ) (U A Y : Finset V) :
    Prop :=
  ∀ s₁ s₂ : Sys V, s₁.Valid G → s₂.Valid G → LongCycles a s₁.cyc → LongCycles a s₂.cyc →
    s₁.supp = U → s₂.supp = U → (∃ α ∈ A, s₁.path.head? = some α) →
    (∃ β ∈ Y, s₂.path.head? = some β) → ∀ w, s₁.path.getLast? = some w →
    s₂.path.getLast? = some w → d ≤ #(U.filter (G.Adj w))

/-- The outcome of Section 5: long arc cycles `σ` covering `U` of order `u = 2d - a - b`, the
sets of starts `A, Y ⊆ U` with Claim 5.1 and the size bounds `eq:sizes`, and the outdegree bound
`d - b` into `U` for every `v ∈ S = σ⁻¹(Y)`. -/
structure Spares (G : Digraph V) [DecidableRel G.Adj] (d a b : ℕ) (U A Y : Finset V)
    (σ : Perm V) : Prop where
  arc : IsArcPerm G σ
  long : LongCycles a σ
  supp : σ.support = U
  three_le : 3 ≤ a
  one_le_b : 1 ≤ b
  b_add_two_le : b + 2 ≤ a
  card_U : #U + a + b = 2 * d
  A_sub : A ⊆ U
  Y_sub : Y ⊆ U
  common : CommonDeg G d a U A Y
  sizeA : #U + 1 ≤ 2 * #A
  sizeY : d + 2 ≤ #Y + a
  degS : ∀ v, σ v ∈ Y → d ≤ b + #(U.filter (G.Adj v))

end Papers.arxiv_2612_09406
