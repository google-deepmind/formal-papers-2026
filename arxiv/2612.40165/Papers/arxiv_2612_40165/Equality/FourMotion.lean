/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Equality.GeneralPosition
public import Papers.arxiv_2612_40165.Equality.FourShape

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The exceptional local argument in dimension four

The space of motions has dimension eight, while its projection on the
first neighbourhood has dimension seven. A nonzero motion in the kernel
therefore kills all the scalars in the second neighbourhood. Four or
more inward edges would kill the opposite vector as well. Pinning the
other two neighbours of one square gives the contradiction.
-/

open Finset Module
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Bipartite

variable {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
  {d : ℕ} (p : White c → Fin d → ℝ)

/-- The normalized bipartite solution space for the given colouring. -/
abbrev Solutions := solutionSpace d (black c) (white c) p

/-- Only the vector variables on the indicated vertex set vanish. -/
def ZeroOn (m : Solutions c p) (s : Finset V) : Prop :=
  ∀ a : Black c, a.val ∈ s → m.val.1 a = 0

variable [Fintype V]

theorem exists_nonzero_of_dimOn_lt (s : Finset V)
    (hlt : dimOn c p s < finrank ℝ (Solutions c p)) :
    ∃ m : Solutions c p, m ≠ 0 ∧ ZeroOn c p m s := by
  let L := Projection.black (black c) (white c) p (vectorSet c s)
  have hn : LinearMap.ker L ≠ ⊥ := by
    intro h
    exact hlt.ne (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp h))
  obtain ⟨m, hm, hne⟩ := (Submodule.ne_bot_iff _).mp hn
  exact ⟨m, hne, fun a ha =>
    congrFun (LinearMap.mem_ker.mp hm) ⟨a, (mem_vectorSet c s a).mpr ha⟩⟩

theorem dimOn_eq_of_determines (s : Finset V)
    (hdet : ∀ m : Solutions c p, ZeroOn c p m s → m = 0) :
    dimOn c p s = finrank ℝ (Solutions c p) := by
  apply LinearMap.finrank_range_of_inj
  intro u v huv
  apply sub_eq_zero.mp
  apply hdet
  intro a ha
  have he : u.val.1 a = v.val.1 a := congrFun huv ⟨a, (mem_vectorSet c s a).mpr ha⟩
  exact sub_eq_zero.mpr he

variable [DecidableRel G.Adj]

/-- Pinning on any `d-1` neighbours works for generically rigid links. -/
def AnyPins : Prop :=
  ∀ (z : White c) (t : Finset V), t.card = d - 1 → t ⊆ G.neighborFinset z.val →
    ∀ m : Solutions c p, ZeroOn c p m t → ZeroOn c p m (G.neighborFinset z.val)

end Cubical.Bipartite

namespace Cubical.Four

open Bipartite

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : G.Coloring Bool} {d : ℕ} {p : White c → Fin d → ℝ}

theorem second_white (w : White c) {x : V} (hx : x ∈ second G w.val) :
    c x = true := by
  obtain ⟨a, ha⟩ := card_pos.mp ((mem_second G w.val x).mp hx)
  obtain ⟨ha', hxa⟩ := mem_filter.mp ha
  have hwa := (G.mem_neighborFinset w.val a).mp ha'
  exact color_white_of_adj_black c ⟨a, color_black_of_adj_white c w hwa⟩ hxa.symm

theorem second_scalars_zero (w : White c) (m : Solutions c p)
    (hm : ZeroOn c p m (G.neighborFinset w.val)) (x : White c) (hx : x.val ∈ second G w.val) :
    m.val.2 x = 0 := by
  obtain ⟨a, ha⟩ := card_pos.mp ((mem_second G w.val x.val).mp hx)
  obtain ⟨ha', hxa⟩ := mem_filter.mp ha
  let b : Black c := ⟨a, color_black_of_adj_white c w ((G.mem_neighborFinset w.val a).mp ha')⟩
  let e : Edge c := ⟨(b, x), hxa.symm⟩
  have h := (mem_solutionSpace_iff _ _ _ _ _).mp m.property e
  change ∑ i, p x i * m.val.1 b i + m.val.2 x = 0 at h
  rw [hm b ha'] at h
  simpa using h

/-- A vector with `d` inward edges vanishes by independence. -/
theorem vector_zero_of_inward_ge (hp : IndependentParameters p)
    (w : White c) (q : Black c) (m : Solutions c p)
    (hm : ZeroOn c p m (G.neighborFinset w.val)) (hq : d ≤ inward G w.val q.val) :
    m.val.1 q = 0 := by
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (show d ≤ (upper G w.val q.val).card from hq)
  let f (z : T) : White c := ⟨z.val, second_white w (mem_filter.mp (hT z.property)).1⟩
  have hinj : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun y : White c => y.val) h)
  apply hp.eq_zero f hinj (by simpa using hcard)
  intro z
  let e : Edge c := ⟨(q, f z), (mem_filter.mp (hT z.property)).2⟩
  have h := (mem_solutionSpace_iff _ _ _ _ _).mp m.property e
  change ∑ i, p (f z) i * m.val.1 q i + m.val.2 (f z) = 0 at h
  rw [second_scalars_zero w m hm (f z) (mem_filter.mp (hT z.property)).1, add_zero] at h
  exact h

/-- The union of the two opposite stars of a square determines a motion
in dimension four. We separate this geometric fact from the graph argument. -/
def SquareDetermination (c : G.Coloring Bool) (p : White c → Fin d → ℝ) : Prop :=
  ∀ (w x : White c), w ≠ x → common G w.val x.val = 2 →
    ∀ m : Solutions c p, ZeroOn c p m (G.neighborFinset w.val) →
      ZeroOn c p m (G.neighborFinset x.val) → m = 0

/-- In dimension four, no good opposite vertex has four inward edges. -/
theorem inward_le_three (hd : d = 4) (hp : IndependentParameters p)
    (hpins : AnyPins c p) (hdet : SquareDetermination c p) (hb : PairBound G)
    (w : White c) (hsmall : dimOn c p (G.neighborFinset w.val) < finrank ℝ (Solutions c p))
    {q : V} (hg : q ∈ good G w.val) : inward G w.val q ≤ 3 := by
  by_contra! hbig
  obtain ⟨m, hn, hm⟩ := exists_nonzero_of_dimOn_lt c p _ hsmall
  have hpos : 0 < (upper G w.val q).card := ((mem_good G w.val q).mp hg).2.1
  obtain ⟨z, hz⟩ := card_pos.mp hpos
  let x : White c := ⟨z, second_white w (mem_filter.mp hz).1⟩
  have hqx : G.Adj q x.val := (mem_filter.mp hz).2
  have hq : ¬ G.Adj w.val q := ((mem_good G w.val q).mp hg).1
  have hne : w ≠ x := fun h => hq (h.symm ▸ hqx.symm)
  let b : Black c := ⟨q, color_black_of_adj_white c x hqx.symm⟩
  have hzero := vector_zero_of_inward_ge hp w b m hm (by change d ≤ inward G w.val q; omega)
  have hc : common G w.val x.val = 2 := upper_common hb hg hz
  obtain ⟨a₁, a₂, hw₁, hx₁, hw₂, hx₂, ha⟩ := two_common G hc
  have hq₁ : a₁ ≠ q := fun h => hq (h ▸ hw₁)
  have hq₂ : a₂ ≠ q := fun h => hq (h ▸ hw₂)
  apply hn
  apply hdet w x hne hc m hm
  apply hpins x {a₁, a₂, q} (by simp [hd, ha, hq₁, hq₂])
  · simp [insert_subset_iff, singleton_subset_iff, hx₁, hx₂, hqx.symm]
  · intro a hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with he | he | he
    · exact hm a ((G.mem_neighborFinset w.val a.val).mpr (he.symm ▸ hw₁))
    · exact hm a ((G.mem_neighborFinset w.val a.val).mpr (he.symm ▸ hw₂))
    · rwa [show a = b from Subtype.ext he]

end Cubical.Four

end
end Papers.arxiv_2612_40165
