module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortShellBonds

/-!
# Counting edges by cuts

Every nonempty finite set of vertices in infinite open components
has an open bond to the outside. This remains a useful counting test
after some bonds have been deleted. If every nonempty subset of a
finite vertex set still has an exit, there are at least as many
remaining bonds as vertices in the set.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Sandpile.Density

variable {d : ℕ}

/-- An infinite open component cannot be confined to a finite set. -/
theorem open_cut_of_infiniteReach {S : Finset (Shell.Vertex d)} {x : Shell.Vertex d}
    {ω : Shell.Bond d → Bool} (hx : x ∈ S)
    (h : ω ∈ Shell.infiniteReach Shell.opens Set.univ x) :
    ∃ e : Shell.Bond d, ω e = true ∧ ∃ u ∈ S, ∃ v ∉ S, e.val = s(u, v) := by
  by_contra hnone
  apply h
  refine S.finite_toSet.subset ?_
  intro v hv
  change Relation.ReflTransGen (Shell.linked Shell.opens ω Set.univ) x v at hv
  change v ∈ S
  induction hv with
  | refl => exact hx
  | @tail u v _ huv ih =>
    obtain ⟨_, e, he, hop⟩ := huv
    by_contra hn
    exact hnone ⟨e, hop, u, ih, v, hn, he⟩

/-- Count a bond leaving the whole set and remove its inner endpoint.
That bond cannot cross any cut in the smaller set. -/
theorem card_le_of_cut (W : Finset (Shell.Vertex d)) (E : Finset (Shell.Bond d))
    (h : ∀ S ⊆ W, S.Nonempty → ∃ e ∈ E, ∃ x ∈ S, ∃ y ∉ S, e.val = s(x, y)) :
    W.card ≤ E.card := by
  classical
  induction W using Finset.strongInductionOn generalizing E with
  | _ W ih =>
    by_cases hw : W.Nonempty
    · obtain ⟨e, he, x, hx, y, hy, hxy⟩ := h W (Finset.Subset.refl W) hw
      have hsmaller : (W.erase x).card ≤ (E.erase e).card := by
        apply ih _ (Finset.erase_ssubset hx)
        intro S hS hne
        have hSW : S ⊆ W := hS.trans (Finset.erase_subset _ _)
        obtain ⟨f, hf, u, hu, v, hv, huv⟩ := h S hSW hne
        refine ⟨f, Finset.mem_erase.mpr ⟨?_, hf⟩, u, hu, v, hv, huv⟩
        intro hfe
        subst f
        rcases Sym2.eq_iff.mp (huv.symm.trans hxy) with ⟨hux, _⟩ | ⟨huy, _⟩
        · exact (Finset.ne_of_mem_erase (hS hu)) hux
        · exact hy (huy ▸ hSW hu)
      rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem he] at hsmaller
      have hpos : 0 < E.card := Finset.card_pos.mpr ⟨e, he⟩
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hw]

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
