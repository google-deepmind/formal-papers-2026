module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Obligatory Triple Systems: An Alternative Proof and Lean Verification",
Hexagon 2611.00563v1 (2026), https://hexagonmath.org/2611.00563v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos593-formalization/tree/f4b4f91128d1ba8d65daf3f92fc3a03e5355cad5
Shared proof architecture credited to Eric Li (arXiv:2606.24882).
-/

public import Papers.erdos_593_obligatory_triple_systems.Graph.RainbowBipartite

/-!
# Positive-size rainbow bipartite submatrices

This small wrapper records that the finite host size supplied by the rainbow
bipartite submatrix lemma is nonzero whenever the requested submatrix has
positive size.  The proof deliberately uses only the public extraction
property, rather than the particular construction of the host size.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593
namespace RainbowBipartite

universe u

/-- For positive `n` and `t`, the rainbow bipartite submatrix lemma can be
instantiated with a positive finite host size. -/
theorem exists_pos_rainbow_bipartite_submatrix (n t : Nat) (hn : 0 < n) (ht : 0 < t) :
    ∃ q : Nat, 0 < q ∧
      ∀ (Gamma : Type u) (color : Fin q → Fin q → Gamma),
        LocallyBounded t color →
          ∃ (left : Fin n ↪ Fin q) (right : Fin n ↪ Fin q),
            IsRainbow color left right := by
  obtain ⟨q, hextract⟩ := exists_rainbow_bipartite_submatrix n t hn ht
  refine ⟨q, ?_, hextract⟩
  by_contra hq
  have hqzero : q = 0 := Nat.eq_zero_of_not_pos hq
  subst q
  let color : Fin 0 → Fin 0 → PUnit := fun x _ => Fin.elim0 x
  have hlocal : LocallyBounded t color := by
    constructor <;> intro x <;> exact Fin.elim0 x
  obtain ⟨left, _, _⟩ := hextract PUnit color hlocal
  exact Fin.elim0 (left ⟨0, hn⟩)

end RainbowBipartite
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
