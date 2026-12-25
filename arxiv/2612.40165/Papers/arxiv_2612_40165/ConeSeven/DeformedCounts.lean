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

public import Papers.arxiv_2612_40165.ConeSeven.PairBounds
public import Papers.arxiv_2612_40165.ConeSeven.PerturbRows
public import Papers.arxiv_2612_40165.ConeSeven.QuarticChambers

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Geometric counts for the two deformed-cube families

Both families have all `2^(r+7)` vertices. The quadratic family has the
entire graph and at most linearly many squares through each vertex. The
quartic family has at least quadratically many squares through each vertex.
These estimates suffice for the two limiting rays in dimension seven.
-/

open Filter Topology Cubical.ConeSeven
open PolytopeGeometry
open PolytopeGeometry.BoxFaces

noncomputable section

namespace Cubical.ConeSeven.AKN

variable {r : ℕ} {P : Params r}

namespace Good

theorem edges_le (H : Good P) :
    2 * faceNumber H.cube.poly 1 ≤ (r + 7) * H.cube.poly.vertices.card := by
  rw [Nat.mul_comm, ← Nat.pow_one 2, ← H.incidence (by decide : 1 < 7), H.vertices]
  have h (s : Word r) : (H.atVertex s 1).card ≤ r + 7 := by
    simpa only [atVertex, card_index, Nat.choose_one_right] using
      directions_le (H.cube.lab (code r)) s 1
  apply (Finset.sum_le_sum (fun s _ => h s)).trans
  simp only [Finset.sum_const, Finset.card_univ, card_word, smul_eq_mul]
  exact (Nat.mul_comm _ _).le

theorem edges_eq (H : Good P) (h : ∀ s i, Exposes P s {i}) :
    2 * faceNumber H.cube.poly 1 = (r + 7) * H.cube.poly.vertices.card := by
  rw [Nat.mul_comm, ← Nat.pow_one 2, ← H.incidence (by decide : 1 < 7), H.vertices]
  have he (s : Word r) : H.atVertex s 1 = Finset.univ.powersetCard 1 := by
    ext A
    rw [H.mem_atVertex (by decide : 1 < 7), Finset.mem_powersetCard]
    refine ⟨fun hA => ⟨Finset.subset_univ _, hA.1⟩, fun hA => ⟨hA.2, ?_⟩⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA.2
    exact h s i
  simp [he, mul_comm]

theorem squares_le (H : Good P) (hs : Quadratic.Sparse P) :
    4 * faceNumber H.cube.poly 2 ≤ 7 * (r + 7) * H.cube.poly.vertices.card := by
  rw [Nat.mul_comm, show 4 = 2 ^ 2 by decide, ← H.incidence (by decide : 2 < 7), H.vertices]
  apply (Finset.sum_le_sum (fun s _ => Quadratic.squares_per_vertex H hs s)).trans
  simp only [Finset.sum_const, Finset.card_univ, card_word, smul_eq_mul]
  exact (Nat.mul_comm _ _).le

/-- Embedding of the `r` interior directions in the full coordinate set. -/
def middle (r : ℕ) : Fin r ↪ Index r where
  toFun i := .inl i.succ
  inj' _ _ h := Fin.succ_injective _ (Sum.inl.inj h)

theorem squares_ge (H : Good P)
    (h : ∀ (s : Word r) (i j : Fin r), i ≠ j → Exposes P s {.inl i.succ, .inl j.succ}) :
    r.choose 2 * H.cube.poly.vertices.card ≤ 4 * faceNumber H.cube.poly 2 := by
  let L : Finset (Finset (Index r)) := (Finset.univ.powersetCard 2).image (Finset.map (middle r))
  have hc : L.card = r.choose 2 := by
    rw [show L = _ from rfl, Finset.card_image_of_injective _ (Finset.map_injective _)]
    simp
  have ha (s : Word r) : L ⊆ H.atVertex s 2 := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    have hcard := (Finset.mem_powersetCard.mp hB).2
    rw [H.mem_atVertex (by decide : 2 < 7), Finset.card_map]
    refine ⟨hcard, ?_⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.map_insert, Finset.map_singleton]
    exact h s i j hij
  rw [Nat.mul_comm 4, show 4 = 2 ^ 2 by decide, ← H.incidence (by decide : 2 < 7), H.vertices]
  apply le_trans _ (Finset.sum_le_sum fun s _ => Finset.card_le_card (ha s))
  simp [hc, mul_comm]

end Good

/-- A family with a complete projected graph and few square incidences. -/
theorem quadratic_family (r : ℕ) :
    ∃ Q : ConvexPolytope 7, IsCubical Q ∧ Q.dim = 7 ∧ Q.vertices.card = 2 ^ (r + 7) ∧
      2 * faceNumber Q 1 = (r + 7) * Q.vertices.card ∧
      4 * faceNumber Q 2 ≤ 7 * (r + 7) * Q.vertices.card := by
  obtain ⟨_, H, he, hs⟩ := GeneralPosition.exists_good (rows := quadraticRows r)
    (Quadratic.vertices r) ((Quadratic.edges r).and (Quadratic.eventually_sparse r))
  exact ⟨H.cube.poly, H.cubical, H.dimension, H.vertices, H.edges_eq he, H.squares_le (hs H.pos)⟩

/-- A family with quadratically many square incidences per vertex. -/
theorem quartic_family (r : ℕ) :
    ∃ Q : ConvexPolytope 7, IsCubical Q ∧ Q.dim = 7 ∧ Q.vertices.card = 2 ^ (r + 7) ∧
      2 * faceNumber Q 1 ≤ (r + 7) * Q.vertices.card ∧
      r.choose 2 * Q.vertices.card ≤ 4 * faceNumber Q 2 := by
  obtain ⟨_, H, hs⟩ := GeneralPosition.exists_good (rows := quarticRows r)
    (Quartic.vertices r) (Quartic.squares r)
  exact ⟨H.cube.poly, H.cubical, H.dimension, H.vertices, H.edges_le, H.squares_ge hs⟩

end Cubical.ConeSeven.AKN

end
end Papers.arxiv_2612_40165
