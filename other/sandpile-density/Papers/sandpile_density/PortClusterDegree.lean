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
public import Mathlib.Tactic.FinCases

/-!
# Induced lattice graphs on the square, ladder and decorated square

The edge counts below refer to the ambient nearest-neighbour graph, so
each extra adjacency would change the count. We obtain the counts from
the degree sum of the actual set of internal bonds.
-/

namespace Papers.sandpile_density

@[expose] public section

open Set Function

namespace Sandpile.Density.Shell

variable {d : ℕ} {a b : Fin d} {r : Vertex d}


open scoped Classical in
private theorem reverseNeighbor {u v : Vertex d} (h : neighbor u v) : neighbor v u := by
  obtain ⟨i, hi, hrest⟩ := h
  exact ⟨i, by omega, fun j hj => (hrest j hj).symm⟩

open scoped Classical in
private def bondsOf (Q : Finset (Vertex d)) : Set (Bond d) :=
  {e | ∀ z ∈ e.val, z ∈ Q}

open scoped Classical in
private theorem bondsOf_finite (Q : Finset (Vertex d)) : (bondsOf Q).Finite := by
  apply Set.Finite.of_finite_image (f := fun e : Bond d => e.val) _ (Subtype.val_injective.injOn)
  apply (((Q.finite_toSet).prod (Q.finite_toSet)).image
      (fun z : Vertex d × Vertex d => s(z.1, z.2))).subset
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨x, y, h, _⟩ := e.property
  refine ⟨(x, y), ⟨he x ?_, he y ?_⟩, h.symm⟩
  · rw [h]; exact Sym2.mem_mk_left _ _
  · rw [h]; exact Sym2.mem_mk_right _ _

open scoped Classical in
private theorem internal_erase {Q : Finset (Vertex d)} (hr : r ∈ Q) :
    internal r (Q.erase r) = bondsOf Q := by
  ext e
  change (∀ z ∈ e.val, z ∈ Q.erase r ∨ z = r) ↔ ∀ z ∈ e.val, z ∈ Q
  simp only [Finset.mem_erase]
  grind

open scoped Classical in
/-- Count incident internal bonds by their other endpoint. -/
theorem degree_eq_card {Q : Finset (Vertex d)} (hr : r ∈ Q) :
    rootDegree r (Q.erase r) = (Q.filter (neighbor r)).card := by
  unfold rootDegree
  rw [internal_erase hr, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr
    (fun z hz => (⟨s(r, z), r, z, rfl, (Finset.mem_filter.mp hz).2⟩ : Bond d)) ?_ ?_ ?_
  · intro z hz
    refine ⟨?_, Sym2.mem_mk_left _ _⟩
    intro w hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hr
    · exact (Finset.mem_filter.mp hz).1
  · intro x y _ _ h
    have e : s(r,x) = s(r,y) := congrArg (fun e : Bond d => e.val) h
    have hx : x ∈ s(r,y) := e ▸ Sym2.mem_mk_right _ _
    have hy : y ∈ s(r,x) := e.symm ▸ Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp hx with hx | hx <;> rcases Sym2.mem_iff.mp hy with hy | hy <;> grind
  · rintro e ⟨he, h⟩
    obtain ⟨u, v, huv, hn⟩ := e.property
    rw [huv] at h
    rcases Sym2.mem_iff.mp h with rfl | rfl
    · have hq : v ∈ Q := he v (by rw [huv]; exact Sym2.mem_mk_right _ _)
      exact ⟨v, Finset.mem_filter.mpr ⟨hq, hn⟩, Subtype.ext huv.symm⟩
    · have hq : u ∈ Q := he u (by rw [huv]; exact Sym2.mem_mk_left _ _)
      refine ⟨u, Finset.mem_filter.mpr ⟨hq, reverseNeighbor hn⟩, Subtype.ext ?_⟩
      change s(_, _) = e.val
      rw [huv, Sym2.eq_swap]

open scoped Classical in
private theorem degree_sum {Q : Finset (Vertex d)} (hr : r ∈ Q) :
    2 * (internal r (Q.erase r)).ncard = ∑ z ∈ Q, rootDegree z (Q.erase z) := by
  let O := (bondsOf_finite Q).toFinset
  have hO (e : Bond d) : e ∈ O ↔ e ∈ bondsOf Q := Set.Finite.mem_toFinset _
  have hpair (e : Bond d) (he : e ∈ O) :
      ∑ z ∈ Q, (if z ∈ e.val then 1 else 0 : ℕ) = 2 := by
    have hm := (hO e).mp he
    obtain ⟨x, y, h, i, hi, _⟩ := e.property
    have hne : x ≠ y := by rintro rfl; simp at hi
    have hfilter : Q.filter (fun z => z ∈ e.val) = {x, y} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hz => Sym2.mem_iff.mp (h ▸ hz.2 : z ∈ s(x,y)), fun hz => by
        have hmem : z ∈ e.val := by rw [h]; exact Sym2.mem_iff.mpr hz
        exact ⟨hm z hmem, hmem⟩⟩
    rw [← Finset.card_filter, hfilter]
    simp [hne]
  have hdeg (z : Vertex d) (hz : z ∈ Q) :
      rootDegree z (Q.erase z) = ∑ e ∈ O, (if z ∈ e.val then 1 else 0 : ℕ) := by
    have heq : {e ∈ bondsOf Q | z ∈ e.val} = ↑(O.filter (fun e => z ∈ e.val)) := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_filter, hO, Set.mem_ofPred_eq]
    unfold rootDegree
    rw [internal_erase hz, heq, Set.ncard_coe_finset, Finset.card_filter]
  rw [internal_erase hr, Set.ncard_eq_toFinset_card _ (bondsOf_finite Q),
    Finset.sum_congr rfl hdeg, Finset.sum_comm, Finset.sum_const_nat hpair, Nat.mul_comm]

open scoped Classical in
/-- Side lengths of the enlarged shell around a two-row rectangle whose
long side has n+1 lattice sites. -/
def rectW (a b : Fin d) (n : ℕ) (k : Fin d) : ℕ :=
  2 + (if k = a then n else 0) + (if k = b then 1 else 0)

open scoped Classical in
/-- Coordinates of vertex `i` in a two-row `(n + 1) × 2` rectangle in axes `(a, b)`. -/
def gridPt {n : ℕ} (a b : Fin d) (i : Fin (n + 1) × Fin 2) : Vertex d :=
  fun k => if k = a then (i.1.val : ℤ) + 1 else if k = b then (i.2.val : ℤ) + 1 else 1

open scoped Classical in
/-- The vertex set of a two-row `(n + 1) × 2` rectangle in axes `(a, b)`. -/
def grid (a b : Fin d) (n : ℕ) : Finset (Vertex d) :=
  Finset.univ.image (gridPt (n := n) a b)

open scoped Classical in
/-- The four vertices of the unit square in coordinate axes `(a, b)`. -/
def sq (a b : Fin d) : Finset (Vertex d) := grid a b 1

open scoped Classical in
/-- The eight vertices of the `4 × 2` ladder with long axis `a` and short axis `b`. -/
def lad (a b : Fin d) : Finset (Vertex d) := grid a b 3

open scoped Classical in
private theorem grid_inj (hab : a ≠ b) (n : ℕ) : Injective (gridPt (n := n) a b) := by
  intro i j h
  have ha := congrFun h a
  have hb := congrFun h b
  simp only [gridPt, ite_true, ite_eq_right hab.symm, add_left_inj, Nat.cast_inj] at ha hb
  exact Prod.ext (Fin.ext ha) (Fin.ext hb)

open scoped Classical in
private theorem grid_interior (hab : a ≠ b) (n : ℕ) (hr : r ∈ grid a b n) :
    interior (rectW a b n) r := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
  intro k
  by_cases ha : k = a
  · subst k
    simp [gridPt, rectW, hab]
    omega
  by_cases hb : k = b
  · subst k
    simp [gridPt, rectW, ha]
    omega
  · simp [gridPt, rectW, ha, hb]

open scoped Classical in
private def adjacency {n : ℕ} (i j : Fin (n + 1) × Fin 2) : Prop :=
  (((i.1.val : ℤ) - j.1.val).natAbs = 1 ∧ i.2 = j.2) ∨
    (((i.2.val : ℤ) - j.2.val).natAbs = 1 ∧ i.1 = j.1)

open scoped Classical in
private instance adjacencyDec {n : ℕ} (i j : Fin (n + 1) × Fin 2) :
    Decidable (adjacency i j) := by unfold adjacency; infer_instance

open scoped Classical in
private theorem grid_adj (hab : a ≠ b) {n : ℕ} (i j : Fin (n + 1) × Fin 2) :
    neighbor (gridPt a b i) (gridPt a b j) ↔ adjacency i j := by
  constructor
  · rintro ⟨k, hk, h⟩
    by_cases ha : k = a
    · subst k
      left
      have hb := h b hab.symm
      simp only [gridPt, ite_true, ite_eq_right hab.symm, add_left_inj, Nat.cast_inj] at hk hb
      exact ⟨by omega, Fin.ext hb⟩
    by_cases hb : k = b
    · subst k
      right
      have hx := h a hab
      simp only [gridPt, ite_true, ite_eq_right hab.symm, add_left_inj, Nat.cast_inj] at hk hx
      exact ⟨by omega, Fin.ext hx⟩
    · simp [gridPt, ha, hb] at hk
  · rintro (⟨h, e⟩ | ⟨h, e⟩)
    · refine ⟨a, ?_, ?_⟩
      · simp only [gridPt, ite_true]; omega
      · intro k hk; simp [gridPt, hk, e]
    · refine ⟨b, ?_, ?_⟩
      · simp only [gridPt, ite_eq_right hab.symm, ite_true]; omega
      · intro k hk; simp [gridPt, hk, e]

open scoped Classical in
private theorem grid_degree (hab : a ≠ b) {n : ℕ} (i : Fin (n + 1) × Fin 2) :
    rootDegree (gridPt a b i) ((grid a b n).erase (gridPt a b i)) =
    (Finset.univ.filter (adjacency i)).card := by
  have hr : gridPt a b i ∈ grid a b n := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [degree_eq_card hr, grid, Finset.filter_image,
    Finset.card_image_of_injective _ (grid_inj hab n)]
  congr 1
  ext j
  simp [grid_adj hab]

open scoped Classical in
theorem sq_card (hab : a ≠ b) : (sq a b).card = 4 := by
  rw [sq, grid, Finset.card_image_of_injective _ (grid_inj hab 1)]
  decide

open scoped Classical in
theorem lad_card (hab : a ≠ b) : (lad a b).card = 8 := by
  rw [lad, grid, Finset.card_image_of_injective _ (grid_inj hab 3)]
  decide

open scoped Classical in
theorem sq_interior (hab : a ≠ b) (hr : r ∈ sq a b) : interior (rectW a b 1) r :=
  grid_interior hab 1 hr

open scoped Classical in
theorem lad_interior (hab : a ≠ b) (hr : r ∈ lad a b) : interior (rectW a b 3) r :=
  grid_interior hab 3 hr

open scoped Classical in
theorem sq_root (hab : a ≠ b) (hr : r ∈ sq a b) : rootDegree r ((sq a b).erase r) = 2 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
  rw [sq, grid_degree hab i]
  exact (show ∀ j : Fin 2 × Fin 2, (Finset.univ.filter (adjacency j)).card = 2 by decide) i

open scoped Classical in
theorem lad_root (hab : a ≠ b) (hr : r ∈ lad a b) :
    rootDegree r ((lad a b).erase r) = if r a = 1 ∨ r a = 4 then 2 else 3 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
  rw [lad, grid_degree hab i]
  simp only [gridPt, ite_true]
  exact (show ∀ j : Fin 4 × Fin 2, (Finset.univ.filter (adjacency j)).card =
    if (j.1.val : ℤ) + 1 = 1 ∨ (j.1.val : ℤ) + 1 = 4 then 2 else 3 by decide) i

open scoped Classical in
theorem sq_internal (hab : a ≠ b) (hr : r ∈ sq a b) :
    (internal r ((sq a b).erase r)).ncard = 4 := by
  have h := degree_sum hr
  rw [Finset.sum_const_nat (fun z hz => sq_root hab hz), sq_card hab] at h
  omega

open scoped Classical in
theorem lad_internal (hab : a ≠ b) (hr : r ∈ lad a b) :
    (internal r ((lad a b).erase r)).ncard = 10 := by
  have h := degree_sum hr
  have hsum : ∑ z ∈ lad a b, rootDegree z ((lad a b).erase z) = 20 := by
    calc
      _ = ∑ z ∈ lad a b, (if z a = 1 ∨ z a = 4 then 2 else 3 : ℕ) :=
        Finset.sum_congr rfl fun z hz => lad_root hab hz
      _ = 20 := by
        rw [lad, grid, Finset.sum_image (grid_inj hab 3).injOn]
        simp only [gridPt, ite_true]
        decide
  omega

open scoped Classical in
theorem lad_corner_card (hab : a ≠ b) :
    ((lad a b).filter (fun r => r a = 1 ∨ r a = 4)).card = 4 := by
  rw [lad, grid, Finset.filter_image, Finset.card_image_of_injective _ (grid_inj hab 3)]
  simp only [gridPt, ite_true]
  decide

open scoped Classical in
theorem lad_interior_card (hab : a ≠ b) :
    ((lad a b).filter (fun r => ¬(r a = 1 ∨ r a = 4))).card = 4 := by
  rw [lad, grid, Finset.filter_image, Finset.card_image_of_injective _ (grid_inj hab 3)]
  simp only [gridPt, ite_true]
  decide

/-! ## The four choices of basepoint and their outside neighbours -/

open scoped Classical in
theorem sq_iff_interior (hab : a ≠ b) : r ∈ sq a b ↔ interior (rectW a b 1) r := by
  refine ⟨sq_interior hab, fun h => ?_⟩
  have ha := h a
  have hb := h b
  simp [rectW, hab, hab.symm] at ha hb
  let i : Fin 2 := ⟨(r a - 1).toNat, by omega⟩
  let j : Fin 2 := ⟨(r b - 1).toNat, by omega⟩
  refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
  funext k
  by_cases hk : k = a
  · subst k; simp only [gridPt, ite_true, i]; omega
  by_cases hk' : k = b
  · subst k; simp only [gridPt, ite_eq_right hab.symm, ite_true, j]; omega
  · have h' := h k
    simp [rectW, hk, hk'] at h'
    simp [gridPt, hk, hk']
    omega

open scoped Classical in
theorem lad_iff_interior (hab : a ≠ b) : r ∈ lad a b ↔ interior (rectW a b 3) r := by
  refine ⟨lad_interior hab, fun h => ?_⟩
  have ha := h a
  have hb := h b
  simp [rectW, hab, hab.symm] at ha hb
  let i : Fin 4 := ⟨(r a - 1).toNat, by omega⟩
  let j : Fin 2 := ⟨(r b - 1).toNat, by omega⟩
  refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
  funext k
  by_cases hk : k = a
  · subst k; simp only [gridPt, ite_true, i]; omega
  by_cases hk' : k = b
  · subst k; simp only [gridPt, ite_eq_right hab.symm, ite_true, j]; omega
  · have h' := h k
    simp [rectW, hk, hk'] at h'
    simp [gridPt, hk, hk']
    omega

open scoped Classical in
/-- Reflection through the centre of the square. -/
def sqOpp (a b : Fin d) (r : Vertex d) : Vertex d :=
  fun k => (rectW a b 1 k : ℤ) - r k

open scoped Classical in
theorem sqOpp_mem (hab : a ≠ b) (hr : r ∈ sq a b) : sqOpp a b r ∈ sq a b := by
  apply (sq_iff_interior hab).mpr
  intro k
  have h := sq_interior hab hr k
  unfold sqOpp
  omega

open scoped Classical in
theorem sqOpp_ne (hab : a ≠ b) (_hr : r ∈ sq a b) : sqOpp a b r ≠ r := by
  intro h
  have ha := congrFun h a
  simp [sqOpp, rectW, hab] at ha
  omega

open scoped Classical in
theorem sqOpp_not_adj (hab : a ≠ b) (_hr : r ∈ sq a b) : ¬neighbor r (sqOpp a b r) := by
  rintro ⟨k, _, h⟩
  by_cases ha : a = k
  · have hb := h b (by grind)
    simp [sqOpp, rectW, hab.symm] at hb
    omega
  · have hx := h a ha
    simp [sqOpp, rectW, hab] at hx
    omega

open scoped Classical in
/-- Shift `r` by `±1` along coordinate `a.1` according to sign `a.2`. -/
def stepSite (r : Vertex d) (a : Fin d × Bool) : Vertex d :=
  Function.update r a.1 (r a.1 + if a.2 then 1 else -1)

open scoped Classical in
/-- The `2d` nearest lattice neighbors of `r` in `ℤ^d`. -/
def nbrs (r : Vertex d) : Finset (Vertex d) :=
  Finset.univ.image (stepSite r)

open scoped Classical in
private theorem nbrs_mem {z : Vertex d} : z ∈ nbrs r ↔ neighbor r z := by
  constructor
  · intro hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    refine ⟨i.1, ?_, ?_⟩
    · simp only [stepSite, Function.update_self]; split <;> omega
    · intro k hk; simp only [stepSite, Function.update_of_ne hk]
  · rintro ⟨i, hi, hrest⟩
    refine Finset.mem_image.mpr ⟨(i, decide (r i < z i)), Finset.mem_univ _, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp only [stepSite, Function.update_self, decide_eq_true_eq]
      split <;> omega
    · simpa only [stepSite, Function.update_of_ne hj] using hrest j hj

open scoped Classical in
private theorem nbrs_card (r : Vertex d) : (nbrs r).card = 2 * d := by
  have hinj : Injective (stepSite r) := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    have hi := congrFun h i
    by_cases hij : i = j
    · subst j
      cases u <;> cases v <;> simp [stepSite] at hi ⊢
    · simp only [stepSite, Function.update_self, Function.update_of_ne hij] at hi
      split at hi <;> omega
  rw [nbrs, Finset.card_image_of_injective _ hinj]
  simp [Nat.mul_comm]

open scoped Classical in
theorem outside_card (hab : a ≠ b) (hr : r ∈ sq a b) :
    (nbrs r \ sq a b).card = 2 * d - 2 := by
  have hi : nbrs r ∩ sq a b = (sq a b).filter (neighbor r) := by
    ext z; simp [nbrs_mem, and_comm]
  have h := Finset.card_sdiff_add_card_inter (nbrs r) (sq a b)
  rw [hi, ← degree_eq_card hr, sq_root hab hr, nbrs_card] at h
  omega

open scoped Classical in
/-- Number the outside neighbours at each vertex independently. -/
noncomputable def sqLeaf (a b : Fin d) (j : Fin (2 * d - 2)) (r : Vertex d) : Vertex d :=
  if h : a ≠ b ∧ r ∈ sq a b then
    ((Finset.equivFinOfCardEq (outside_card h.1 h.2)).symm j).val
  else r

open scoped Classical in
private theorem sqLeaf_mem (hab : a ≠ b) (j : Fin (2 * d - 2)) (hr : r ∈ sq a b) :
    sqLeaf a b j r ∈ nbrs r \ sq a b := by
  rw [sqLeaf, dite_eq_left (And.intro hab hr)]
  exact Subtype.property _

open scoped Classical in
theorem sqLeaf_out (hab : a ≠ b) (j : Fin (2 * d - 2)) (hr : r ∈ sq a b) :
    sqLeaf a b j r ∉ sq a b :=
  (Finset.mem_sdiff.mp (sqLeaf_mem hab j hr)).2

open scoped Classical in
theorem sqLeaf_adj (hab : a ≠ b) (j : Fin (2 * d - 2)) (hr : r ∈ sq a b) :
    neighbor r (sqLeaf a b j r) :=
  nbrs_mem.mp (Finset.mem_sdiff.mp (sqLeaf_mem hab j hr)).1

open scoped Classical in
theorem sqLeaf_injective (hab : a ≠ b) (hr : r ∈ sq a b) :
    Injective (fun j => sqLeaf a b j r) := by
  intro j k h
  simp only [sqLeaf, dite_eq_left (And.intro hab hr)] at h
  exact (Finset.equivFinOfCardEq (outside_card hab hr)).symm.injective (Subtype.ext h)

open scoped Classical in
/-- An exterior lattice site has at most one neighbour in the square. -/
theorem sq_neighbor_unique (hab : a ≠ b) {x y z : Vertex d}
    (hx : x ∈ sq a b) (hy : y ∈ sq a b) (hz : z ∉ sq a b)
    (hxz : neighbor x z) (hyz : neighbor y z) : x = y := by
  obtain ⟨c, hc, h⟩ := hxz
  obtain ⟨k, hk, g⟩ := hyz
  have bad : ¬(0 < z c ∧ z c < rectW a b 1 c) := by
    intro hcz
    apply hz
    apply (sq_iff_interior hab).mpr
    intro i
    by_cases hi : i = c
    · simpa only [hi] using hcz
    · rw [← h i hi]; exact sq_interior hab hx i
  have he : c = k := by
    by_contra hn
    apply bad
    rw [← g c hn]
    exact sq_interior hab hy c
  subst k
  funext i
  by_cases hi : i = c
  · subst i
    have h₁ := sq_interior hab hx c
    have h₂ := sq_interior hab hy c
    omega
  · exact (h i hi).trans (g i hi).symm

open scoped Classical in
theorem sqLeaf_injOn (hab : a ≠ b) (j : Fin (2 * d - 2)) :
    Set.InjOn (sqLeaf a b j) ↑(sq a b) := by
  intro x hx y hy he
  exact sq_neighbor_unique hab hx hy (sqLeaf_out hab j hy)
    (he ▸ sqLeaf_adj hab j hx) (sqLeaf_adj hab j hy)

open scoped Classical in
theorem sqLeaf_complete (hab : a ≠ b) (hr : r ∈ sq a b) {z : Vertex d}
    (hn : neighbor r z) (hz : z ∉ sq a b) :
    ∃ j : Fin (2 * d - 2), sqLeaf a b j r = z := by
  let e := Finset.equivFinOfCardEq (outside_card hab hr)
  let u : ↥(nbrs r \ sq a b) := ⟨z, Finset.mem_sdiff.mpr ⟨nbrs_mem.mpr hn, hz⟩⟩
  refine ⟨e u, ?_⟩
  rw [sqLeaf, dite_eq_left (And.intro hab hr)]
  exact congrArg Subtype.val (e.symm_apply_apply u)

/-! ## The decorated square -/

open scoped Classical in
private theorem leaf_insert {x y : Vertex d} (hab : a ≠ b)
    (hx : x ∈ sq a b) (hy : y ∉ sq a b) (hxy : neighbor x y) :
    (bondsOf (insert y (sq a b))).ncard = (bondsOf (sq a b)).ncard + 1 := by
  let e : Bond d := ⟨s(x,y), x, y, rfl, hxy⟩
  have he : e ∉ bondsOf (sq a b) := fun h => hy (h y (Sym2.mem_mk_right _ _))
  have hshape : bondsOf (insert y (sq a b)) = insert e (bondsOf (sq a b)) := by
    ext f
    rw [Set.mem_insert_iff]
    constructor
    · intro hf
      obtain ⟨u, v, huv, hn⟩ := f.property
      have hu := Finset.mem_insert.mp (hf u (by rw [huv]; exact Sym2.mem_mk_left _ _))
      have hv := Finset.mem_insert.mp (hf v (by rw [huv]; exact Sym2.mem_mk_right _ _))
      rcases hu with rfl | hu <;> rcases hv with h | hv
      · subst v
        obtain ⟨i, hi, _⟩ := hn
        simp at hi
      · have hvx := sq_neighbor_unique hab hv hx hy (reverseNeighbor hn) hxy
        subst v
        left
        exact Subtype.ext (huv.trans Sym2.eq_swap)
      · subst v
        have hux := sq_neighbor_unique hab hu hx hy hn hxy
        subst u
        left
        exact Subtype.ext huv
      · right
        intro z hz
        rw [huv] at hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    · rintro (rfl | h)
      · intro z hz
        change z ∈ s(x,y) at hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact Finset.mem_insert_of_mem hx
        · exact Finset.mem_insert_self _ _
      · intro z hz; exact Finset.mem_insert_of_mem (h z hz)
  rw [hshape, Set.ncard_insert_of_notMem he (bondsOf_finite _)]

open scoped Classical in
theorem ext_card (hab : a ≠ b) (j : Fin (2 * d - 2)) (hr : r ∈ sq a b) :
    (insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).card = 5 := by
  rw [Finset.card_insert_of_notMem (sqLeaf_out hab j (sqOpp_mem hab hr)), sq_card hab]

open scoped Classical in
theorem ext_internal (hab : a ≠ b) (j : Fin (2 * d - 2)) (hr : r ∈ sq a b) :
    (internal r ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r)).ncard = 5 := by
  have h := sq_internal hab hr
  rw [internal_erase hr] at h
  have hm := sqOpp_mem hab hr
  rw [internal_erase (Finset.mem_insert_of_mem hr),
    leaf_insert hab hm (sqLeaf_out hab j hm) (sqLeaf_adj hab j hm), h]

open scoped Classical in
theorem ext_root (hab : a ≠ b) (j : Fin (2 * d - 2)) (hr : r ∈ sq a b) :
    rootDegree r ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r) = 2 := by
  have hm := sqOpp_mem hab hr
  have hn : ¬neighbor r (sqLeaf a b j (sqOpp a b r)) := fun h =>
    sqOpp_ne hab hr (sq_neighbor_unique hab hm hr (sqLeaf_out hab j hm) (sqLeaf_adj hab j hm) h)
  rw [degree_eq_card (Finset.mem_insert_of_mem hr), Finset.filter_insert,
    ite_eq_right hn, ← degree_eq_card hr, sq_root hab hr]

open scoped Classical in
/-- Enlarge the square's box by one site along the leaf direction. If
the leaf lies on the low side, translate the whole shape by one unit. -/
theorem ext_interior (hab : a ≠ b) (j : Fin (2 * d - 2)) (hr : r ∈ sq a b) :
    ∃ (c : Fin d) (t : Vertex d), ∀ z ∈ insert (sqLeaf a b j (sqOpp a b r)) (sq a b),
      interior (fun k => rectW a b 1 k + if k = c then 1 else 0) (z + t) := by
  let x := sqOpp a b r
  let y := sqLeaf a b j x
  have hx : x ∈ sq a b := sqOpp_mem hab hr
  obtain ⟨c, hc, h⟩ : neighbor x y := sqLeaf_adj hab j hx
  let t : Vertex d := fun k => if k = c ∧ y c < x c then 1 else 0
  refine ⟨c, t, ?_⟩
  intro z hz k
  rcases Finset.mem_insert.mp hz with hz | hz
  · have h' := sq_interior hab hx k
    change z = y at hz
    subst z
    by_cases hk : k = c
    · subst k
      simp only [Pi.add_apply, t, ite_true, true_and, Nat.cast_add, Nat.cast_one]
      split <;> omega
    · simp [Pi.add_apply, t, hk, ← h k hk, h']
  · have h' := sq_interior hab hz k
    by_cases hk : k = c
    · subst k
      simp only [Pi.add_apply, t, ite_true, true_and, Nat.cast_add, Nat.cast_one]
      split <;> omega
    · simp [Pi.add_apply, t, hk, h']

open scoped Classical in
/-- The extra edge is forced open in the decorated shape. Any other
attachment containing the same nonroot corner must contain this leaf. -/
private theorem ext_forces_leaf (hab : a ≠ b) (hr : r ∈ sq a b) (j : Fin (2 * d - 2))
    {ω : Bond d → Bool} {S : Finset (Vertex d)} (hs : sqOpp a b r ∈ S)
    (hω : ω ∈ inducedAttachment r ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r))
    (hω' : ω ∈ inducedAttachment r S) : sqLeaf a b j (sqOpp a b r) ∈ S := by
  let x := sqOpp a b r
  let y := sqLeaf a b j x
  let Q := insert y (sq a b)
  have hx : x ∈ sq a b := sqOpp_mem hab hr
  have hn : y ∉ sq a b := sqLeaf_out hab j hx
  let e : Bond d := ⟨s(x,y), x, y, rfl, sqLeaf_adj hab j hx⟩
  have he : e ∈ internal r (Q.erase r) := by
    rw [internal_erase (Finset.mem_insert_of_mem hr)]
    intro z hz
    change z ∈ s(x,y) at hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact Finset.mem_insert_of_mem hx
    · exact Finset.mem_insert_self _ _
  have hx' : x ∈ Q.erase r :=
    Finset.mem_erase.mpr ⟨sqOpp_ne hab hr, Finset.mem_insert_of_mem hx⟩
  have ho := (hω.1 e ⟨x, Sym2.mem_mk_left _ _, hx'⟩).mpr he
  have h := (hω'.1 e ⟨x, Sym2.mem_mk_left _ _, hs⟩).mp ho
  exact (h y (Sym2.mem_mk_right _ _)).resolve_right (fun hy => hn (hy.symm ▸ hr))

open scoped Classical in
theorem ext_disjoint (hab : a ≠ b) (hr : r ∈ sq a b) {j k : Fin (2 * d - 2)} (hjk : j ≠ k) :
    Disjoint (inducedAttachment r ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r))
      (inducedAttachment r ((insert (sqLeaf a b k (sqOpp a b r)) (sq a b)).erase r)) := by
  refine Set.disjoint_left.mpr ?_
  intro ω h h'
  have hx := sqOpp_mem hab hr
  have hy := ext_forces_leaf hab hr j
    (Finset.mem_erase.mpr ⟨sqOpp_ne hab hr, Finset.mem_insert_of_mem hx⟩) h h'
  have he := (Finset.mem_insert.mp (Finset.mem_of_mem_erase hy)).resolve_right (sqLeaf_out hab j hx)
  exact hjk (sqLeaf_injective hab hx he)

open scoped Classical in
theorem ext_sq_disjoint (hab : a ≠ b) (hr : r ∈ sq a b) (j : Fin (2 * d - 2)) :
    Disjoint (inducedAttachment r ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r))
      (inducedAttachment r ((sq a b).erase r)) := by
  refine Set.disjoint_left.mpr ?_
  intro ω h h'
  have hx := sqOpp_mem hab hr
  have hy := ext_forces_leaf hab hr j (Finset.mem_erase.mpr ⟨sqOpp_ne hab hr, hx⟩) h h'
  exact sqLeaf_out hab j hx (Finset.mem_of_mem_erase hy)

end Sandpile.Density.Shell

end

end Papers.sandpile_density
