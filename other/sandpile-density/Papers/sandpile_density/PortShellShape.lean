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

public import Papers.sandpile_density.PortShellGraph
public import Papers.sandpile_density.PortClusterDegree

/-!
# The finite networks inside lattice attachments

A reflection in each of the two axes puts the root of a rectangle in
the first row and in the left half of that row. Thus a ladder has only
two possible root positions. We verify the adjacency and exit tables
against integer coordinates after these reflections.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Sandpile.Duality
open Sandpile.Attachments (vector)

variable {d : ℕ} {a b : Fin d} {r : Vertex d}

open scoped Classical in
private abbrev Pt := ℤ × ℤ

open scoped Classical in
/-- Reflect the interval [1, w-1] if the root lies beyond its midpoint. -/
private def orient (w u v : ℤ) := if 2*u ≤ w then v else w-v

open scoped Classical in
private theorem orient_eq (w u v z : ℤ) : orient w u v = orient w u z ↔ v = z := by
  unfold orient
  split <;> omega

open scoped Classical in
private theorem orient_step (w u v z : ℤ) :
    (orient w u v - orient w u z).natAbs = 1 ↔ (v-z).natAbs = 1 := by
  unfold orient
  split <;> omega

open scoped Classical in
private def place (a b : Fin d) (n : ℕ) (r : Vertex d) (p : Pt) : Vertex d :=
  fun k => if k = a then orient (2+n) (r a) p.1
    else if k = b then orient 3 (r b) p.2 else 1

open scoped Classical in
private def valid (n : ℕ) (p : Pt) : Prop :=
  (0 < p.1 ∧ p.1 < 2+n) ∧ (0 < p.2 ∧ p.2 < 3)

open scoped Classical in
private instance (n : ℕ) (p : Pt) : Decidable (valid n p) := by
  unfold valid; infer_instance

open scoped Classical in
private def nextTo (p q : Pt) : Prop :=
  ((p.1-q.1).natAbs = 1 ∧ p.2 = q.2) ∨ ((p.2-q.2).natAbs = 1 ∧ p.1 = q.1)

open scoped Classical in
private instance (p q : Pt) : Decidable (nextTo p q) := by
  unfold nextTo; infer_instance

open scoped Classical in
private theorem place_inj (hab : a ≠ b) (n : ℕ) (r : Vertex d) :
    Function.Injective (place a b n r) := by
  intro p q he
  have ha := congrFun he a
  have hb := congrFun he b
  simp only [place, ite_true, ite_eq_right hab.symm, orient_eq] at ha hb
  exact Prod.ext ha hb

open scoped Classical in
private theorem place_interior (hab : a ≠ b) {n : ℕ} {p : Pt} (hp : valid n p) :
    interior (rectW a b n) (place a b n r p) := by
  intro k
  unfold valid at hp
  by_cases ha : k = a
  · subst k
    simp [rectW, place, hab, orient]
    split <;> omega
  by_cases hb : k = b
  · subst k
    simp [rectW, place, ha, orient]
    split <;> omega
  · simp [rectW, place, ha, hb]

open scoped Classical in
private theorem place_neighbor (hab : a ≠ b) (n : ℕ) (r : Vertex d) (p q : Pt) :
    neighbor (place a b n r p) (place a b n r q) ↔ nextTo p q := by
  constructor
  · rintro ⟨k, hk, h⟩
    by_cases ha : k = a
    · subst k
      left
      have hb := h b hab.symm
      simp only [place, ite_eq_right hab.symm, ite_true, orient_step, orient_eq] at hk hb
      exact ⟨hk, hb⟩
    by_cases hb : k = b
    · subst k
      right
      have hx := h a hab
      simp only [place, ite_eq_right hab.symm, ite_true, orient_step, orient_eq] at hk hx
      exact ⟨hk, hx⟩
    · simp [place, ha, hb] at hk
  · rintro (⟨h, e⟩ | ⟨h, e⟩)
    · refine ⟨a, ?_, ?_⟩
      · simpa only [place, ite_true, orient_step] using h
      · intro k hk; simp only [place, ite_eq_right hk, e]
    · refine ⟨b, ?_, ?_⟩
      · simpa only [place, ite_eq_right hab.symm, ite_true, orient_step] using h
      · intro k hk; simp only [place, ite_eq_right hk, e]

open scoped Classical in
private theorem place_root (hab : a ≠ b) {n : ℕ} (hn : n = 1 ∨ n = 3)
    (hr : interior (rectW a b n) r) :
    place a b n r (if r a = 1 ∨ r a = (n:ℤ)+1 then 1 else 2, 1) = r := by
  funext k
  have hk := hr k
  by_cases ha : k = a
  · subst k
    simp [rectW, place, hab, orient] at hk ⊢
    split_ifs <;> omega
  by_cases hb : k = b
  · subst k
    simp [rectW, place, ha, orient] at hk ⊢
    split_ifs <;> omega
  · simp [rectW, place, ha, hb] at hk ⊢
    omega

open scoped Classical in
/-- The arithmetic checks on the finite networks are independent of
the ambient dimension. -/
private def chartOK {m : ℕ} (G : Network (Fin m)) (n : ℕ) (q : Pt) (v : Fin m → Pt) : Prop :=
  (∀ i j, v i = v j → i = j) ∧ (∀ i, valid n (v i) ∧ v i ≠ q) ∧
  (∀ i j, G.bonds i j = if nextTo (v i) (v j) then 1 else 0) ∧
  (∀ i, G.exits i = if nextTo (v i) q then 1 else 0)

open scoped Classical in
private instance {m : ℕ} (G : Network (Fin m)) (n : ℕ) (q : Pt) (v : Fin m → Pt) :
    Decidable (chartOK G n q v) := by
  unfold chartOK; infer_instance

open scoped Classical in
private theorem from_chart {m n : ℕ} {G : Network (Fin m)} {Q : Finset (Vertex d)}
    {q : Pt} {v : Fin m → Pt} (hab : a ≠ b) (hr : r ∈ Q) (hQ : Q.card = m + 1)
    (hmem : ∀ z, interior (rectW a b n) z → z ∈ Q)
    (he : place a b n r q = r) (hv : chartOK G n q v) :
    ShapeMap G r (Q.erase r) (fun i => place a b n r (v i)) := by
  obtain ⟨hv₁, hv₂, hb, hx⟩ := hv
  have hi : Function.Injective (fun i => place a b n r (v i)) :=
    fun i j h => hv₁ i j (place_inj hab n r h)
  refine ⟨Finset.notMem_erase _ _, hi, ?_, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_erase.mpr ⟨fun h => (hv₂ i).2 (place_inj hab n r (h.trans he.symm)),
        hmem _ (place_interior hab (hv₂ i).1)⟩
    · rw [Finset.card_image_of_injective _ hi, Finset.card_erase_of_mem hr,
        hQ, Finset.card_univ, Fintype.card_fin]
      omega
  · intro i j
    simpa only [place_neighbor hab] using hb i j
  · intro i
    have hh : neighbor (place a b n r (v i)) r ↔ nextTo (v i) q := by
      exact (congrArg (neighbor (place a b n r (v i))) he).symm.to_iff.trans
        (place_neighbor hab n r (v i) q)
    simpa only [hh] using hx i

open scoped Classical in
private def sqPts : Fin 3 → Pt := vector #[(2,1), (2,2), (1,2)]

open scoped Classical in
private theorem square_chart (hab : a ≠ b) (hr : r ∈ sq a b) :
    ShapeMap Sandpile.Attachments.square r ((sq a b).erase r)
      (fun i => place a b 1 r (sqPts i)) := by
  have he := place_root hab (Or.inl rfl) (sq_interior hab hr)
  have hc : r a = 1 ∨ r a = (1:ℕ) + (1:ℤ) := by
    have h := sq_interior hab hr a
    simp [rectW, hab] at h
    omega
  rw [ite_eq_left hc] at he
  exact from_chart hab hr (sq_card hab) (fun _ hz => (sq_iff_interior hab).mpr hz) he
    (by decide)

open scoped Classical in
theorem sq_map (hab : a ≠ b) (hr : r ∈ sq a b) :
    ∃ φ, ShapeMap Sandpile.Attachments.square r ((sq a b).erase r) φ :=
  ⟨_, square_chart hab hr⟩

open scoped Classical in
private theorem square_opposite (hab : a ≠ b) (hr : r ∈ sq a b) :
    place a b 1 r (sqPts 1) = sqOpp a b r := by
  change place a b 1 r (2,2) = _
  funext k
  have hk := sq_interior hab hr k
  by_cases ha : k = a
  · subst k
    simp [sqOpp, rectW, place, hab, orient] at hk ⊢
    split_ifs <;> omega
  by_cases hb : k = b
  · subst k
    simp [sqOpp, rectW, place, ha, orient] at hk ⊢
    split_ifs <;> omega
  · simp [sqOpp, rectW, place, ha, hb] at hk ⊢
    omega

open scoped Classical in
private def cornerPts : Fin 7 → Pt :=
  vector #[(2,1), (3,1), (4,1), (1,2), (2,2), (3,2), (4,2)]

open scoped Classical in
private def innerPts : Fin 7 → Pt :=
  vector #[(1,1), (3,1), (4,1), (1,2), (2,2), (3,2), (4,2)]

open scoped Classical in
theorem lad_map (hab : a ≠ b) (hr : r ∈ lad a b) :
    ∃ φ, ShapeMap
      (if r a = 1 ∨ r a = 4 then Sandpile.Attachments.corner else Sandpile.Attachments.interior)
      r ((lad a b).erase r) φ := by
  have he := place_root hab (Or.inr rfl) (lad_interior hab hr)
  change place a b 3 r (if r a = 1 ∨ r a = 4 then 1 else 2, 1) = r at he
  by_cases hc : r a = 1 ∨ r a = 4
  · rw [ite_eq_left hc] at he ⊢
    exact ⟨_, from_chart (v := cornerPts) hab hr (lad_card hab)
      (fun _ hz => (lad_iff_interior hab).mpr hz) he (by decide)⟩
  · rw [ite_eq_right hc] at he ⊢
    exact ⟨_, from_chart (v := innerPts) hab hr (lad_card hab)
      (fun _ hz => (lad_iff_interior hab).mpr hz) he (by decide)⟩

open scoped Classical in
private def addLeaf (φ : Fin 3 → Vertex d) (y : Vertex d) : Fin 4 → Vertex d :=
  Fin.lastCases (motive := fun _ => Vertex d) y φ

open scoped Classical in
private theorem addLeaf_last (φ : Fin 3 → Vertex d) (y : Vertex d) :
    addLeaf φ y (Fin.last 3) = y := by rfl

open scoped Classical in
private theorem addLeaf_old (φ : Fin 3 → Vertex d) (y : Vertex d) (i : Fin 3) :
    addLeaf φ y i.castSucc = φ i := by simp [addLeaf]

open scoped Classical in
private theorem turn_around {x y : Vertex d} : neighbor x y ↔ neighbor y x := by
  constructor <;> rintro ⟨i, hi, hh⟩ <;> exact ⟨i, by omega, fun j hj => (hh j hj).symm⟩

open scoped Classical in
private theorem append_leaf (hab : a ≠ b) (j : Fin (2 * d - 2)) (hr : r ∈ sq a b)
    {φ : Fin 3 → Vertex d}
    (hφ : ShapeMap Sandpile.Attachments.square r ((sq a b).erase r) φ)
    (hopp : φ 1 = sqOpp a b r) :
    ShapeMap Sandpile.Attachments.leafSquare r
      ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r)
      (addLeaf φ (sqLeaf a b j (sqOpp a b r))) := by
  let y := sqLeaf a b j (sqOpp a b r)
  have hy : y ∉ sq a b := sqLeaf_out hab j (sqOpp_mem hab hr)
  have hy' : y ≠ r := fun h => hy (h.symm ▸ hr)
  have ha : neighbor (sqOpp a b r) y := sqLeaf_adj hab j (sqOpp_mem hab hr)
  have hroot : ¬neighbor y r := fun h =>
    sqOpp_ne hab hr (sq_neighbor_unique hab (sqOpp_mem hab hr) hr hy ha (turn_around.mp h))
  have hmem (i : Fin 3) : φ i ∈ (sq a b).erase r :=
    hφ.image ▸ Finset.mem_image_of_mem φ (Finset.mem_univ i)
  have hne (i : Fin 3) : φ i ≠ y :=
    fun h => hy (h ▸ Finset.mem_of_mem_erase (hmem i))
  have hinc (i : Fin 3) : neighbor (φ i) y ↔ i = 1 := by
    refine ⟨fun h => hφ.inj ?_, ?_⟩
    · rw [hopp]
      exact sq_neighbor_unique hab (Finset.mem_of_mem_erase (hmem i)) (sqOpp_mem hab hr) hy h ha
    · rintro rfl; rwa [hopp]
  have hi : Function.Injective (addLeaf φ y) := by
    intro k l
    induction k using Fin.lastCases <;> induction l using Fin.lastCases
    · exact fun _ => rfl
    · intro he
      rw [addLeaf_last, addLeaf_old] at he
      exact False.elim (hne _ he.symm)
    · intro he
      rw [addLeaf_last, addLeaf_old] at he
      exact False.elim (hne _ he)
    · intro he
      rw [addLeaf_old, addLeaf_old] at he
      exact congrArg Fin.castSucc (hφ.inj he)
  refine ⟨Finset.notMem_erase _ _, hi, ?_, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      induction i using Fin.lastCases with
      | last =>
        rw [addLeaf_last]
        exact Finset.mem_erase.mpr ⟨hy', Finset.mem_insert_self _ _⟩
      | cast i =>
        rw [addLeaf_old]
        obtain ⟨hn, hm⟩ := Finset.mem_erase.mp (hmem i)
        exact Finset.mem_erase.mpr ⟨hn, Finset.mem_insert_of_mem hm⟩
    · rw [Finset.card_image_of_injective _ hi,
        Finset.card_erase_of_mem (Finset.mem_insert_of_mem hr), ext_card hab j hr,
        Finset.card_univ, Fintype.card_fin]
  · have hb : ∀ i k : Fin 3, Sandpile.Attachments.leafSquare.bonds i.castSucc k.castSucc =
        Sandpile.Attachments.square.bonds i k := by decide
    have hl : ∀ i : Fin 3, Sandpile.Attachments.leafSquare.bonds i.castSucc (Fin.last 3) =
        if i = 1 then 1 else 0 := by decide
    have hd : ¬neighbor y y := by rintro ⟨i, hi, _⟩; simp at hi
    intro i k
    induction i using Fin.lastCases <;> induction k using Fin.lastCases
    · rw [addLeaf_last, ite_eq_right hd]
      decide
    · rw [addLeaf_last, addLeaf_old, Sandpile.Attachments.leafSquare.symm, hl,
        turn_around, hinc]
      split_ifs <;> rfl
    · rw [addLeaf_last, addLeaf_old, hl, hinc]
      split_ifs <;> rfl
    · rw [addLeaf_old, addLeaf_old, hb, hφ.bonds]
  · have hx : ∀ i : Fin 3, Sandpile.Attachments.leafSquare.exits i.castSucc =
        Sandpile.Attachments.square.exits i := by decide
    intro i
    induction i using Fin.lastCases
    · rw [addLeaf_last, ite_eq_right hroot]
      decide
    · rw [addLeaf_old, hx, hφ.exits]

open scoped Classical in
theorem leaf_map (hab : a ≠ b) (j : Fin (2 * d - 2)) (hr : r ∈ sq a b) :
    ∃ φ, ShapeMap Sandpile.Attachments.leafSquare r
      ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r) φ :=
  ⟨_, append_leaf hab j hr (square_chart hab hr) (square_opposite hab hr)⟩

end Sandpile.Density.Shell

end

end Papers.sandpile_density
