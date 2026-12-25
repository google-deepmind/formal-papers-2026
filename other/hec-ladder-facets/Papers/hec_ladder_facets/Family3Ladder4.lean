module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two Ladder Families of Facets of the Holographic Entropy Cone",
Hexagon 2612.05294v1 (2026), https://hexagonmath.org/2612.05294v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/hec-ladder-facets/tree/f0c88645a68632d08205919476f2792d7a343a85
-/

public import Papers.hec_ladder_facets.Family3Ladder3

/-!
# Family3Ladder4

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-! ## 4. All-`k` `r = 4` Even-Parity Vanishing via 4-Round Base-Party Flower5 BFS (690 Configs) -/

/-- Auxiliary definition `baseRoleOfFin7Of3` in `Family3Ladder4`. -/
def baseRoleOfFin7Of3 (q : Fin 7) : Fin 10 :=
  if h : q.val < 6 then ⟨q.val, by omega⟩ else ⟨9, by decide⟩

theorem partyRole3_liftBaseParty (k : Nat) (q : Fin 7) :
    partyRole3 k (liftBaseParty k q) = baseRoleOfFin7Of3 q := by
  unfold partyRole3 liftBaseParty baseRoleOfFin7Of3
  by_cases h : q.val < 6
  · simp [h]
  · have hnot6 : ¬ (6 + k < 6) := by omega
    simp [h, hnot6]

/-- Auxiliary definition `isBaseRole3` in `Family3Ladder4`. -/
def isBaseRole3 (r : Fin 10) : Bool := r.val < 6 || r.val == 9

/-- Exact 4-round Flower5 BFS rank and `(base party q : Fin 7, heavy slot hIdx : Fin 5)` witness
    for all 137 non-saturating ladder `(4-role, adj_bc)` configurations of `k24_3ladder_G1`. -/
def bfs3Info (r0 r1 r2 r3 : Fin 10) (a0 a1 a2 : Bool) : Nat × Fin 7 × Fin 5 :=
  match r0.val, r1.val, r2.val, r3.val, a0, a1, a2 with

  | 0, 1, 2, 6, false, false, false => (1, ⟨4, by decide⟩, ⟨3, by decide⟩)
  | 0, 1, 2, 8, false, false, false => (1, ⟨4, by decide⟩, ⟨3, by decide⟩)
  | 0, 1, 3, 6, false, false, false => (1, ⟨4, by decide⟩, ⟨3, by decide⟩)
  | 0, 1, 3, 8, false, false, false => (1, ⟨5, by decide⟩, ⟨3, by decide⟩)
  | 0, 1, 7, 8, false, false, true => (2, ⟨2, by decide⟩, ⟨2, by decide⟩)
  | 0, 1, 8, 7, false, false, false => (2, ⟨2, by decide⟩, ⟨2, by decide⟩)
  | 0, 1, 8, 9, false, false, false => (1, ⟨5, by decide⟩, ⟨2, by decide⟩)
  | 0, 2, 3, 6, false, false, false => (1, ⟨5, by decide⟩, ⟨3, by decide⟩)
  | 0, 2, 3, 8, false, false, false => (1, ⟨5, by decide⟩, ⟨3, by decide⟩)
  | 0, 2, 4, 7, false, false, false => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 2, 5, 7, false, false, false => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 2, 7, 6, false, false, false => (2, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 2, 7, 8, false, false, false => (2, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 2, 7, 9, false, false, false => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 4, 7, false, false, false => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 4, 8, false, false, false => (2, ⟨2, by decide⟩, ⟨4, by decide⟩)
  | 0, 3, 5, 7, false, false, false => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 7, 6, false, false, false => (2, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 7, 8, false, false, false => (2, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 7, 8, false, false, true => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 7, 9, false, false, false => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 8, 7, false, false, false => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 0, 3, 8, 9, false, false, false => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 0, 4, 7, 8, false, false, true => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 0, 4, 8, 7, false, false, false => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 0, 4, 8, 9, false, false, false => (1, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 0, 5, 7, 8, false, false, true => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 0, 5, 7, 9, false, false, false => (1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 5, 8, 7, false, false, false => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 0, 7, 7, 8, false, false, true => (3, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 7, 8, 6, false, true, false => (3, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 7, 8, 7, false, false, false => (3, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 7, 8, 8, false, true, false => (3, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 7, 8, 9, false, false, false => (2, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 7, 8, 9, false, true, false => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 0, 8, 7, 6, false, false, false => (3, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 8, 7, 8, false, false, false => (3, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 0, 8, 7, 9, false, false, false => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 1, 2, 3, 6, false, false, false => (1, ⟨5, by decide⟩, ⟨3, by decide⟩)
  | 1, 2, 3, 8, false, false, false => (1, ⟨5, by decide⟩, ⟨3, by decide⟩)
  | 1, 2, 6, 7, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 2, 6, 9, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 3, 4, 8, false, false, false => (2, ⟨2, by decide⟩, ⟨4, by decide⟩)
  | 1, 3, 6, 7, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 3, 6, 9, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 3, 7, 8, false, false, true => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 1, 3, 8, 7, false, false, false => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 1, 3, 8, 9, false, false, false => (2, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 1, 4, 8, 9, false, false, false => (1, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 1, 5, 6, 9, false, false, false => (1, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 6, 7, 8, false, false, true => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 6, 8, 7, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 6, 8, 9, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 8, 6, 7, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1, 8, 6, 9, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 3, 4, 6, false, false, false => (1, ⟨5, by decide⟩, ⟨3, by decide⟩)
  | 2, 3, 4, 7, false, false, false => (1, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 3, 5, 7, false, false, false => (1, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 3, 6, 7, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 3, 6, 9, false, false, false => (1, ⟨5, by decide⟩, ⟨2, by decide⟩)
  | 2, 3, 7, 6, false, false, false => (2, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 3, 7, 8, false, false, false => (2, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 4, 6, 7, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 4, 6, 9, false, false, false => (1, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 4, 7, 9, false, false, false => (1, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 2, 5, 6, 7, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 6, 7, 6, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 6, 7, 8, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 6, 7, 9, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 7, 6, 7, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 2, 7, 6, 9, false, false, false => (2, ⟨4, by decide⟩, ⟨1, by decide⟩)
  | 3, 4, 5, 8, false, false, false => (1, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 3, 4, 6, 7, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 4, 6, 8, false, false, false => (2, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 3, 4, 6, 9, false, false, false => (1, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 4, 7, 8, false, false, false => (2, ⟨5, by decide⟩, ⟨2, by decide⟩)
  | 3, 4, 7, 8, false, false, true => (2, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 3, 4, 7, 9, false, false, false => (1, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 3, 4, 8, 6, false, false, false => (2, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 3, 4, 8, 7, false, false, false => (2, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 3, 5, 6, 7, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 5, 7, 8, false, false, true => (2, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 3, 5, 8, 7, false, false, false => (2, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 3, 5, 8, 9, false, false, false => (1, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 3, 6, 7, 6, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 6, 7, 8, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 6, 7, 8, false, false, true => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 6, 7, 9, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 6, 8, 7, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 6, 8, 9, false, false, false => (2, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 3, 7, 6, 7, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 7, 6, 9, false, false, false => (2, ⟨4, by decide⟩, ⟨1, by decide⟩)
  | 3, 7, 7, 8, false, false, true => (3, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 3, 7, 8, 6, false, true, false => (3, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 3, 7, 8, 7, false, false, false => (3, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 3, 7, 8, 8, false, true, false => (3, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 3, 7, 8, 9, false, false, false => (2, ⟨5, by decide⟩, ⟨1, by decide⟩)
  | 3, 8, 6, 7, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 3, 8, 6, 9, false, false, false => (2, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 3, 8, 7, 6, false, false, false => (3, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 3, 8, 7, 8, false, false, false => (3, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 4, 5, 6, 9, false, false, false => (1, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 4, 5, 7, 9, false, false, false => (1, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 4, 6, 7, 8, false, false, true => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 4, 6, 8, 7, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 4, 6, 8, 9, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 4, 7, 8, 9, false, false, false => (2, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 4, 7, 8, 9, false, true, false => (2, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 4, 8, 6, 7, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 4, 8, 6, 9, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 4, 8, 7, 9, false, false, false => (2, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 5, 6, 7, 8, false, false, true => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 5, 6, 7, 9, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 5, 6, 8, 7, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 5, 7, 6, 9, false, false, false => (2, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 5, 8, 6, 7, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 6, 7, 7, 8, false, false, true => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 6, 7, 8, 6, false, true, false => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 6, 7, 8, 7, false, false, false => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 6, 7, 8, 8, false, true, false => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 6, 7, 8, 9, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 6, 7, 8, 9, false, true, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 6, 8, 7, 6, false, false, false => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 6, 8, 7, 8, false, false, false => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 6, 8, 7, 9, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 7, 6, 7, 8, false, false, true => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 7, 6, 8, 7, false, false, false => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 7, 6, 8, 9, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 7, 8, 6, 7, false, false, false => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 7, 8, 6, 7, true, false, false => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 7, 8, 6, 9, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 7, 8, 6, 9, true, false, false => (3, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 8, 6, 7, 6, false, false, false => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 8, 6, 7, 8, false, false, false => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 8, 6, 7, 9, false, false, false => (3, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 8, 7, 6, 7, false, false, false => (4, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 8, 7, 6, 9, false, false, false => (3, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | _, _, _, _, _, _, _ => (0, ⟨0, by decide⟩, ⟨0, by decide⟩)

/-- Auxiliary definition `bfs3Rank` in `Family3Ladder4`. -/
def bfs3Rank (rv : Fin 4 → Fin 10) (adj : Fin 4 → Bool) : Nat :=
  (bfs3Info (rv ⟨0, by decide⟩) (rv ⟨1, by decide⟩) (rv ⟨2, by decide⟩) (rv ⟨3, by decide⟩)
    (adj ⟨0, by decide⟩) (adj ⟨1, by decide⟩) (adj ⟨2, by decide⟩)).1

/-- Auxiliary definition `insertBasePos3` in `Family3Ladder4`. -/
def insertBasePos3 (rv : Fin 4 → Fin 10) (qr : Fin 10) : Fin 5 :=
  ⟨sumFin 4 (fun i => if (rv i).val < qr.val then 1 else 0), by
    have hle : ∀ (m : Nat) (f : Fin m → Bool), sumFin m (fun i => if f i then 1 else 0) ≤ m := by
      intro m; induction m with
      | zero => intro _; exact Nat.le_refl 0
      | succ n ih => intro f; simp only [sumFin]; have := ih (fun i => f i.castSucc); cases f (Fin.last n) <;> simp <;> omega
    have := hle 4 (fun i => decide ((rv i).val < qr.val))
    have heq : sumFin 4 (fun i => if (rv i).val < qr.val then 1 else 0) =
        sumFin 4 (fun i => if decide ((rv i).val < qr.val) then 1 else 0) := by
      apply sumFin_congr; intro i; by_cases h : (rv i).val < qr.val <;> simp [h]
    omega⟩

/-- Adjacency vector after inserting a base role at `pos : Fin 5`: slots `pos - 1` and `pos` cannot be `(7, 8)`. -/
def insertAdj3 (adj : Fin 4 → Bool) (pos : Fin 5) (i : Fin 5) : Bool :=
  if h1 : i.val + 1 < pos.val then adj ⟨i.val, by have := pos.isLt; omega⟩
  else if i.val + 1 == pos.val || i.val == pos.val then false
  else if h : i.val - 1 < 4 then adj ⟨i.val - 1, h⟩
  else false

/-- Adjacency vector after dropping slot `j : Fin 5` from a 5-tuple (dropping NEVER creates a new `pts[i+1] = pts[i] + 1`). -/
def dropAdj3 (adj5 : Fin 5 → Bool) (j : Fin 5) (i : Fin 4) : Bool :=
  if h1 : i.val + 1 < j.val then adj5 ⟨i.val, by have := j.isLt; omega⟩
  else if i.val + 1 == j.val then false
  else if h : i.val + 1 < 5 then adj5 ⟨i.val + 1, h⟩
  else false

/-- Auxiliary definition `checkBfs3Code` in `Family3Ladder4`. -/
def checkBfs3Code (code : Nat) : Bool :=
  let r0 : Fin 10 := ⟨code / 1000 % 10, by omega⟩
  let r1 : Fin 10 := ⟨code / 100 % 10, by omega⟩
  let r2 : Fin 10 := ⟨code / 10 % 10, by omega⟩
  let r3 : Fin 10 := ⟨code % 10, by omega⟩
  if validRole4Of3 r0 r1 r2 r3 then
    allFin 8 (fun ab =>
      let a0 := ab.val.testBit 0; let a1 := ab.val.testBit 1; let a2 := ab.val.testBit 2
      if validAdj4Of3 r0 r1 r2 r3 a0 a1 a2 then
        let rv := mkVec4Of3 r0 r1 r2 r3
        let adj := mkVec4Of3 a0 a1 a2 false
        let info := bfs3Info r0 r1 r2 r3 a0 a1 a2
        if info.1 == 0 then
          (isBaseRole3 r0 && isBaseRole3 r1 && isBaseRole3 r2 && isBaseRole3 r3) ||
          (evalRoleDiff3 4 rv adj (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b)) == 0)
        else
          let qr := baseRoleOfFin7Of3 info.2.1
          let disj := (r0 != qr) && (r1 != qr) && (r2 != qr) && (r3 != qr)
          let pos := insertBasePos3 rv qr
          let rv5 := insertSlot rv pos qr
          let adj5 := insertAdj3 adj pos
          let fl5ok := evalRoleDiff3 5 rv5 adj5 (fun b => Int.ofNat (slotStarEntropy (flower5SlotW info.2.2) b)) == 0
          let decr := allFin 5 (fun j => if j == pos then true else decide (bfs3Rank (dropSlot rv5 j) (dropAdj3 adj5 j) < info.1))
          disj && fl5ok && decr
      else true)
  else true

theorem checkBfs3_c0 : allPow2 12 0 (fun c => if c < 2500 then checkBfs3Code c else true) = true := by decide
theorem checkBfs3_c1 : allPow2 12 2500 (fun c => if c < 5000 then checkBfs3Code c else true) = true := by decide
theorem checkBfs3_c2 : allPow2 12 5000 (fun c => if c < 7500 then checkBfs3Code c else true) = true := by decide
theorem checkBfs3_c3 : allPow2 12 7500 (fun c => if c < 10000 then checkBfs3Code c else true) = true := by decide

theorem adjBC3_insertSlot (k : Nat) (pts : Fin 4 → Fin (6 + k + 1))
    (pos : Fin 5) (q : Fin 7) :
    adjBC3 (insertSlot pts pos (liftBaseParty k q)) = insertAdj3 (adjBC3 pts) pos := by
  have hqr_not78 : baseRoleOfFin7Of3 q ≠ ⟨7, by decide⟩ ∧ baseRoleOfFin7Of3 q ≠ ⟨8, by decide⟩ := by
    unfold baseRoleOfFin7Of3; by_cases hq6 : q.val < 6
    · simp only [hq6, ↓reduceDIte]; constructor <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
    · simp [hq6]
  funext i; unfold adjBC3 insertAdj3
  by_cases h1 : i.val + 1 < pos.val
  · have hlt5 : i.val + 1 < 5 := by omega
    have hlt4 : i.val + 1 < 4 := by omega
    have hi_lt : i.val < pos.val := by omega
    simp only [h1, hlt5, hlt4, ↓reduceDIte]
    have hp0 : insertSlot pts pos (liftBaseParty k q) i = pts ⟨i.val, by omega⟩ := by unfold insertSlot; simp [hi_lt]
    have hp1 : insertSlot pts pos (liftBaseParty k q) ⟨i.val + 1, hlt5⟩ = pts ⟨i.val + 1, hlt4⟩ := by unfold insertSlot; simp [h1]
    rw [hp0, hp1]
  · by_cases h2 : i.val + 1 = pos.val ∨ i.val = pos.val
    · have hb : (i.val + 1 == pos.val || i.val == pos.val) = true := by
        rcases h2 with h | h <;> simp [h]
      simp only [h1, hb, ↓reduceDIte, ↓reduceIte]
      by_cases hlt5 : i.val + 1 < 5
      · simp only [hlt5, ↓reduceDIte]
        rcases h2 with h | h
        · have hp1 : insertSlot pts pos (liftBaseParty k q) ⟨i.val + 1, hlt5⟩ = liftBaseParty k q := by
            unfold insertSlot; have hnotlt : ¬ (i.val + 1 < pos.val) := (by omega); simp [h]
          rw [hp1, partyRole3_liftBaseParty k q, beq_false_of_ne hqr_not78.2]; simp
        · have hp0 : insertSlot pts pos (liftBaseParty k q) i = liftBaseParty k q := by
            unfold insertSlot; have hnotlt : ¬ (i.val < pos.val) := (by omega); simp [h]
          rw [hp0, partyRole3_liftBaseParty k q, beq_false_of_ne hqr_not78.1]; simp
      · simp [hlt5]
    · have hbf : (i.val + 1 == pos.val || i.val == pos.val) = false := by
        have hne1 : i.val + 1 ≠ pos.val := fun h => h2 (Or.inl h)
        have hne2 : i.val ≠ pos.val := fun h => h2 (Or.inr h)
        simp [beq_false_of_ne hne1, beq_false_of_ne hne2]
      have hgt : pos.val < i.val := by omega
      have hm1_lt4 : i.val - 1 < 4 := by omega
      simp only [h1, hbf, Bool.false_eq_true, hm1_lt4, ↓reduceIte, ↓reduceDIte]
      by_cases hlt5 : i.val + 1 < 5
      · have hlt4 : (i.val - 1) + 1 < 4 := by omega
        simp only [hlt5, hlt4, ↓reduceDIte]
        have hp0 : insertSlot pts pos (liftBaseParty k q) i = pts ⟨i.val - 1, hm1_lt4⟩ := by
          unfold insertSlot; have hnl : ¬ (i.val < pos.val) := (by omega); have hne : ¬ (i.val = pos.val) := (by omega); simp [hnl, hne]
        have hp1 : insertSlot pts pos (liftBaseParty k q) ⟨i.val + 1, hlt5⟩ = pts ⟨(i.val - 1) + 1, hlt4⟩ := by
          unfold insertSlot; have hnl : ¬ (i.val + 1 < pos.val) := (by omega); have hne : ¬ (i.val + 1 = pos.val) := (by omega)
          simp only [hnl, hne, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
        rw [hp0, hp1]
      · have hnl4 : ¬ ((i.val - 1) + 1 < 4) := by omega
        simp [hlt5, hnl4]

theorem adjBC3_dropSlot (k : Nat) (pts5 : Fin 5 → Fin (6 + k + 1))
    (hinc5 : ∀ a b : Fin 5, a.val < b.val → (pts5 a).val < (pts5 b).val)
    (j : Fin 5) :
    adjBC3 (dropSlot pts5 j) = dropAdj3 (adjBC3 pts5) j := by
  funext i; unfold adjBC3 dropAdj3
  by_cases h1 : i.val + 1 < j.val
  · have hlt4 : i.val + 1 < 4 := by omega
    have hlt5 : i.val + 1 < 5 := by omega
    have hi_lt : i.val < j.val := by omega
    simp only [h1, hlt4, hlt5, ↓reduceDIte]
    have hd0 : dropSlot pts5 j i = pts5 ⟨i.val, by omega⟩ := by unfold dropSlot; simp [hi_lt]
    have hd1 : dropSlot pts5 j ⟨i.val + 1, hlt4⟩ = pts5 ⟨i.val + 1, hlt5⟩ := by unfold dropSlot; simp [h1]
    rw [hd0, hd1]
  · by_cases h2 : i.val + 1 = j.val
    · have hb2 : (i.val + 1 == j.val) = true := beq_iff_eq.mpr h2
      simp only [h1, hb2, ↓reduceDIte, ↓reduceIte]
      by_cases hlt4 : i.val + 1 < 4
      · simp only [hlt4, ↓reduceDIte]
        have hi_lt : i.val < j.val := by omega
        have hnotlt : ¬ (i.val + 1 < j.val) := by omega
        have hd0 : dropSlot pts5 j i = pts5 ⟨i.val, by omega⟩ := by unfold dropSlot; simp [hi_lt]
        have hd1 : dropSlot pts5 j ⟨i.val + 1, hlt4⟩ = pts5 ⟨i.val + 2, by omega⟩ := by unfold dropSlot; simp [hnotlt]
        have hgap1 := hinc5 ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (Nat.lt_succ_self i.val)
        have hgap2 := hinc5 ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩ (Nat.lt_succ_self (i.val + 1))
        have hne_succ : (dropSlot pts5 j ⟨i.val + 1, hlt4⟩).val ≠ (dropSlot pts5 j i).val + 1 := by
          rw [hd0, hd1]; omega
        simp [hne_succ]
      · simp [hlt4]
    · have hne2 : (i.val + 1 == j.val) = false := beq_false_of_ne h2
      have hge : j.val ≤ i.val := by omega
      have hlt5_i : i.val + 1 < 5 := by omega
      simp only [h1, hne2, Bool.false_eq_true, hlt5_i, ↓reduceIte, ↓reduceDIte]
      by_cases hlt4 : i.val + 1 < 4
      · have hlt5_2 : (i.val + 1) + 1 < 5 := by omega
        simp only [hlt4, hlt5_2, ↓reduceDIte]
        have hnl0 : ¬ (i.val < j.val) := by omega
        have hnl1 : ¬ (i.val + 1 < j.val) := by omega
        have hd0 : dropSlot pts5 j i = pts5 ⟨i.val + 1, hlt5_i⟩ := by unfold dropSlot; simp [hnl0]
        have hd1 : dropSlot pts5 j ⟨i.val + 1, hlt4⟩ = pts5 ⟨(i.val + 1) + 1, hlt5_2⟩ := by unfold dropSlot; simp [hnl1]
        rw [hd0, hd1]
      · have hnl5 : ¬ ((i.val + 1) + 1 < 5) := by omega
        simp [hlt4, hnl5]

theorem family3_bfs_step (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (hsat : ∀ w : Fin (6 + k + 1) → Nat,
      evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0)
    (n : Nat)
    (ih : ∀ (pts : Fin 4 → Fin (6 + k + 1)),
      (∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val) →
      bfs3Rank (fun s => partyRole3 k (pts s)) (adjBC3 pts) ≤ n →
      evalPhys D (evenParityInt (tupleMask pts (fun _ => true))) = 0)
    (pts : Fin 4 → Fin (6 + k + 1))
    (hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val)
    (hrk : bfs3Rank (fun s => partyRole3 k (pts s)) (adjBC3 pts) ≤ n + 1) :
    evalPhys D (evenParityInt (tupleMask pts (fun _ => true))) = 0 := by
  let r0 := partyRole3 k (pts ⟨0, by decide⟩); let r1 := partyRole3 k (pts ⟨1, by decide⟩)
  let r2 := partyRole3 k (pts ⟨2, by decide⟩); let r3 := partyRole3 k (pts ⟨3, by decide⟩)
  let a0 := adjBC3 pts ⟨0, by decide⟩; let a1 := adjBC3 pts ⟨1, by decide⟩; let a2 := adjBC3 pts ⟨2, by decide⟩
  let rv := fun s => partyRole3 k (pts s)
  by_cases hle : bfs3Rank rv (adjBC3 pts) ≤ n
  · exact ih pts hinc hle
  · have hrk_eq : (bfs3Info r0 r1 r2 r3 a0 a1 a2).1 = n + 1 := by
      unfold bfs3Rank at hrk hle; dsimp only [rv, r0, r1, r2, r3, a0, a1, a2] at hrk hle ⊢; omega
    have hrv_eq : rv = mkVec4Of3 r0 r1 r2 r3 := by
      funext ⟨sv, hsv⟩; match sv with | 0 | 1 | 2 | 3 => rfl | m + 4 => omega
    have hadj_eq : adjBC3 pts = mkVec4Of3 a0 a1 a2 false := by
      funext ⟨sv, hsv⟩; match sv with | 0 | 1 | 2 => rfl | 3 => unfold adjBC3 mkVec4Of3; simp | m + 4 => omega
    have hvalR : validRole4Of3 r0 r1 r2 r3 = true := by
      unfold validRole4Of3
      rw [partyRole3_validPair k (hinc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)),
          partyRole3_validPair k (hinc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)),
          partyRole3_validPair k (hinc ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))]; rfl
    have hvalA : validAdj4Of3 r0 r1 r2 r3 a0 a1 a2 = true := by
      have ha_imp : ∀ i : Fin 3, adjBC3 pts ⟨i.val, by omega⟩ = true →
          (partyRole3 k (pts ⟨i.val, by omega⟩)).val = 7 ∧ (partyRole3 k (pts ⟨i.val + 1, by omega⟩)).val = 8 := by
        intro i hi; unfold adjBC3 at hi
        have hlt : i.val + 1 < 4 := by omega
        simp only [hlt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
        exact ⟨congrArg Fin.val hi.1.1, congrArg Fin.val hi.1.2⟩
      unfold validAdj4Of3
      have h0 : (!a0 || (r0.val == 7 && r1.val == 8)) = true := by cases h : a0; simp; rcases ha_imp ⟨0, by decide⟩ h with ⟨h7, h8⟩; dsimp only [r0, r1]; rw [h7, h8]; decide
      have h1 : (!a1 || (r1.val == 7 && r2.val == 8)) = true := by cases h : a1; simp; rcases ha_imp ⟨1, by decide⟩ h with ⟨h7, h8⟩; dsimp only [r1, r2]; rw [h7, h8]; decide
      have h2 : (!a2 || (r2.val == 7 && r3.val == 8)) = true := by cases h : a2; simp; rcases ha_imp ⟨2, by decide⟩ h with ⟨h7, h8⟩; dsimp only [r2, r3]; rw [h7, h8]; decide
      rw [h0, h1, h2]; rfl
    let code : Nat := r0.val * 1000 + r1.val * 100 + r2.val * 10 + r3.val
    have hcode_lt : code < 10000 := by have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega
    have hchk : checkBfs3Code code = true := by
      by_cases h0 : code < 2500
      · simpa [h0] using (allPow2_eq_true_iff 12 0 _).mp checkBfs3_c0 code (Nat.zero_le _) (by omega)
      · by_cases h1 : code < 5000
        · simpa [h1] using (allPow2_eq_true_iff 12 2500 _).mp checkBfs3_c1 code (by omega) (by omega)
        · by_cases h2 : code < 7500
          · simpa [h2] using (allPow2_eq_true_iff 12 5000 _).mp checkBfs3_c2 code (by omega) (by omega)
          · simpa [hcode_lt] using (allPow2_eq_true_iff 12 7500 _).mp checkBfs3_c3 code (by omega) (by omega)
    unfold checkBfs3Code at hchk; dsimp only at hchk
    have hd0 : (⟨code / 1000 % 10, by omega⟩ : Fin 10) = r0 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
    have hd1 : (⟨code / 100 % 10, by omega⟩ : Fin 10) = r1 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
    have hd2 : (⟨code / 10 % 10, by omega⟩ : Fin 10) = r2 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
    have hd3 : (⟨code % 10, by omega⟩ : Fin 10) = r3 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
    rw [hd0, hd1, hd2, hd3, hvalR] at hchk; simp only [↓reduceIte] at hchk
    let abv : Nat := (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0)
    have hab_lt : abv < 8 := by dsimp [abv]; cases a0 <;> cases a1 <;> cases a2 <;> decide
    have hab_bits : abv.testBit 0 = a0 ∧ abv.testBit 1 = a1 ∧ abv.testBit 2 = a2 := by dsimp [abv]; cases a0 <;> cases a1 <;> cases a2 <;> decide
    have h1 := allFin_eq_true_iff.mp hchk ⟨abv, hab_lt⟩
    dsimp only at h1; rw [hab_bits.1, hab_bits.2.1, hab_bits.2.2, hvalA] at h1
    have hne0 : ((bfs3Info r0 r1 r2 r3 a0 a1 a2).1 == 0) = false := beq_false_of_ne (by omega)
    simp only [↓reduceIte, hne0, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨hdisj, hfl5⟩, hdecr⟩
    let q := (bfs3Info r0 r1 r2 r3 a0 a1 a2).2.1
    let hIdx := (bfs3Info r0 r1 r2 r3 a0 a1 a2).2.2
    let qr := baseRoleOfFin7Of3 q
    let pos := insertBasePos3 (mkVec4Of3 r0 r1 r2 r3) qr
    let pts5 := insertSlot pts pos (liftBaseParty k q)
    have hdisj_i : ∀ i : Fin 4, rv i ≠ qr := by
      intro ⟨iv, hiv⟩; simp only [bne_iff_ne] at hdisj
      match iv with | 0 => exact hdisj.1.1.1 | 1 => exact hdisj.1.1.2 | 2 => exact hdisj.1.2 | 3 => exact hdisj.2 | m + 4 => omega
    have hord_iff : ∀ i : Fin 4, (pts i).val < (liftBaseParty k q).val ↔ (rv i).val < qr.val := by
      intro i; dsimp only [rv, qr]; unfold partyRole3 liftBaseParty baseRoleOfFin7Of3
      by_cases hq6 : q.val < 6
      · simp only [hq6, ↓reduceDIte]
        by_cases hp6 : (pts i).val < 6
        · simp [hp6]
        · by_cases hpk : (pts i).val < 6 + k
          · simp only [hp6, hpk, ↓reduceDIte, ↓reduceIte]
            cases (((pts i).val - 6) % 3 == 0) <;> cases (((pts i).val - 6) % 3 == 1) <;> simp <;> omega
          · simp [hp6, hpk]; omega
      · simp only [hq6, ↓reduceDIte]
        by_cases hp6 : (pts i).val < 6
        · simp [hp6]; omega
        · by_cases hpk : (pts i).val < 6 + k
          · simp only [hp6, hpk, ↓reduceDIte, ↓reduceIte]
            cases (((pts i).val - 6) % 3 == 0) <;> cases (((pts i).val - 6) % 3 == 1) <;> simp <;> omega
          · have := (pts i).isLt; simp [hp6, hpk]; omega
    have hord_rev : ∀ i : Fin 4, (liftBaseParty k q).val < (pts i).val ↔ qr.val < (rv i).val := by
      intro i
      have hne_r : (rv i).val ≠ qr.val := fun h => hdisj_i i (Fin.ext h)
      have hne_p : (pts i).val ≠ (liftBaseParty k q).val := fun h =>
        hdisj_i i ((congrArg (partyRole3 k) (Fin.ext h)).trans (partyRole3_liftBaseParty k q))
      have := hord_iff i; omega
    have hleft : ∀ i : Fin 4, i.val < pos.val → (pts i).val < (liftBaseParty k q).val := by
      intro i hip; rw [hord_iff i]
      apply Decidable.byContradiction; intro hnot
      have hge : ∀ j : Fin 4, i.val ≤ j.val → ¬ ((rv j).val < qr.val) := by
        intro j hij hltj
        by_cases heq : i.val = j.val
        · have : i = j := Fin.ext heq; subst this; exact hnot hltj
        · exact hnot ((hord_iff i).mp (Nat.lt_trans (hinc i j (by omega)) ((hord_iff j).mpr hltj)))
      have hsum_le : pos.val ≤ i.val := by
        dsimp only [pos]; unfold insertBasePos3; rw [← hrv_eq]
        have hbound : ∀ (m : Nat) (f : Fin m → Bool) (k0 : Nat),
            (∀ j : Fin m, k0 ≤ j.val → f j = false) → sumFin m (fun j => if f j then 1 else 0) ≤ k0 := by
          intro m; induction m with
          | zero => intro _ _ _; exact Nat.zero_le _
          | succ m' ihm =>
            intro f k0 h0; simp only [sumFin]
            by_cases hkm : k0 ≤ m'
            · rw [h0 (Fin.last m') hkm]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact ihm (fun j => f j.castSucc) k0 (fun j hj => h0 j.castSucc hj)
            · have hle : sumFin m' (fun j => if f j.castSucc then 1 else 0) ≤ m' := by
                clear h0 ihm; induction m' with | zero => exact Nat.le_refl 0 | succ m'' ih'' => simp only [sumFin]; have := ih'' (fun j => f j.castSucc); cases f (Fin.last m'').castSucc <;> simp <;> omega
              cases f (Fin.last m') <;> simp <;> omega
        have h1 := hbound 4 (fun j => decide ((rv j).val < qr.val)) i.val (fun j hj => decide_eq_false (hge j hj))
        have h2 : sumFin 4 (fun j => if (rv j).val < qr.val then 1 else 0) =
            sumFin 4 (fun j => if decide ((rv j).val < qr.val) then 1 else 0) := by
          apply sumFin_congr; intro j; by_cases h : (rv j).val < qr.val <;> simp [h]
        dsimp only; rw [h2]; exact h1
      omega
    have hright : ∀ i : Fin 4, pos.val ≤ i.val → (liftBaseParty k q).val < (pts i).val := by
      intro i hip; rw [hord_rev i]
      have hne_r : (rv i).val ≠ qr.val := fun h => hdisj_i i (Fin.ext h)
      apply Decidable.byContradiction; intro hnot
      have hlti : (rv i).val < qr.val := by omega
      have hlt_all : ∀ j : Fin 4, j.val ≤ i.val → (rv j).val < qr.val := by
        intro j hji
        by_cases heq : j.val = i.val
        · have : j = i := Fin.ext heq; subst this; exact hlti
        · exact (hord_iff j).mp (Nat.lt_trans (hinc j i (by omega)) ((hord_iff i).mpr hlti))
      have hsum_ge : i.val + 1 ≤ pos.val := by
        dsimp only [pos]; unfold insertBasePos3; rw [← hrv_eq]
        have hlb : ∀ (m : Nat) (f : Fin m → Bool) (k0 : Nat),
            k0 ≤ m → (∀ j : Fin m, j.val < k0 → f j = true) → k0 ≤ sumFin m (fun j => if f j then 1 else 0) := by
          intro m; induction m with
          | zero => intro _ k0 hk _; omega
          | succ m' ihm =>
            intro f k0 hk h1; simp only [sumFin]
            by_cases hkm : k0 ≤ m'
            · have := ihm (fun j => f j.castSucc) k0 hkm (fun j hj => h1 j.castSucc hj)
              cases f (Fin.last m') <;> simp <;> omega
            · have hk_eq : k0 = m' + 1 := (by omega); subst hk_eq
              rw [h1 (Fin.last m') (by simp)]
              have := ihm (fun j => f j.castSucc) m' (Nat.le_refl _) (fun j hj => h1 j.castSucc (by dsimp; omega))
              simp; omega
        have h1 := hlb 4 (fun j => decide ((rv j).val < qr.val)) (i.val + 1) i.isLt (fun j hj => decide_eq_true (hlt_all j (by omega)))
        have h2 : sumFin 4 (fun j => if (rv j).val < qr.val then 1 else 0) =
            sumFin 4 (fun j => if decide ((rv j).val < qr.val) then 1 else 0) := by
          apply sumFin_congr; intro j; by_cases h : (rv j).val < qr.val <;> simp [h]
        dsimp only; rw [h2]; exact h1
      omega
    have hinc5 : ∀ a b : Fin 5, a.val < b.val → (pts5 a).val < (pts5 b).val :=
      insertSlot_strictMono pts hinc (liftBaseParty k q) pos hleft hright
    have hrv5 : (fun s : Fin 5 => partyRole3 k (pts5 s)) = insertSlot (mkVec4Of3 r0 r1 r2 r3) pos qr := by
      funext s; dsimp only [pts5]; unfold insertSlot
      split; rw [← hrv_eq]; split; exact partyRole3_liftBaseParty k q; rw [← hrv_eq]
    have hadj5 : adjBC3 pts5 = insertAdj3 (mkVec4Of3 a0 a1 a2 false) pos := by
      dsimp only [pts5]; rw [adjBC3_insertSlot, hadj_eq]
    have hdrop_adj : ∀ j : Fin 5, adjBC3 (dropSlot pts5 j) = dropAdj3 (adjBC3 pts5) j :=
      adjBC3_dropSlot k pts5 hinc5
    have hdrop_self : dropSlot pts5 pos = pts := dropSlot_insertSlot_self pts pos (liftBaseParty k q)
    rw [← hdrop_self]
    apply evalPhys_evenParity_flower5_step D hbell pts5 hinc5 hIdx pos
    · apply hsat
      have hconv : (fun X => Int.ofNat (starEntropy (tupleWeight pts5 (flower5SlotW hIdx)) X)) =
          fun X => Int.ofNat (slotStarEntropy (flower5SlotW hIdx) (fun i => X (pts5 i))) := by funext X; rw [starEntropy_tupleWeight]
      rw [hconv, evalPhys_tuple3 k 5 pts5 hinc5 (fun b => Int.ofNat (slotStarEntropy (flower5SlotW hIdx) b)), hrv5, hadj5]; exact hfl5
    · intro j hj
      apply ih (dropSlot pts5 j) (dropSlot_strictMono pts5 hinc5 j)
      have hdrop_rv : (fun s : Fin 4 => partyRole3 k (dropSlot pts5 j s)) =
          dropSlot (insertSlot (mkVec4Of3 r0 r1 r2 r3) pos qr) j := by
        funext s; unfold dropSlot; split <;> rw [← hrv5]
      rw [hdrop_rv, hdrop_adj j, hadj5]
      have hall := allFin_eq_true_iff.mp hdecr j
      dsimp only [pos, qr, q] at hj ⊢
      simp [hj] at hall
      omega

theorem family3_evenParity_card4 (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (hsat : ∀ w : Fin (6 + k + 1) → Nat,
      evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0)
    (hanchor : evalPhys D (evenParityInt (liftBasePred k (baseG1Pred42 baseG1AnchorIdx))) = 0) :
    ∀ M : Fin (6 + k + 1) → Bool, cardBool M = 4 → evalPhys D (evenParityInt M) = 0 := by
  have hbase42 := evalPhys_base42_eq_zero_of_G1_sat k D hbell
    (fun i => hsat _ (family3_baseG1_sat k i)) hanchor
  have hInd : ∀ (n : Nat) (pts : Fin 4 → Fin (6 + k + 1))
      (hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val),
      bfs3Rank (fun s => partyRole3 k (pts s)) (adjBC3 pts) ≤ n →
      evalPhys D (evenParityInt (tupleMask pts (fun _ => true))) = 0 := by
    intro n; induction n with
    | zero =>
      intro pts hinc hrk
      let r0 := partyRole3 k (pts ⟨0, by decide⟩); let r1 := partyRole3 k (pts ⟨1, by decide⟩)
      let r2 := partyRole3 k (pts ⟨2, by decide⟩); let r3 := partyRole3 k (pts ⟨3, by decide⟩)
      let a0 := adjBC3 pts ⟨0, by decide⟩; let a1 := adjBC3 pts ⟨1, by decide⟩; let a2 := adjBC3 pts ⟨2, by decide⟩
      let rv := fun s => partyRole3 k (pts s)
      have hrv_eq : rv = mkVec4Of3 r0 r1 r2 r3 := by
        funext ⟨sv, hsv⟩; match sv with | 0 | 1 | 2 | 3 => rfl | m + 4 => omega
      have hadj_eq : adjBC3 pts = mkVec4Of3 a0 a1 a2 false := by
        funext ⟨sv, hsv⟩; match sv with | 0 | 1 | 2 => rfl | 3 => unfold adjBC3 mkVec4Of3; simp | m + 4 => omega
      have hvalR : validRole4Of3 r0 r1 r2 r3 = true := by
        unfold validRole4Of3
        rw [partyRole3_validPair k (hinc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)),
            partyRole3_validPair k (hinc ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)),
            partyRole3_validPair k (hinc ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))]; rfl
      have hvalA : validAdj4Of3 r0 r1 r2 r3 a0 a1 a2 = true := by
        have ha_imp : ∀ i : Fin 3, adjBC3 pts ⟨i.val, by omega⟩ = true →
            (partyRole3 k (pts ⟨i.val, by omega⟩)).val = 7 ∧ (partyRole3 k (pts ⟨i.val + 1, by omega⟩)).val = 8 := by
          intro i hi; unfold adjBC3 at hi
          have hlt : i.val + 1 < 4 := by omega
          simp only [hlt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
          exact ⟨congrArg Fin.val hi.1.1, congrArg Fin.val hi.1.2⟩
        unfold validAdj4Of3
        have h0 : (!a0 || (r0.val == 7 && r1.val == 8)) = true := by cases h : a0; simp; rcases ha_imp ⟨0, by decide⟩ h with ⟨h7, h8⟩; dsimp only [r0, r1]; rw [h7, h8]; decide
        have h1 : (!a1 || (r1.val == 7 && r2.val == 8)) = true := by cases h : a1; simp; rcases ha_imp ⟨1, by decide⟩ h with ⟨h7, h8⟩; dsimp only [r1, r2]; rw [h7, h8]; decide
        have h2 : (!a2 || (r2.val == 7 && r3.val == 8)) = true := by cases h : a2; simp; rcases ha_imp ⟨2, by decide⟩ h with ⟨h7, h8⟩; dsimp only [r2, r3]; rw [h7, h8]; decide
        rw [h0, h1, h2]; rfl
      let code : Nat := r0.val * 1000 + r1.val * 100 + r2.val * 10 + r3.val
      have hcode_lt : code < 10000 := by have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega
      have hchk : checkBfs3Code code = true := by
        by_cases h0 : code < 2500
        · simpa [h0] using (allPow2_eq_true_iff 12 0 _).mp checkBfs3_c0 code (Nat.zero_le _) (by omega)
        · by_cases h1 : code < 5000
          · simpa [h1] using (allPow2_eq_true_iff 12 2500 _).mp checkBfs3_c1 code (by omega) (by omega)
          · by_cases h2 : code < 7500
            · simpa [h2] using (allPow2_eq_true_iff 12 5000 _).mp checkBfs3_c2 code (by omega) (by omega)
            · simpa [hcode_lt] using (allPow2_eq_true_iff 12 7500 _).mp checkBfs3_c3 code (by omega) (by omega)
      unfold checkBfs3Code at hchk; dsimp only at hchk
      have hd0 : (⟨code / 1000 % 10, by omega⟩ : Fin 10) = r0 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
      have hd1 : (⟨code / 100 % 10, by omega⟩ : Fin 10) = r1 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
      have hd2 : (⟨code / 10 % 10, by omega⟩ : Fin 10) = r2 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
      have hd3 : (⟨code % 10, by omega⟩ : Fin 10) = r3 := Fin.ext (by dsimp [code]; have := r0.isLt; have := r1.isLt; have := r2.isLt; have := r3.isLt; omega)
      rw [hd0, hd1, hd2, hd3, hvalR] at hchk; simp only [↓reduceIte] at hchk
      let abv : Nat := (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0)
      have hab_lt : abv < 8 := by dsimp [abv]; cases a0 <;> cases a1 <;> cases a2 <;> decide
      have hab_bits : abv.testBit 0 = a0 ∧ abv.testBit 1 = a1 ∧ abv.testBit 2 = a2 := by dsimp [abv]; cases a0 <;> cases a1 <;> cases a2 <;> decide
      have h1 := allFin_eq_true_iff.mp hchk ⟨abv, hab_lt⟩
      dsimp only at h1; rw [hab_bits.1, hab_bits.2.1, hab_bits.2.2, hvalA] at h1
      have hrk0 : (bfs3Info r0 r1 r2 r3 a0 a1 a2).1 = 0 := by
        unfold bfs3Rank at hrk; dsimp only [rv, r0, r1, r2, r3, a0, a1, a2] at hrk ⊢; omega
      simp only [↓reduceIte, hrk0, beq_self_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ | hk4
      · let toBase : Fin 4 → Fin 7 := fun i => if h : (pts i).val < 6 then ⟨(pts i).val, by omega⟩ else ⟨6, by decide⟩
        have hlift_eq : ∀ i : Fin 4, liftBaseParty k (toBase i) = pts i := by
          intro i
          have hbi : isBaseRole3 (rv i) = true := by
            rcases i with ⟨iv, hiv⟩; match iv with | 0 => exact hb0 | 1 => exact hb1 | 2 => exact hb2 | 3 => exact hb3 | m + 4 => omega
          dsimp only [toBase]; unfold liftBaseParty
          by_cases h6 : (pts i).val < 6
          · simp [h6]
          · have hO : (pts i).val = 6 + k := by
              dsimp only [rv] at hbi; unfold isBaseRole3 partyRole3 at hbi
              by_cases hlt : (pts i).val < 6 + k
              · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte] at hbi
                split at hbi <;> (try split at hbi) <;> simp at hbi
              · have := (pts i).isLt; omega
            simp only [h6, ↓reduceDIte]; exact Fin.ext hO.symm
        have hM_eq : tupleMask pts (fun _ => true) = liftBasePred k (tupleMask toBase (fun _ => true)) := by
          have htm := tupleMask_liftBaseParty_eq_liftBasePred k toBase (fun _ => true)
          have hcomp : (fun i => liftBaseParty k (toBase i)) = pts := funext hlift_eq
          rw [hcomp] at htm; exact htm
        have hcard4 : cardBool (tupleMask toBase (fun _ => true)) = 4 := by
          have hinjB : ∀ a b : Fin 4, toBase a = toBase b → a = b := fun a b h =>
            inj_of_strictMono hinc a b (by rw [← hlift_eq a, ← hlift_eq b, h])
          have h1 := cardBool_tupleMask_and toBase hinjB (fun _ => true) (fun _ => true)
          have hlhs : (fun p : Fin 7 => tupleMask toBase (fun _ => true) p && true) = tupleMask toBase (fun _ => true) := by funext p; simp
          rw [hlhs] at h1; rw [h1]; decide
        rw [hM_eq]; exact hbase42 (tupleMask toBase (fun _ => true)) (Or.inl hcard4)
      · apply evalPhys_evenParity_k4_step D hbell pts hinc
        apply hsat
        have hconv : (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) =
            fun X => Int.ofNat (slotStarEntropy (fun _ => 1) (fun i => X (pts i))) := by funext X; rw [starEntropy_tupleWeight]
        rw [hconv, evalPhys_tuple3 k 4 pts hinc (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b))]
        change evalRoleDiff3 4 rv (adjBC3 pts) (fun b => Int.ofNat (slotStarEntropy (fun _ => 1) b)) = 0
        rw [hrv_eq, hadj_eq]; exact hk4
    | succ n ih => exact family3_bfs_step k D hbell hsat n ih
  intro M hM4
  let pts : Fin 4 → Fin (6 + k + 1) := fun i => sortedTupleOfPred M ⟨i.val, by omega⟩
  have hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val :=
    fun a b hab => sortedTupleOfPred_strictMono M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
  have hmask : tupleMask pts (fun _ => true) = M := by
    have h1 := tupleMask_sortedTupleOfPred M
    funext p; rw [← h1]; unfold tupleMask; congr 1
    have hcast : ∀ (m : Nat) (hm : m = cardBool M),
        sumFin m (fun i => if true && (sortedTupleOfPred M ⟨i.val, by omega⟩ == p) then 1 else 0) =
        sumFin (cardBool M) (fun i => if true && (sortedTupleOfPred M i == p) then 1 else 0) := by
      intro m hm; subst hm; rfl
    exact hcast 4 hM4.symm
  rw [← hmask]
  exact hInd (bfs3Rank (fun s => partyRole3 k (pts s)) (adjBC3 pts)) pts hinc (Nat.le_refl _)

/-! ## 5. All-`k` `|M| = 2p ≥ 6` Even-Parity Vanishing (Monotonicity + Hybrid Order-Free / 16-Triple Ordered Certificate) -/

/-- Every term `X` in `termsL3 k ++ termsR3 k` is monotone non-decreasing on `A`-ladder,
    monotone non-increasing on `B`-ladder, and monotone non-decreasing on `C`-ladder! -/
theorem family3_term_ladder_monotone (k : Nat) (e : Nat × (Fin (6 + k + 1) → Bool))
    (he : e ∈ termsL3 k ++ termsR3 k) :
    (∀ p q : Fin (6 + k + 1), partyRole3 k p = ⟨6, by decide⟩ → partyRole3 k q = ⟨6, by decide⟩ →
      p.val < q.val → e.2 p = true → e.2 q = true) ∧
    (∀ p q : Fin (6 + k + 1), partyRole3 k p = ⟨7, by decide⟩ → partyRole3 k q = ⟨7, by decide⟩ →
      p.val < q.val → e.2 q = true → e.2 p = true) ∧
    (∀ p q : Fin (6 + k + 1), partyRole3 k p = ⟨8, by decide⟩ → partyRole3 k q = ⟨8, by decide⟩ →
      p.val < q.val → e.2 p = true → e.2 q = true) := by
  have hRoleA : ∀ p, partyRole3 k p = ⟨6, by decide⟩ → 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 0 := by
    intro p hp; unfold partyRole3 at hp
    by_cases h6 : p.val < 6
    · simp [h6] at hp; have := congrArg Fin.val hp; dsimp at this; omega
    · by_cases hlt : p.val < 6 + k
      · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte] at hp
        by_cases h0 : (p.val - 6) % 3 = 0
        · exact ⟨by omega, hlt, h0⟩
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hp; split at hp <;> simp at hp
      · simp [h6, hlt] at hp
  have hRoleB : ∀ p, partyRole3 k p = ⟨7, by decide⟩ → 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 1 := by
    intro p hp; unfold partyRole3 at hp
    by_cases h6 : p.val < 6
    · simp [h6] at hp; have := congrArg Fin.val hp; dsimp at this; omega
    · by_cases hlt : p.val < 6 + k
      · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte] at hp
        by_cases h0 : (p.val - 6) % 3 = 0
        · simp [h0] at hp
        · by_cases h1 : (p.val - 6) % 3 = 1
          · exact ⟨by omega, hlt, h1⟩
          · simp [beq_false_of_ne h0, beq_false_of_ne h1] at hp
      · simp [h6, hlt] at hp
  have hRoleC : ∀ p, partyRole3 k p = ⟨8, by decide⟩ → 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 2 := by
    intro p hp; unfold partyRole3 at hp
    by_cases h6 : p.val < 6
    · simp [h6] at hp; have := congrArg Fin.val hp; dsimp at this; omega
    · by_cases hlt : p.val < 6 + k
      · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte] at hp
        by_cases h0 : (p.val - 6) % 3 = 0
        · simp [h0] at hp
        · by_cases h1 : (p.val - 6) % 3 = 1
          · simp [h1] at hp
          · exact ⟨by omega, hlt, by omega⟩
      · simp [h6, hlt] at hp
  unfold termsL3 termsR3 at he; simp only [List.mem_append, mem_listOfFin_iff3] at he
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp hq hlt hpe
    have hpc := hRoleA p hp; have hqc := hRoleA q hq
    have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 ∧
        (p.val - 6) % 3 ≠ 1 ∧ (p.val - 6) % 3 ≠ 2 := by omega
    rcases he with (((⟨i, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | (((⟨j, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · dsimp only at *; rw [sub3BaseL_eq_baseRole3L, hp, hq] at *; exact hpe
    · dsimp only at *; unfold sub3StepAL isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3 at *
      simp [hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2.1, hpc.1, hpc.2.1, hpc.2.2] at hpe
      have hge : t.val + 1 ≤ (q.val - 6) / 3 := by omega
      simp [hqc.1, hqc.2.1, hqc.2.2, hge]
    · dsimp only at *; unfold sub3StepBL isZRem3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 at *
      simp [hpne.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2.1, hpc.1, hpc.2.1, hpc.2.2] at hpe
      have hge : t.val + 1 ≤ (q.val - 6) / 3 := by omega
      simp [hqc.1, hqc.2.1, hqc.2.2, hge]
    · dsimp only at *; unfold sub3StepCL isA3 isALadGe3 at *; simp [hqc.1, hqc.2.1, hqc.2.2]
    · dsimp only at *; rw [sub3BaseR_eq_baseRole3R, hp, hq] at *; exact hpe
    · dsimp only at *; unfold sub3StepAR isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3 at *
      simp [hpne.2.1, hpne.2.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2.1, hpc.1, hpc.2.1, hpc.2.2] at hpe
      have hge : t.val ≤ (q.val - 6) / 3 := by omega
      simp [hqc.1, hqc.2.1, hqc.2.2, hge]
    · dsimp only at *; unfold sub3StepBR isZRem3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 at *
      simp [hpne.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2.1, hpc.1, hpc.2.1, hpc.2.2] at hpe
      have hge : t.val + 1 ≤ (q.val - 6) / 3 := by omega
      simp [hqc.1, hqc.2.1, hqc.2.2, hge]
    · dsimp only at *; unfold sub3StepCR isA3 isALadGe3 at *; simp [hqc.1, hqc.2.1, hqc.2.2]
  · intro p q hp hq hlt hqe
    have hpc := hRoleB p hp; have hqc := hRoleB q hq
    have hqne : q.val ≠ 0 ∧ q.val ≠ 1 ∧ q.val ≠ 2 ∧ q.val ≠ 3 ∧ q.val ≠ 4 ∧ q.val ≠ 5 ∧
        (q.val - 6) % 3 ≠ 0 ∧ (q.val - 6) % 3 ≠ 2 := by omega
    rcases he with (((⟨i, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | (((⟨j, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · dsimp only at *; rw [sub3BaseL_eq_baseRole3L, hp, hq] at *; exact hqe
    · dsimp only at *; unfold sub3StepAL isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3 at *
      simp [hqne.2.1, hqne.2.2.1, hqne.2.2.2.1, hqne.2.2.2.2.1, hqne.2.2.2.2.2.1, hqc.1, hqc.2.1, hqc.2.2] at hqe
      have hdiv : (p.val - 6) / 3 < t.val := by omega
      simp [hpc.1, hpc.2.1, hpc.2.2, hdiv]
    · dsimp only at *; unfold sub3StepBL isZRem3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 at *
      simp [hqne.2.1, hqne.2.2.2.2.1, hqne.2.2.2.2.2.1, hqc.1, hqc.2.1, hqc.2.2] at hqe
      have hdiv : (p.val - 6) / 3 < t.val + 1 := by omega
      simp [hpc.1, hpc.2.1, hpc.2.2, hdiv]
    · dsimp only at *; unfold sub3StepCL isA3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 at *
      simp [hqne.1, hqne.2.1, hqne.2.2.2.1, hqne.2.2.2.2.1, hqne.2.2.2.2.2.1, hqc.1, hqc.2.1, hqc.2.2] at hqe
      have hdiv : (p.val - 6) / 3 < t.val := by omega
      simp [hpc.1, hpc.2.1, hpc.2.2, hdiv]
    · dsimp only at *; rw [sub3BaseR_eq_baseRole3R, hp, hq] at *; exact hqe
    · dsimp only at *; unfold sub3StepAR isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3 at *
      simp [hqne.2.1, hqne.2.2.1, hqne.2.2.2.1, hqne.2.2.2.2.1, hqne.2.2.2.2.2.1, hqc.1, hqc.2.1, hqc.2.2] at hqe
      have hdiv : (p.val - 6) / 3 < t.val := by omega
      simp [hpc.1, hpc.2.1, hpc.2.2, hdiv]
    · dsimp only at *; unfold sub3StepBR isZRem3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 at *
      simp [hqne.2.1, hqne.2.2.2.2.1, hqne.2.2.2.2.2.1, hqc.1, hqc.2.1, hqc.2.2] at hqe
      have hdiv : (p.val - 6) / 3 < t.val := by omega
      simp [hpc.1, hpc.2.1, hpc.2.2, hdiv]
    · dsimp only at *; unfold sub3StepCR isA3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 at *
      simp [hqne.1, hqne.2.1, hqne.2.2.2.1, hqne.2.2.2.2.1, hqne.2.2.2.2.2.1, hqc.1, hqc.2.1, hqc.2.2] at hqe
      have hdiv : (p.val - 6) / 3 < t.val := by omega
      simp [hpc.1, hpc.2.1, hpc.2.2, hdiv]
  · intro p q hp hq hlt hpe
    have hpc := hRoleC p hp; have hqc := hRoleC q hq
    have hpne : p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ 3 ∧ p.val ≠ 4 ∧ p.val ≠ 5 ∧
        (p.val - 6) % 3 ≠ 0 ∧ (p.val - 6) % 3 ≠ 1 := by omega
    rcases he with (((⟨i, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | (((⟨j, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · dsimp only at *; rw [sub3BaseL_eq_baseRole3L, hp, hq] at *; exact hpe
    · dsimp only at *; unfold sub3StepAL isC3 isCLadGe3 at *; simp [hqc.1, hqc.2.1, hqc.2.2]
    · dsimp only at *; unfold sub3StepBL isZRem3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 at *
      simp [hpne.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2.1, hpc.1, hpc.2.1, hpc.2.2] at hpe
      have hge : t.val + 1 ≤ (q.val - 6) / 3 := by omega
      simp [hqc.1, hqc.2.1, hqc.2.2, hge]
    · dsimp only at *; unfold sub3StepCL isA3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 at *
      simp [hpne.1, hpne.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2.1, hpc.1, hpc.2.1, hpc.2.2] at hpe
      have hge : t.val + 1 ≤ (q.val - 6) / 3 := by omega
      simp [hqc.1, hqc.2.1, hqc.2.2, hge]
    · dsimp only at *; rw [sub3BaseR_eq_baseRole3R, hp, hq] at *; exact hpe
    · dsimp only at *; unfold sub3StepAR isC3 isCLadGe3 at *; simp [hqc.1, hqc.2.1, hqc.2.2]
    · dsimp only at *; unfold sub3StepBR isZRem3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 at *
      simp [hpne.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2.1, hpc.1, hpc.2.1, hpc.2.2] at hpe
      have hge : t.val + 1 ≤ (q.val - 6) / 3 := by omega
      simp [hqc.1, hqc.2.1, hqc.2.2, hge]
    · dsimp only at *; unfold sub3StepCR isA3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 at *
      simp [hpne.1, hpne.2.1, hpne.2.2.2.1, hpne.2.2.2.2.1, hpne.2.2.2.2.2.1, hpc.1, hpc.2.1, hpc.2.2] at hpe
      have hge : t.val ≤ (q.val - 6) / 3 := by omega
      simp [hqc.1, hqc.2.1, hqc.2.2, hge]

end HECK24

end

end Papers.hec_ladder_facets
