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

public import Papers.sandpile_density.PortClusterDegree

/-!
# Connectivity of the square and ladder cores after one deletion

In a two-row rectangle, deleting one site leaves at least one row intact.
Each surviving site reaches that row by taking at most one rung.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

/-- After deleting any site, a predicate preserved along the remaining edges
propagates from any surviving site to every other one. -/
def RobustCore {d : ℕ} (C : Finset (Vertex d)) : Prop :=
  3 ≤ C.card ∧
  ∀ (r : Vertex d) (P : Vertex d → Prop),
    (∀ x ∈ C, x ≠ r → ∀ y ∈ C, y ≠ r → neighbor x y → P x → P y) →
    ∀ x ∈ C, x ≠ r → P x → ∀ y ∈ C, y ≠ r → P y

variable {d n : ℕ} {a b : Fin d}

private def site (a b : Fin d) (i : Fin (n + 1) × Fin 2) : Vertex d :=
  fun k => if k = a then (i.1.val : ℤ) + 1 else if k = b then (i.2.val : ℤ) + 1 else 1

private theorem along_row (Q : Fin (n + 1) → Prop)
    (step : ∀ i j : Fin (n + 1), ((i.val : ℤ) - j.val).natAbs = 1 → Q i → Q j)
    (i : Fin (n + 1)) : Q i ↔ Q 0 := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    let j : Fin (n + 1) := ⟨i, by omega⟩
    have hij : Q ⟨i+1, hi⟩ ↔ Q j :=
      ⟨step _ _ (by dsimp [j]; omega), step _ _ (by dsimp [j]; omega)⟩
    exact hij.trans (ih (by omega))

private theorem two_rows (hab : a ≠ b) (n : ℕ) {C : Finset (Vertex d)}
    (hC : C = Finset.univ.image (site (n := n) a b)) (hcard : 3 ≤ C.card) :
    RobustCore C := by
  refine ⟨hcard, ?_⟩
  intro r P step x hx hxr hPx y hy hyr
  have hmem (i : Fin (n + 1)) (j : Fin 2) : site a b (i,j) ∈ C := by
    rw [hC]
    exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩
  -- Pick a row different from the deleted site's second coordinate.
  let c : Fin 2 := if r b = 1 then 1 else 0
  have hsafe (i : Fin (n + 1)) : site a b (i,c) ≠ r := by
    intro heq
    have h := congrFun heq b
    simp only [site, ite_eq_right hab.symm, ite_true] at h
    by_cases hr : r b = 1
    · simp [c, hr] at h
    · simp [c, hr] at h
      exact hr h.symm
  have hrow (i : Fin (n + 1)) : P (site a b (i,c)) ↔ P (site a b (0,c) (n := n)) := by
    refine along_row (fun j => P (site a b (j,c))) ?_ i
    intro j k hjk
    refine step _ (hmem j c) (hsafe j) _ (hmem k c) (hsafe k) ⟨a, ?_, ?_⟩
    · simp only [site, ite_true]
      omega
    · intro l hl
      simp only [site, ite_eq_right hl]
  have rung (i : Fin (n + 1)) (u v : Fin 2) (hne : u ≠ v) :
      neighbor (site a b (i,u)) (site a b (i,v)) := by
    refine ⟨b, ?_, ?_⟩
    · simp only [site, ite_eq_right hab.symm, ite_true]
      omega
    · intro l hl
      simp only [site, ite_eq_right hl]
  have hcol (i : Fin (n + 1)) (j : Fin 2) (hj : site a b (i,j) ≠ r) :
      P (site a b (i,j)) ↔ P (site a b (i,c)) := by
    by_cases heq : j = c
    · rw [heq]
    exact ⟨step _ (hmem i j) hj _ (hmem i c) (hsafe i) (rung i j c heq),
           step _ (hmem i c) (hsafe i) _ (hmem i j) hj (rung i c j (Ne.symm heq))⟩
  rw [hC] at hx hy
  obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨k,l⟩, _, rfl⟩ := Finset.mem_image.mp hy
  exact (hcol k l hyr).mpr ((hrow k).mpr ((hrow i).mp ((hcol i j hxr).mp hPx)))

/-- A square survives the deletion of any one site. -/
theorem sq_robust (hab : a ≠ b) : RobustCore (sq a b) := by
  refine two_rows hab 1 rfl ?_
  rw [sq_card hab]
  decide

/-- A ladder survives the deletion of any one site. -/
theorem lad_robust (hab : a ≠ b) : RobustCore (lad a b) := by
  refine two_rows hab 3 rfl ?_
  rw [lad_card hab]
  decide

end Sandpile.Density.Shell

end

end Papers.sandpile_density
