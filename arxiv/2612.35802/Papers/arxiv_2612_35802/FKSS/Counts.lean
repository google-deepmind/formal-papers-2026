/-
Copyright 2026 Duo-Lei Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Duo-Lei Wang, Anti-Ramsey Numbers of Linear Forests with Even-Order Paths,
arXiv:2612.35802v1, https://arxiv.org/abs/2612.35802v1
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
Lean adaptation of the author's companion formalization for the Formal Papers module system.
https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416
-/

public import Papers.arxiv_2612_35802.FKSS.Paths

@[expose] public section

/-! Local edge counts for a pair and its neighbors. -/

namespace Papers.arxiv_2612_35802.FKSS
open Classical
noncomputable section
variable {n : Nat}
variable {M S T P Q : List (Pair n)} {i j k : Pair n} {x y u v : Fin n}
    {U : VSet n} {G : Rel n} {c : Coloring n} {a b : Bool}

/-- Ordered list of vertices outside a matching in the counting argument. -/
abbrev HList (n : Nat) := List (Fin n)
variable {H : HList n}

/-- Numerical indicator of the relation G. -/
def markEdge (G : Rel n) (x y : Fin n) : Nat := if G x y then 1 else 0
/-- Count the endpoints of a pair joined to a vertex. -/
def width (G : Rel n) (i : Pair n) (x : Fin n) :=
  markEdge G (tip i true) x + markEdge G (tip i false) x
/-- Count the possible joins present between two pairs. -/
def cross (G : Rel n) (i j : Pair n) :=
  width G i (tip j true) + width G i (tip j false)
/-- Count joins from a pair to the vertices in H. -/
def toFree (G : Rel n) (i : Pair n) (H : HList n) := (H.map (width G i)).sum
/-- Count joins from a pair to the pairs in P. -/
def toPairs (G : Rel n) (i : Pair n) (P : List (Pair n)) := (P.map (cross G i)).sum

theorem sumBound {α : Type} {L : List α} {f : α → Nat} {d : Nat}
    (h : ∀ x ∈ L, f x ≤ d) : (L.map f).sum ≤ d*L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons, List.length_cons,
      Nat.mul_succ] at *
    have := ih h.2
    omega

theorem singleBound {α : Type} {L : List α} {f : α → Nat} {x : α} {d : Nat}
    (hn : L.Nodup) (h : ∀ y ∈ L, 0 < f y → y = x) (hx : f x ≤ d) : (L.map f).sum ≤ d := by
  induction L with
  | nil => simp
  | cons y L ih =>
    obtain ⟨hy, hl⟩ := List.nodup_cons.mp hn
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.map_cons, List.sum_cons]
    by_cases hz : 0 < f y
    · have he := h.1 hz
      have hh := sumBound (L := L) (f := f) (d := 0) (by
        intro z hZ
        by_cases hp : 0 < f z
        · exact False.elim (hy ((h.2 z hZ hp).trans he.symm ▸ hZ))
        omega)
      simp at hh
      rw [hh, he]; exact hx
    have := ih hl h.2
    omega

theorem widthPos : 0 < width G i x ↔ sees G i x := by
  simp [width, sees, markEdge]
  split <;> split <;> simp_all

theorem widthCap (G : Rel n) (i : Pair n) (x : Fin n) : width G i x ≤ 2 := by
  unfold width markEdge
  split <;> split <;> omega

theorem doubleEdge (h : 1 < width G i x) (b : Bool) : G (tip i b) x := by
  unfold width markEdge at h
  cases b <;> split at h <;> split at h <;> first | assumption | omega

theorem crossCap (G : Rel n) (i j : Pair n) : cross G i j ≤ 4 :=
  Nat.add_le_add (widthCap ..) (widthCap ..)

theorem crossFull (h : 3 < cross G i j) : full G i j := by
  unfold cross at h
  have := widthCap G i (tip j true)
  have := widthCap G i (tip j false)
  intro a b
  cases b <;> exact doubleEdge (by omega) a

theorem noTie (h : ¬ tied G i j) : cross G i j = 0 := by
  have z (b : Bool) : width G i (tip j b) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h'
    obtain ⟨a, ha⟩ := widthPos.mp h'
    exact h ⟨a,b,ha⟩
  simp [cross,z]

theorem crossFlip (hs : ∀ x y, G x y → G y x) (i j : Pair n) : cross G i j = cross G j i := by
  have symm (x y) : markEdge G x y = markEdge G y x := by
    unfold markEdge
    rw [show G x y ↔ G y x from ⟨hs _ _, hs _ _⟩]
  unfold cross width
  rw [symm (tip i true) (tip j true), symm (tip i false) (tip j true),
      symm (tip i true) (tip j false), symm (tip i false) (tip j false)]
  omega

theorem oneNeighborBound (hH : H.Nodup) (hU : ∀ z ∈ H, U z)
    (h : ∀ z, U z → sees G i z → z = x) : toFree G i H ≤ 2 :=
  singleBound hH (fun z hz hp => h z (hU z hz) (widthPos.mp hp)) (widthCap G i x)

theorem toFreeZero (hU : ∀ z ∈ H, U z) (h : ¬ reaches G U i) : toFree G i H = 0 := by
  have hn := sumBound (L := H) (f := width G i) (d := 0) (by
    intro z hz
    exact Nat.le_of_not_gt fun hp => h ⟨z, hU z hz, widthPos.mp hp⟩)
  simpa [toFree] using hn

theorem NoAugment.toFreeBound (B : NoAugment M U G) (hi : i ∈ M)
    (hH : H.Nodup) (hU : ∀ z ∈ H, U z) (hl : 2 ≤ H.length) : toFree G i H ≤ H.length := by
  by_cases h : ∀ x ∈ H, width G i x ≤ 1
  · simpa [toFree] using sumBound h
  obtain ⟨x, hx⟩ := Classical.not_forall.mp h
  have hx' : x ∈ H := by grind
  have hd : 1 < width G i x := by grind
  apply Nat.le_trans _ hl
  refine oneNeighborBound hH hU ?_ (x := x)
  rintro z hz ⟨b,hb⟩
  exact Classical.byContradiction fun hn => B.one hi hz (hU x hx') hn hb (doubleEdge hd (!b))

theorem NoAugment.crossCap (B : NoAugment M U G) (hi : i ∈ M)
    (ha : U (tip j true)) (hb : U (tip j false)) (hne : tip j true ≠ tip j false) :
    cross G i j ≤ 2 := by
  have h1 := widthCap G i (tip j true)
  have h2 := widthCap G i (tip j false)
  unfold cross
  by_cases hp : 1 < width G i (tip j true)
  · have hz : ¬ 0 < width G i (tip j false) := by
      intro hx
      obtain ⟨a, he⟩ := widthPos.mp hx
      exact B.one hi hb ha (Ne.symm hne) he (doubleEdge hp (!a))
    omega
  by_cases hq : 1 < width G i (tip j false)
  · have hz : ¬ 0 < width G i (tip j true) := by
      intro hx
      obtain ⟨a, he⟩ := widthPos.mp hx
      exact B.one hi ha hb hne he (doubleEdge hq (!a))
    omega
  omega

end
end Papers.arxiv_2612_35802.FKSS
