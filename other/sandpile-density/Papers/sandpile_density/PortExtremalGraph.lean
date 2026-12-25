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

public import Papers.sandpile_density.PortExtremalAnalysis

/-!
# Energy identities and the toppled set

These finite-graph calculations apply to every legal firing prefix on a
locally finite undirected graph with multiplicities and no isolated vertices.
They yield the bound on the number of toppled vertices used in Section 2,
the summation by parts estimate in Section 5, and the energy identities in
Section 7 of the paper on toppling records.
-/

namespace Papers.sandpile_density

@[expose] public section

open Filter Topology Asymptotics Finset MeasureTheory

namespace Sandpile.Extremal

section GraphTheory

variable {V : Type*}

section Lists

/-- Helper lemmas for `List.map` + `List.sum` over `ℝ` and `ℕ`. -/
theorem list_map_add (l : List V) (f g : V → ℝ) :
    (l.map (fun y => f y + g y)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_map_sub (l : List V) (f g : V → ℝ) :
    (l.map (fun y => f y - g y)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_map_const (l : List V) (c : ℝ) :
    (l.map (fun _ => c)).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring

theorem list_map_mul_left (l : List V) (c : ℝ) (f : V → ℝ) :
    (l.map (fun y => c * f y)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_map_nonneg (l : List V) (f : V → ℝ) (hf : ∀ y ∈ l, 0 ≤ f y) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a List.mem_cons_self) (ih fun y hy => hf y (List.mem_cons_of_mem a hy))

theorem list_map_le (l : List V) (f g : V → ℝ) (h : ∀ y ∈ l, f y ≤ g y) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem a hy))

theorem list_map_congr (l : List V) (f g : V → ℝ) (h : ∀ y ∈ l, f y = g y) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      h a List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem a hy)]

theorem list_map_natCast (l : List V) (f : V → ℕ) :
    ((l.map f).sum : ℝ) = (l.map (fun y => (f y : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

theorem list_mem_le_sum (l : List V) (f : V → ℝ) (hf : ∀ y ∈ l, 0 ≤ f y)
    {x : V} (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxs
    · linarith [list_map_nonneg as f fun y hy => hf y (List.mem_cons_of_mem x hy)]
    · linarith [hf a List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem a hy)) hxs]

theorem list_sum_sq_cauchy (l : List V) (f : V → ℝ) :
    ((l.map f).sum) ^ 2 ≤ (l.length : ℝ) * (l.map (fun y => f y ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    have hcs : 2 * f a * (as.map f).sum ≤
        (as.length : ℝ) * f a ^ 2 + (as.map (fun y => f y ^ 2)).sum := by
      have h1 : 0 ≤ (as.map (fun y => (f a - f y) ^ 2)).sum :=
        list_map_nonneg as _ fun _ _ => sq_nonneg _
      have hexp : (as.map (fun y => (f a - f y) ^ 2)).sum =
          (as.length : ℝ) * f a ^ 2 - 2 * f a * (as.map f).sum +
            (as.map (fun y => f y ^ 2)).sum := by
        have hc : (as.map (fun y => (f a - f y) ^ 2)).sum =
            (as.map (fun y => f a ^ 2 - 2 * f a * f y + f y ^ 2)).sum :=
          list_map_congr as _ _ fun y _ => by ring
        rw [hc, list_map_add, list_map_sub, list_map_const, list_map_mul_left]
      linarith
    nlinarith

variable [DecidableEq V]

private theorem list_map_sum_eq_finset_sum (l : List V) (S : Finset V) (φ : V → ℝ)
    (hφ : ∀ y ∈ l, y ∉ S → φ y = 0) :
    (l.map φ).sum = ∑ y ∈ S, (l.count y : ℝ) * φ y := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have has : ∀ y ∈ as, y ∉ S → φ y = 0 := fun y hy => hφ y (List.mem_cons_of_mem a hy)
    rw [List.map_cons, List.sum_cons, ih has]
    have hsplit : ∑ y ∈ S, ((a :: as).count y : ℝ) * φ y =
        (∑ y ∈ S, (if y = a then φ y else 0)) + ∑ y ∈ S, (as.count y : ℝ) * φ y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hya : y = a
      · subst hya
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · have h1 : (a == y) = false := by simp [Ne.symm hya]
        simp [List.count_cons, hya, h1]
    rw [hsplit]
    have hhead : ∑ y ∈ S, (if y = a then φ y else 0) = φ a := by
      by_cases ha : a ∈ S
      · rw [Finset.sum_eq_single a]
        · simp
        · intro y _ hya; simp [hya]
        · intro h; exact (h ha).elim
      · rw [hφ a List.mem_cons_self ha]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hya : y ≠ a := fun h => ha (h ▸ hy)
        simp [hya]
    rw [hhead]

private theorem list_map_sum_eq_finset_sum_nat (l : List V) (S : Finset V) (φ : V → ℕ)
    (hφ : ∀ y ∈ l, y ∉ S → φ y = 0) :
    (l.map φ).sum = ∑ y ∈ S, l.count y * φ y := by
  have h := list_map_sum_eq_finset_sum l S (fun y => (φ y : ℝ))
    (fun y hy hyS => by rw [hφ y hy hyS, Nat.cast_zero])
  rw [← list_map_natCast] at h
  have h2 : ∑ y ∈ S, (l.count y : ℝ) * (φ y : ℝ) = ((∑ y ∈ S, l.count y * φ y : ℕ) : ℝ) := by
    push_cast; rfl
  rw [h2] at h
  exact_mod_cast h

end Lists

variable [DecidableEq V]

/-- Vertex degree in `G`. -/
def deg (G : Sandpile.Tip.Graph V) (x : V) : ℕ := (G.adj x).length

/-- Discrete graph Laplacian `Δ_V f(x) = ∑_{y ~ x} (f(y) - f(x))`. -/
def lap (G : Sandpile.Tip.Graph V) (f : V → ℝ) (x : V) : ℝ :=
  ((G.adj x).map f).sum - (deg G x : ℝ) * f x

theorem lap_eq_sum_sub (G : Sandpile.Tip.Graph V) (f : V → ℝ) (x : V) :
    lap G f x = ((G.adj x).map (fun y => f y - f x)).sum := by
  rw [lap, deg, list_map_sub, list_map_const]

/-- A finite set `S` contains the closed 1-neighborhood of the support of `f`. -/
def ClosedOn (G : Sandpile.Tip.Graph V) (S : Finset V) (f : V → ℝ) : Prop :=
  ∀ x, f x ≠ 0 → x ∈ S ∧ ∀ y ∈ G.adj x, y ∈ S

theorem ClosedOn.mem_of_ne {G : Sandpile.Tip.Graph V} {S : Finset V} {f : V → ℝ}
    (h : ClosedOn G S f) {x : V} (hx : f x ≠ 0) : x ∈ S := (h x hx).1

theorem ClosedOn.eq_zero_of_notMem {G : Sandpile.Tip.Graph V} {S : Finset V} {f : V → ℝ}
    (h : ClosedOn G S f) {x : V} (hx : x ∉ S) : f x = 0 := by
  by_contra hne
  exact hx (h x hne).1

theorem ClosedOn.adj_mem {G : Sandpile.Tip.Graph V} {S : Finset V} {f : V → ℝ}
    (h : ClosedOn G S f) {x y : V} (hx : f x ≠ 0) (hy : y ∈ G.adj x) : y ∈ S :=
  (h x hx).2 y hy

theorem ClosedOn.mul_right {G : Sandpile.Tip.Graph V} {S : Finset V} {f : V → ℝ}
    (h : ClosedOn G S f) (g : V → ℝ) : ClosedOn G S (fun x => f x * g x) := by
  intro x hx
  have hf : f x ≠ 0 := fun h0 => hx (by simp [h0])
  exact h x hf

theorem ClosedOn.sub {G : Sandpile.Tip.Graph V} {S : Finset V} {f g : V → ℝ}
    (hf : ClosedOn G S f) (hg : ClosedOn G S g) : ClosedOn G S (fun x => f x - g x) := by
  intro x hx
  by_cases hfx : f x = 0
  · have hgx : g x ≠ 0 := fun h0 => hx (by simp [hfx, h0])
    exact hg x hgx
  · exact hf x hfx

theorem ClosedOn.of_le {G : Sandpile.Tip.Graph V} {S : Finset V} {f g : V → ℝ}
    (hf : ClosedOn G S f) (h0 : ∀ x, 0 ≤ g x) (hle : ∀ x, g x ≤ f x) : ClosedOn G S g := by
  intro x hx
  have hpos : 0 < g x := lt_of_le_of_ne (h0 x) (Ne.symm hx)
  exact hf x (ne_of_gt (hpos.trans_le (hle x)))

theorem ClosedOn.mono {G : Sandpile.Tip.Graph V} {S T : Finset V} {f : V → ℝ}
    (h : ClosedOn G S f) (hST : S ⊆ T) : ClosedOn G T f :=
  fun x hx => ⟨hST (h x hx).1, fun y hy => hST ((h x hx).2 y hy)⟩

/-- Half the directed Dirichlet form from vertices of `S`. It counts each
edge crossing the boundary of `S` with weight one half. Under `ClosedOn G S f`
these boundary terms vanish, and all nonzero terms have both endpoints in `S`. -/
noncomputable def energyBilin (G : Sandpile.Tip.Graph V) (S : Finset V) (f g : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ S, ((G.adj x).map (fun y => (f x - f y) * (g x - g y))).sum

/-- Quadratic Dirichlet energy `ℰ_S(f) = ℰ_S(f, f)`. -/
noncomputable def energy (G : Sandpile.Tip.Graph V) (S : Finset V) (f : V → ℝ) : ℝ :=
  energyBilin G S f f

/-- Half the directed variation from vertices of `S`. When `ClosedOn G S f` holds
this is the sum of absolute jumps over all unordered edges, with multiplicity. -/
noncomputable def tv (G : Sandpile.Tip.Graph V) (S : Finset V) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ S, ((G.adj x).map (fun y => |f x - f y|)).sum

/-- Edge boundary size `|∂_E A|` counting open bonds leaving `A` (with multiplicity). -/
def edgeBoundary (G : Sandpile.Tip.Graph V) (A : Finset V) : ℕ :=
  ∑ x ∈ A, ((G.adj x).map (fun y => if y ∈ A then 0 else 1)).sum

/-- Symmetric adjacency swap for double sums over `S`. -/
theorem double_sum_swap (G : Sandpile.Tip.Graph V) (S : Finset V) (Φ : V → V → ℝ)
    (hΦ : ∀ x y, y ∈ G.adj x → (x ∉ S ∨ y ∉ S) → Φ x y = 0) :
    ∑ x ∈ S, ((G.adj x).map (fun y => Φ x y)).sum =
      ∑ x ∈ S, ((G.adj x).map (fun y => Φ y x)).sum := by
  have hL : ∀ x ∈ S, ((G.adj x).map (fun y => Φ x y)).sum =
      ∑ y ∈ S, ((G.adj x).count y : ℝ) * Φ x y :=
    fun x _ => list_map_sum_eq_finset_sum (G.adj x) S (fun y => Φ x y)
      fun y hy hyS => hΦ x y hy (Or.inr hyS)
  have hR : ∀ x ∈ S, ((G.adj x).map (fun y => Φ y x)).sum =
      ∑ y ∈ S, ((G.adj x).count y : ℝ) * Φ y x :=
    fun x _ => list_map_sum_eq_finset_sum (G.adj x) S (fun y => Φ y x)
      fun y hy hyS => by
        have hsym : x ∈ G.adj y := by
          have hc := List.count_pos_iff.mpr hy
          rw [G.symmetric] at hc
          exact List.count_pos_iff.mp hc
        exact hΦ y x hsym (Or.inl hyS)
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [G.symmetric x y]

theorem energyBilin_comm (G : Sandpile.Tip.Graph V) (S : Finset V) (f g : V → ℝ) :
    energyBilin G S f g = energyBilin G S g f := by
  unfold energyBilin
  congr 1
  refine Finset.sum_congr rfl fun x _ => list_map_congr (G.adj x) _ _ fun y _ => by ring

theorem energy_nonneg (G : Sandpile.Tip.Graph V) (S : Finset V) (f : V → ℝ) :
    0 ≤ energy G S f := by
  unfold energy energyBilin
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
    list_map_nonneg (G.adj x) _ fun y _ => by nlinarith)

theorem energy_sub_eq (G : Sandpile.Tip.Graph V) (S : Finset V) (f₁ f₂ : V → ℝ) :
    energy G S f₂ - energy G S f₁ =
      energy G S (fun x => f₂ x - f₁ x) + 2 * energyBilin G S (fun x => f₂ x - f₁ x) f₁ := by
  unfold energy energyBilin
  have h : ∀ x ∈ S,
      ((G.adj x).map (fun y => (f₂ x - f₂ y) * (f₂ x - f₂ y))).sum -
      ((G.adj x).map (fun y => (f₁ x - f₁ y) * (f₁ x - f₁ y))).sum =
      ((G.adj x).map (fun y => ((f₂ x - f₁ x) - (f₂ y - f₁ y)) *
        ((f₂ x - f₁ x) - (f₂ y - f₁ y)))).sum +
      2 * ((G.adj x).map (fun y => ((f₂ x - f₁ x) - (f₂ y - f₁ y)) * (f₁ x - f₁ y))).sum := by
    intro x _
    rw [← list_map_sub, ← list_map_mul_left, ← list_map_add]
    exact list_map_congr (G.adj x) _ _ fun y _ => by ring
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl h, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem energy_sub_ge (G : Sandpile.Tip.Graph V) (S : Finset V) (f₁ f₂ : V → ℝ) :
    2 * energyBilin G S (fun x => f₂ x - f₁ x) f₁ ≤ energy G S f₂ - energy G S f₁ := by
  linarith [energy_sub_eq G S f₁ f₂, energy_nonneg G S (fun x => f₂ x - f₁ x)]

/-- Discrete Green's first identity: `ℰ_S(f, g) = -∑_{x ∈ S} g(x) Δ_V f(x)`. -/
theorem energyBilin_eq_neg_sum_lap (G : Sandpile.Tip.Graph V) (S : Finset V) (f g : V → ℝ)
    (_hf : ClosedOn G S f) (hg : ClosedOn G S g) :
    energyBilin G S f g = -∑ x ∈ S, g x * lap G f x := by
  have hvan : ∀ x y, y ∈ G.adj x → (x ∉ S ∨ y ∉ S) → (f x - f y) * g y = 0 := by
    intro x y hxy hnot
    rcases hnot with hxS | hyS
    · by_cases hgy : g y = 0
      · simp [hgy]
      · have hsym : x ∈ G.adj y := by
          have hc := List.count_pos_iff.mpr hxy
          rw [G.symmetric] at hc
          exact List.count_pos_iff.mp hc
        exact (hxS (hg.adj_mem hgy hsym)).elim
    · rw [hg.eq_zero_of_notMem hyS, mul_zero]
  have hswap := double_sum_swap G S (fun x y => (f x - f y) * g y) hvan
  have hsplit : ∑ x ∈ S, ((G.adj x).map (fun y => (f x - f y) * (g x - g y))).sum =
      (∑ x ∈ S, ((G.adj x).map (fun y => (f x - f y) * g x)).sum) -
      (∑ x ∈ S, ((G.adj x).map (fun y => (f x - f y) * g y)).sum) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← list_map_sub]
    exact list_map_congr (G.adj x) _ _ fun y _ => by ring
  have hcomb : (∑ x ∈ S, ((G.adj x).map (fun y => (f x - f y) * g x)).sum) -
      (∑ x ∈ S, ((G.adj x).map (fun y => (f y - f x) * g x)).sum) =
      2 * ∑ x ∈ S, (-g x * lap G f x) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← list_map_sub, lap_eq_sum_sub]
    have h1 : ((G.adj x).map (fun y => (f x - f y) * g x - (f y - f x) * g x)).sum =
        ((G.adj x).map (fun y => (2 * (-g x)) * (f y - f x))).sum :=
      list_map_congr (G.adj x) _ _ fun y _ => by ring
    rw [h1, list_map_mul_left]
    ring
  unfold energyBilin
  rw [hsplit, hswap, hcomb]
  have hneg : ∑ x ∈ S, (-g x * lap G f x) = -∑ x ∈ S, g x * lap G f x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hneg]
  ring

/-- `tv` expressed as the sum of positive edge drops. -/
theorem tv_eq_sum_pos_part (G : Sandpile.Tip.Graph V) (S : Finset V) (g : V → ℝ)
    (hg : ClosedOn G S g) :
    tv G S g = ∑ x ∈ S, ((G.adj x).map (fun y => max (g x - g y) 0)).sum := by
  have hvan : ∀ x y, y ∈ G.adj x → (x ∉ S ∨ y ∉ S) → max (g x - g y) 0 = 0 := by
    intro x y hxy hnot
    rcases hnot with hxS | hyS
    · have hgx : g x = 0 := hg.eq_zero_of_notMem hxS
      have hgy : g y = 0 := by
        by_contra hne
        have hsym : x ∈ G.adj y := by
          have hc := List.count_pos_iff.mpr hxy
          rw [G.symmetric] at hc
          exact List.count_pos_iff.mp hc
        exact hxS (hg.adj_mem hne hsym)
      simp [hgx, hgy]
    · have hgy : g y = 0 := hg.eq_zero_of_notMem hyS
      have hgx : g x = 0 := by
        by_contra hne
        exact hyS (hg.adj_mem hne hxy)
      simp [hgx, hgy]
  have hswap := double_sum_swap G S (fun x y => max (g x - g y) 0) hvan
  unfold tv
  have habs : ∀ x ∈ S, ((G.adj x).map (fun y => |g x - g y|)).sum =
      ((G.adj x).map (fun y => max (g x - g y) 0)).sum +
        ((G.adj x).map (fun y => max (g y - g x) 0)).sum := by
    intro x _
    rw [← list_map_add]
    refine list_map_congr (G.adj x) _ _ fun y _ => ?_
    rcases le_total (g x) (g y) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h)]; ring
  rw [Finset.sum_congr rfl habs, Finset.sum_add_distrib, ← hswap]
  ring

/-- `energy` expressed as the sum of squared positive edge drops. -/
theorem energy_eq_sum_pos_part_sq (G : Sandpile.Tip.Graph V) (S : Finset V) (g : V → ℝ)
    (hg : ClosedOn G S g) :
    energy G S g = ∑ x ∈ S, ((G.adj x).map (fun y => (max (g x - g y) 0) ^ 2)).sum := by
  have hvan : ∀ x y, y ∈ G.adj x → (x ∉ S ∨ y ∉ S) → (max (g x - g y) 0) ^ 2 = 0 := by
    intro x y hxy hnot
    rcases hnot with hxS | hyS
    · have hgx : g x = 0 := hg.eq_zero_of_notMem hxS
      have hgy : g y = 0 := by
        by_contra hne
        have hsym : x ∈ G.adj y := by
          have hc := List.count_pos_iff.mpr hxy
          rw [G.symmetric] at hc
          exact List.count_pos_iff.mp hc
        exact hxS (hg.adj_mem hne hsym)
      simp [hgx, hgy]
    · have hgy : g y = 0 := hg.eq_zero_of_notMem hyS
      have hgx : g x = 0 := by
        by_contra hne
        exact hyS (hg.adj_mem hne hxy)
      simp [hgx, hgy]
  have hswap := double_sum_swap G S (fun x y => (max (g x - g y) 0) ^ 2) hvan
  unfold energy energyBilin
  have hsq : ∀ x ∈ S, ((G.adj x).map (fun y => (g x - g y) * (g x - g y))).sum =
      ((G.adj x).map (fun y => (max (g x - g y) 0) ^ 2)).sum +
        ((G.adj x).map (fun y => (max (g y - g x) 0) ^ 2)).sum := by
    intro x _
    rw [← list_map_add]
    refine list_map_congr (G.adj x) _ _ fun y _ => ?_
    rcases le_total (g x) (g y) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, ← hswap]
  ring

/-- Unified Caccioppoli / Hardy identity:
`ℰ_S(w φ) + ∑_{x ∈ S} w(x) φ(x)² Δ_V w(x) = (1/2) ∑_{x ∈ S} ∑_{y ~ x} w(x) w(y) (φ(x) - φ(y))²`.
Used in both the small-pile moment bound and the intermediate-pile support bound. -/
theorem caccioppoli_identity (G : Sandpile.Tip.Graph V) (S : Finset V) (w φ : V → ℝ)
    (hw : ClosedOn G S w) :
    energy G S (fun x => w x * φ x) + ∑ x ∈ S, w x * φ x ^ 2 * lap G w x =
      (1 / 2 : ℝ) * ∑ x ∈ S, ((G.adj x).map (fun y => w x * w y * (φ x - φ y) ^ 2)).sum := by
  have h1 := energyBilin_eq_neg_sum_lap G S w (fun x => w x * φ x ^ 2) hw
    (hw.mul_right (fun x => φ x ^ 2))
  have hdiff : energy G S (fun x => w x * φ x) - energyBilin G S w (fun x => w x * φ x ^ 2) =
      (1 / 2 : ℝ) * ∑ x ∈ S, ((G.adj x).map (fun y => w x * w y * (φ x - φ y) ^ 2)).sum := by
    unfold energy energyBilin
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← list_map_sub]
    exact list_map_congr (G.adj x) _ _ fun y _ => by ring
  linarith

/-- Hardy-type weighted lower bound (`Paper.tex`, Section 7, Small piles). -/
theorem hardy_weighted_le (G : Sandpile.Tip.Graph V) (S : Finset V) (o : V) (w φ : V → ℝ)
    {δ : ℝ} (hw : ClosedOn G S w) (hw0 : ∀ x, 0 ≤ w x) (hφo : φ o = 0)
    (hlap : ∀ x ∈ S, x ≠ o → 0 < w x → δ ≤ lap G w x) :
    δ * ∑ x ∈ S, w x * φ x ^ 2 ≤
      (1 / 2 : ℝ) * ∑ x ∈ S, ((G.adj x).map (fun y => w x * w y * (φ x - φ y) ^ 2)).sum := by
  have hid := caccioppoli_identity G S w φ hw
  have hen := energy_nonneg G S (fun x => w x * φ x)
  have hsum : δ * ∑ x ∈ S, w x * φ x ^ 2 ≤ ∑ x ∈ S, w x * φ x ^ 2 * lap G w x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    by_cases hxo : x = o
    · subst hxo; simp [hφo]
    · rcases (hw0 x).eq_or_lt with hwx | hwx
      · simp [← hwx]
      · have hmul := mul_le_mul_of_nonneg_left (hlap x hx hxo hwx)
          (mul_nonneg hwx.le (sq_nonneg (φ x)))
        linarith
  linarith

/-- Caccioppoli energy bound (`Paper.tex`, Section 7, Intermediate piles). -/
theorem caccioppoli_energy_le (G : Sandpile.Tip.Graph V) (S : Finset V) (o : V) (u φ : V → ℝ)
    (hu : ClosedOn G S u) (hu0 : ∀ x, 0 ≤ u x) (hφo : φ o = 0)
    (hlap : ∀ x ∈ S, x ≠ o → 0 ≤ lap G u x) :
    energy G S (fun x => u x * φ x) ≤
      (1 / 2 : ℝ) * ∑ x ∈ S, ((G.adj x).map (fun y => u x * u y * (φ x - φ y) ^ 2)).sum := by
  have hid := caccioppoli_identity G S u φ hu
  have hsum : 0 ≤ ∑ x ∈ S, u x * φ x ^ 2 * lap G u x := by
    refine Finset.sum_nonneg fun x hx => ?_
    by_cases hxo : x = o
    · subst hxo; simp [hφo]
    · exact mul_nonneg (mul_nonneg (hu0 x) (sq_nonneg (φ x))) (hlap x hx hxo)
  linarith

/-- Bridge from `Sandpile.Tip.Balance` to the discrete Poisson equation `-Δ_V u = m δ_o - η`. -/
theorem balance_to_lap (G : Sandpile.Tip.Graph V) (o : V) (m : ℕ) (η u : V → ℕ)
    (hbal : Sandpile.Tip.Balance G (fun x => if x = o then m else 0) η u) (x : V) :
    -lap G (fun y => (u y : ℝ)) x = (if x = o then (m : ℝ) else 0) - (η x : ℝ) := by
  have hx := hbal x
  have hxR : (η x : ℝ) + (u x : ℝ) * (deg G x : ℝ) =
      (if x = o then (m : ℝ) else 0) + ((G.adj x).map (fun y => (u y : ℝ))).sum := by
    have hcast : ((η x + u x * (G.adj x).length : ℕ) : ℝ) =
        (((if x = o then m else 0) + ((G.adj x).map u).sum : ℕ) : ℝ) := by
      exact_mod_cast hx
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, list_map_natCast] at hcast
    by_cases hxo : x = o
    · simp only [hxo, ↓reduceIte] at hcast ⊢; exact hcast
    · simp only [ite_eq_right hxo, Nat.cast_zero] at hcast ⊢; exact hcast
  unfold lap
  linarith

/-- Normalized Poisson equation `-Δ_V (u/m) = δ_o - η/m`. -/
theorem balance_to_norm_lap (G : Sandpile.Tip.Graph V) (o : V) {m : ℕ} (hm : 0 < m) (η u : V → ℕ)
    (hbal : Sandpile.Tip.Balance G (fun x => if x = o then m else 0) η u) (x : V) :
    -lap G (fun y => (u y : ℝ) / (m : ℝ)) x =
      (if x = o then (1 : ℝ) else 0) - (η x : ℝ) / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := balance_to_lap G o m η u hbal x
  have hscale : lap G (fun y => (u y : ℝ) / (m : ℝ)) x =
      lap G (fun y => (u y : ℝ)) x / (m : ℝ) := by
    unfold lap
    have hmap : ((G.adj x).map (fun y => (u y : ℝ) / (m : ℝ))).sum =
        ((G.adj x).map (fun y => (u y : ℝ))).sum / (m : ℝ) := by
      have : ∀ y, (u y : ℝ) / (m : ℝ) = (m : ℝ)⁻¹ * (u y : ℝ) := fun y => by ring
      rw [list_map_congr (G.adj x) _ _ fun y _ => this y, list_map_mul_left]
      ring
    rw [hmap]
    ring
  rw [hscale, ← neg_div, h1]
  by_cases hxo : x = o
  · simp only [hxo, ↓reduceIte]
    field_simp [hmR.ne']
  · simp only [ite_eq_right hxo, zero_sub, neg_div]

/-- Deterministic killed-walk upper bound (`\eqref{killed}` in Section 5):
if `w ≥ 0` solves `-Δ_V w = f` on the support of `u`, then `∑ u f ≤ m w(o)`. -/
theorem killed_walk_bound (G : Sandpile.Tip.Graph V) (S : Finset V) (o : V) (m : ℕ)
    (η u : V → ℕ) (w f : V → ℝ)
    (hbal : Sandpile.Tip.Balance G (fun x => if x = o then m else 0) η u)
    (hu : ClosedOn G S (fun x => (u x : ℝ))) (hw : ClosedOn G S w) (ho : o ∈ S)
    (hw0 : ∀ x, 0 ≤ w x) (hsol : ∀ x ∈ S, 0 < u x → -lap G w x = f x) :
    ∑ x ∈ S, (u x : ℝ) * f x ≤ (m : ℝ) * w o := by
  have h1 := energyBilin_eq_neg_sum_lap G S (fun x => (u x : ℝ)) w hu hw
  have h2 := energyBilin_eq_neg_sum_lap G S w (fun x => (u x : ℝ)) hw hu
  rw [energyBilin_comm] at h2
  have heq : ∑ x ∈ S, (u x : ℝ) * (-lap G w x) =
      ∑ x ∈ S, w x * (-lap G (fun y => (u y : ℝ)) x) := by
    have ha : -∑ x ∈ S, (u x : ℝ) * lap G w x = ∑ x ∈ S, (u x : ℝ) * (-lap G w x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hb : -∑ x ∈ S, w x * lap G (fun y => (u y : ℝ)) x =
        ∑ x ∈ S, w x * (-lap G (fun y => (u y : ℝ)) x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  have hL : ∑ x ∈ S, (u x : ℝ) * f x = ∑ x ∈ S, (u x : ℝ) * (-lap G w x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rcases Nat.eq_zero_or_pos (u x) with h0 | hpos
    · simp [h0]
    · rw [hsol x hx hpos]
  have hR : ∑ x ∈ S, w x * (-lap G (fun y => (u y : ℝ)) x) =
      (m : ℝ) * w o - ∑ x ∈ S, w x * (η x : ℝ) := by
    have hpt : ∀ x ∈ S, w x * (-lap G (fun y => (u y : ℝ)) x) =
        (if x = o then (m : ℝ) * w o else 0) - w x * (η x : ℝ) := by
      intro x _
      rw [balance_to_lap G o m η u hbal x]
      by_cases hxo : x = o
      · subst hxo; simp; ring
      · simp [hxo]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single o]
    · simp
    · intro x _ hxo; simp [hxo]
    · intro hno; exact (hno ho).elim
  have hsub : 0 ≤ ∑ x ∈ S, w x * (η x : ℝ) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw0 x) (Nat.cast_nonneg _)
  linarith

/-- Adding a nonnegative background configuration preserves legal runs. -/
theorem run_add_bg {G : Sandpile.Tip.Graph V} {start h f : V → ℕ} {t : ℕ}
    (r : Sandpile.Tip.Run G start h f t) (bg : V → ℕ) :
    Sandpile.Tip.Run G (fun x => start x + bg x) (fun x => h x + bg x) f t := by
  induction r with
  | initial => exact Sandpile.Tip.Run.initial
  | @step h f t prev x allow ih =>
    have allow' : (G.adj x).length ≤ h x + bg x := Nat.le_trans allow (Nat.le_add_right _ _)
    have hfire : Sandpile.Tip.fire G (fun y => h y + bg y) x =
        fun y => Sandpile.Tip.fire G h x y + bg y := by
      funext y
      unfold Sandpile.Tip.fire
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]; omega
      · simp only [ite_eq_right hyx, Nat.sub_zero]; omega
    rw [← hfire]
    exact ih.step x allow'

/-- Concatenating two consecutive legal runs. -/
theorem run_trans {G : Sandpile.Tip.Graph V} {s₁ s₂ s₃ f₁ f₂ : V → ℕ} {t₁ t₂ : ℕ}
    (r₁ : Sandpile.Tip.Run G s₁ s₂ f₁ t₁) (r₂ : Sandpile.Tip.Run G s₂ s₃ f₂ t₂) :
    Sandpile.Tip.Run G s₁ s₃ (fun x => f₁ x + f₂ x) (t₁ + t₂) := by
  induction r₂ with
  | initial =>
    simpa only [Nat.add_zero] using r₁
  | @step h f t prev x allow ih =>
    have hbump : (fun y => f₁ y + Sandpile.Tip.bump f x y) =
        Sandpile.Tip.bump (fun y => f₁ y + f y) x := by
      funext y
      unfold Sandpile.Tip.bump
      by_cases hyx : y = x <;> simp [hyx, Nat.add_assoc]
    rw [hbump, ← Nat.add_assoc]
    exact ih.step x allow

/-- Last-toppling grain retention: after any legal run, every toppled site and
each of its neighbors together hold at least one grain. -/
theorem run_neighbor_grain_retention {G : Sandpile.Tip.Graph V} {start h f : V → ℕ} {t : ℕ}
    (r : Sandpile.Tip.Run G start h f t) :
    ∀ x, 0 < f x → ∀ y ∈ G.adj x, 1 ≤ h x + h y := by
  induction r with
  | initial => intro x hx; simp at hx
  | @step h f t prev z allow ih =>
    intro x hx y hy
    by_cases hxz : x = z
    · subst hxz
      have hcnt : 1 ≤ (G.adj x).count y := List.count_pos_iff.mpr hy
      have hy_ge : (G.adj x).count y ≤ Sandpile.Tip.fire G h x y := by
        unfold Sandpile.Tip.fire; omega
      omega
    · by_cases hyz : y = z
      · subst hyz
        have hcnt : 1 ≤ (G.adj y).count x := by
          rw [← G.symmetric x y]
          exact List.count_pos_iff.mpr hy
        have hx_ge : (G.adj y).count x ≤ Sandpile.Tip.fire G h y x := by
          unfold Sandpile.Tip.fire; omega
        omega
      · have hfx : 0 < f x := by
          unfold Sandpile.Tip.bump at hx
          rw [ite_eq_right hxz, Nat.add_zero] at hx
          exact hx
        have hprev := ih x hfx y hy
        have hx_le : h x ≤ Sandpile.Tip.fire G h z x := by
          unfold Sandpile.Tip.fire; rw [ite_eq_right hxz, Nat.sub_zero]; omega
        have hy_le : h y ≤ Sandpile.Tip.fire G h z y := by
          unfold Sandpile.Tip.fire; rw [ite_eq_right hyz, Nat.sub_zero]; omega
        omega

/-- Total grains are conserved across any legal run on a closed finite superset `S`. -/
theorem run_total_grains {G : Sandpile.Tip.Graph V} {start h f : V → ℕ} {t : ℕ}
    (r : Sandpile.Tip.Run G start h f t) (S : Finset V)
    (hS : ∀ x, 0 < f x → x ∈ S ∧ ∀ y ∈ G.adj x, y ∈ S) :
    ∑ x ∈ S, h x = ∑ x ∈ S, start x := by
  induction r with
  | initial => rfl
  | @step h f t prev z allow ih =>
    have hprevS : ∀ x, 0 < f x → x ∈ S ∧ ∀ y ∈ G.adj x, y ∈ S := by
      intro x hx
      apply hS x
      unfold Sandpile.Tip.bump
      omega
    have hzS : z ∈ S ∧ ∀ y ∈ G.adj z, y ∈ S := by
      apply hS z
      unfold Sandpile.Tip.bump
      simp
    have hdeg : ∑ y ∈ S, (G.adj z).count y = (G.adj z).length := by
      have h1 := list_map_sum_eq_finset_sum_nat (G.adj z) S (fun _ => 1)
        (fun y hy hyS => (hyS (hzS.2 y hy)).elim)
      have h2 : ((G.adj z).map (fun _ => (1 : ℕ))).sum = (G.adj z).length := by
        induction (G.adj z) with
        | nil => rfl
        | cons _ _ _ => simp [Nat.add_comm]
      rw [h2] at h1
      simpa only [mul_one] using h1.symm
    have hsum_fire : ∑ y ∈ S, Sandpile.Tip.fire G h z y = ∑ y ∈ S, h y := by
      have h1 : ∑ y ∈ S, Sandpile.Tip.fire G h z y =
          (∑ y ∈ S, (h y - if y = z then (G.adj z).length else 0)) +
            ∑ y ∈ S, (G.adj z).count y := by
        rw [← Finset.sum_add_distrib]
        rfl
      have h2 : (∑ y ∈ S, (h y - if y = z then (G.adj z).length else 0)) + (G.adj z).length =
          ∑ y ∈ S, h y := by
        have hadd : ∑ y ∈ S, ((h y - if y = z then (G.adj z).length else 0) +
            if y = z then (G.adj z).length else 0) = ∑ y ∈ S, h y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hyz : y = z
          · subst hyz; simp only [↓reduceIte]; omega
          · simp [hyz]
        rw [Finset.sum_add_distrib] at hadd
        have hsing : ∑ y ∈ S, (if y = z then (G.adj z).length else 0) = (G.adj z).length := by
          rw [Finset.sum_eq_single z]
          · simp
          · intro y _ hyz; simp [hyz]
          · intro h; exact (h hzS.1).elim
        rw [hsing] at hadd
        exact hadd
      rw [h1, hdeg, h2]
    rw [hsum_fire, ih hprevS]

/-- Reachability inside a finite set `U` along open edges of `G`. -/
inductive ReachIn (G : Sandpile.Tip.Graph V) (U : Finset V) (x : V) : V → Prop
  | refl (hx : x ∈ U) : ReachIn G U x x
  | step {y z : V} (prev : ReachIn G U x y) (hyz : z ∈ G.adj y) (hz : z ∈ U) : ReachIn G U x z

theorem ReachIn.mem_right {G : Sandpile.Tip.Graph V} {U : Finset V} {x y : V}
    (h : ReachIn G U x y) : y ∈ U := by
  cases h with
  | refl hx => exact hx
  | step _ _ hz => exact hz

theorem ReachIn.trans {G : Sandpile.Tip.Graph V} {U : Finset V} {x y z : V}
    (h1 : ReachIn G U x y) (h2 : ReachIn G U y z) : ReachIn G U x z := by
  induction h2 with
  | refl _ => exact h1
  | step _ hyz hz ih => exact ih.step hyz hz

theorem ReachIn.symm {G : Sandpile.Tip.Graph V} {U : Finset V} {x y : V}
    (h : ReachIn G U x y) : ReachIn G U y x := by
  induction h with
  | refl hx => exact ReachIn.refl hx
  | @step a b hab hba hb ih =>
    have hab' : a ∈ G.adj b := by
      have hc := List.count_pos_iff.mpr hba
      rw [G.symmetric] at hc
      exact List.count_pos_iff.mp hc
    exact (ReachIn.refl hb).step hab' hab.mem_right |>.trans ih

theorem ReachIn.mono {G : Sandpile.Tip.Graph V} {U U' : Finset V} {x y : V}
    (h : ReachIn G U x y) (hsub : U ⊆ U') : ReachIn G U' x y := by
  induction h with
  | refl hx => exact ReachIn.refl (hsub hx)
  | step _ hyz hz ih => exact ih.step hyz (hsub hz)

/-- Last-firing-time order invariant along any legal run. -/
theorem run_exists_last_order {G : Sandpile.Tip.Graph V} {start h f : V → ℕ} {t : ℕ}
    (r : Sandpile.Tip.Run G start h f t) :
    ∃ (D : Finset V) (last : V → ℕ),
      (∀ x, x ∈ D ↔ 0 < f x) ∧
      (∀ x ∈ D, last x < t) ∧
      (∀ x ∈ D, ∀ y ∈ D, last x = last y → x = y) ∧
      (∀ x ∈ D, ((G.adj x).map (fun y => if y ∈ D ∧ last x < last y then 1 else 0)).sum ≤ h x) := by
  classical
  induction r with
  | initial =>
    exact ⟨∅, fun _ => 0, fun _ => by simp, fun _ hx => by simp at hx,
      fun _ hx => by simp at hx, fun _ hx => by simp at hx⟩
  | @step h f t prev z allow ih =>
    obtain ⟨D, last, hD, hlt, hinj, hdom⟩ := ih
    let D' := insert z D
    let last' : V → ℕ := fun x => if x = z then t else last x
    refine ⟨D', last', ?_, ?_, ?_, ?_⟩
    · intro x
      dsimp only [D']
      rw [Finset.mem_insert, hD]
      unfold Sandpile.Tip.bump
      by_cases hxz : x = z
      · subst hxz; simp
      · simp [hxz]
    · intro x hx
      dsimp only [D', last'] at hx ⊢
      rcases Finset.mem_insert.mp hx with rfl | hxD
      · simp
      · by_cases hxz : x = z
        · subst hxz; simp
        · rw [ite_eq_right hxz]; exact Nat.lt_succ_of_lt (hlt x hxD)
    · intro x hx y hy heq
      dsimp only [D', last'] at hx hy heq
      by_cases hxz : x = z
      · by_cases hyz : y = z
        · rw [hxz, hyz]
        · rw [ite_eq_left hxz, ite_eq_right hyz] at heq
          have hyD : y ∈ D := (Finset.mem_insert.mp hy).resolve_left hyz
          have := hlt y hyD
          omega
      · by_cases hyz : y = z
        · rw [ite_eq_right hxz, ite_eq_left hyz] at heq
          have hxD : x ∈ D := (Finset.mem_insert.mp hx).resolve_left hxz
          have := hlt x hxD
          omega
        · rw [ite_eq_right hxz, ite_eq_right hyz] at heq
          exact hinj x ((Finset.mem_insert.mp hx).resolve_left hxz)
            y ((Finset.mem_insert.mp hy).resolve_left hyz) heq
    · intro x hx
      by_cases hxz : x = z
      · subst hxz
        have hzero : ((G.adj x).map
            (fun y => if y ∈ D' ∧ last' x < last' y then 1 else 0)).sum = 0 := by
          have : ∀ l : List V, (∀ y ∈ l, (if y ∈ D' ∧ last' x < last' y then 1 else 0) = 0) →
              (l.map (fun y => if y ∈ D' ∧ last' x < last' y then 1 else 0)).sum = 0 := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a as ihl =>
              rw [List.map_cons, List.sum_cons, hl a List.mem_cons_self,
                ihl fun y hy => hl y (List.mem_cons_of_mem a hy), Nat.zero_add]
          apply this
          intro y _
          split_ifs with hcond
          · have h1 : last' x = t := by simp [last']
            have h2 : last' y ≤ t := by
              dsimp only [last']
              by_cases hyx : y = x
              · simp [hyx]
              · rw [ite_eq_right hyx]
                have hyD : y ∈ D := (Finset.mem_insert.mp hcond.1).resolve_left hyx
                exact (hlt y hyD).le
            omega
          · rfl
        rw [hzero]
        exact Nat.zero_le _
      · have hxD : x ∈ D := (Finset.mem_insert.mp hx).resolve_left hxz
        have hpt : ∀ y, (if y ∈ D' ∧ last' x < last' y then 1 else 0) ≤
            (if y ∈ D ∧ last x < last y then 1 else 0) + (if y = z then 1 else 0) := by
          intro y
          by_cases hyz : y = z
          · subst hyz; simp only [↓reduceIte]; split_ifs <;> omega
          · have hmem : y ∈ D' ↔ y ∈ D := by
              dsimp only [D']; rw [Finset.mem_insert]; exact or_iff_right hyz
            have hlx : last' x = last x := ite_eq_right hxz
            have hly : last' y = last y := ite_eq_right hyz
            simp only [hmem, hlx, hly, ite_eq_right hyz, Nat.add_zero, le_refl]
        have hsum_le : ∀ l : List V,
            (l.map (fun y => if y ∈ D' ∧ last' x < last' y then 1 else 0)).sum ≤
            (l.map (fun y => if y ∈ D ∧ last x < last y then 1 else 0)).sum +
            (l.map (fun y => if y = z then 1 else 0)).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a as ihl =>
            simp only [List.map_cons, List.sum_cons]
            have := hpt a
            omega
        have hcnt : ((G.adj x).map (fun y => if y = z then 1 else 0)).sum = (G.adj x).count z := by
          induction (G.adj x) with
          | nil => simp
          | cons a as ihl =>
            rw [List.map_cons, List.sum_cons, ihl]
            by_cases haz : a = z
            · subst haz; simp; omega
            · simp [haz]
        have h1 := hsum_le (G.adj x)
        rw [hcnt, G.symmetric x z] at h1
        have h2 := hdom x hxD
        unfold Sandpile.Tip.fire
        rw [ite_eq_right hxz, Nat.sub_zero]
        omega

/-- Every toppled site in a legal run from a point source `m δ_o` is reachable
from `o` within the toppled set `D`. -/
theorem run_toppled_reachable {G : Sandpile.Tip.Graph V} {o : V} {m : ℕ} {h f : V → ℕ} {t : ℕ}
    (r : Sandpile.Tip.Run G (fun x => if x = o then m else 0) h f t) :
    ∃ D : Finset V, (∀ x, x ∈ D ↔ 0 < f x) ∧
      (∀ x ∈ D, ReachIn G D o x) ∧
      (∀ x, f x = 0 → x ≠ o → 0 < h x → ∃ y ∈ D, y ∈ G.adj x) := by
  classical
  induction r with
  | initial =>
    refine ⟨∅, fun _ => by simp, fun _ hx => by simp at hx, fun x _ hxo hh => ?_⟩
    simp [hxo] at hh
  | @step h f t prev z allow ih =>
    obtain ⟨D, hD, hreach, hnei⟩ := ih
    let D' := insert z D
    have hD' : ∀ x, x ∈ D' ↔ 0 < Sandpile.Tip.bump f z x := by
      intro x
      dsimp only [D']
      rw [Finset.mem_insert, hD]
      unfold Sandpile.Tip.bump
      by_cases hxz : x = z
      · subst hxz; simp
      · simp [hxz]
    have hsub : D ⊆ D' := Finset.subset_insert z D
    have hreach_z : ReachIn G D' o z := by
      by_cases hzo : z = o
      · subst hzo; exact ReachIn.refl (Finset.mem_insert_self z D)
      · by_cases hfz : 0 < f z
        · exact (hreach z ((hD z).mpr hfz)).mono hsub
        · have hfz0 : f z = 0 := by omega
          have hhz : 0 < h z := Nat.lt_of_lt_of_le (G.positive z) allow
          obtain ⟨y, hyD, hyz⟩ := hnei z hfz0 hzo hhz
          have hzy : z ∈ G.adj y := by
            have hc := List.count_pos_iff.mpr hyz
            rw [G.symmetric] at hc
            exact List.count_pos_iff.mp hc
          exact ((hreach y hyD).mono hsub).step hzy (Finset.mem_insert_self z D)
    refine ⟨D', hD', ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxD
      · exact hreach_z
      · exact (hreach x hxD).mono hsub
    · intro x hfx hxo hfire
      have hxz : x ≠ z := by
        intro h; subst h; unfold Sandpile.Tip.bump at hfx; simp at hfx
      have hfx0 : f x = 0 := by
        unfold Sandpile.Tip.bump at hfx; rw [ite_eq_right hxz, Nat.add_zero] at hfx; exact hfx
      unfold Sandpile.Tip.fire at hfire
      rw [ite_eq_right hxz, Nat.sub_zero] at hfire
      by_cases hhx : 0 < h x
      · obtain ⟨y, hyD, hyx⟩ := hnei x hfx0 hxo hhx
        exact ⟨y, hsub hyD, hyx⟩
      · have hcnt : 0 < (G.adj z).count x := by omega
        rw [G.symmetric z x] at hcnt
        exact ⟨z, Finset.mem_insert_self z D, List.count_pos_iff.mp hcnt⟩

/-- Any connected finite set `D` with an injective time ordering `last` has at least
`D.card - 1` oriented internal edges `(x, y)` with `last x < last y`. -/
theorem connected_oriented_edges_ge (G : Sandpile.Tip.Graph V) (D : Finset V) (o : V)
    (last : V → ℕ) (ho : o ∈ D) (hconn : ∀ x ∈ D, ReachIn G D o x)
    (hinj : ∀ x ∈ D, ∀ y ∈ D, last x = last y → x = y) :
    D.card ≤ (∑ x ∈ D, ((G.adj x).map
        (fun y => if y ∈ D ∧ last x < last y then 1 else 0)).sum) + 1 := by
  classical
  let E : Finset V → ℕ := fun A =>
    ∑ x ∈ A, ((G.adj x).map (fun y => if y ∈ A ∧ last x < last y then 1 else 0)).sum
  have hstep : ∀ A : Finset V, A ⊆ D → o ∈ A → A.card ≤ E A + 1 →
      ∀ n : ℕ, D.card - A.card = n → D.card ≤ E D + 1 := by
    intro A hAD hoA hAE n
    induction n generalizing A with
    | zero =>
      intro h0
      have heq : A = D := Finset.eq_of_subset_of_card_le hAD (by omega)
      subst heq
      exact hAE
    | succ n ih =>
      intro hdiff
      have hex_out : ∃ z ∈ D, z ∉ A := by
        by_contra hall
        push Not at hall
        have : D.card ≤ A.card := Finset.card_le_card hall
        omega
      obtain ⟨z, hzD, hzA⟩ := hex_out
      have hbridge : ∃ x ∈ A, ∃ y ∈ D, y ∉ A ∧ y ∈ G.adj x := by
        have hrec := hconn z hzD
        induction hrec with
        | refl _ => exact (hzA hoA).elim
        | @step a b hab hba hb iha =>
          by_cases haA : a ∈ A
          · exact ⟨a, haA, b, hb, hzA, hba⟩
          · exact iha hab.mem_right haA
      obtain ⟨x, hxA, y, hyD, hyA, hyx⟩ := hbridge
      let A' := insert y A
      have hA'D : A' ⊆ D := Finset.insert_subset_iff.mpr ⟨hyD, hAD⟩
      have hA'card : A'.card = A.card + 1 := by
        have : (∑ _ ∈ insert y A, (1 : ℕ)) = 1 + ∑ _ ∈ A, (1 : ℕ) := Finset.sum_insert hyA
        simpa only [Finset.sum_const, smul_eq_mul, mul_one, add_comm] using this
      have hxy_ne : x ≠ y := fun h => hyA (h ▸ hxA)
      have hxy_ord : last x < last y ∨ last y < last x := by
        have hne : last x ≠ last y := fun h => hxy_ne (hinj x (hAD hxA) y hyD h)
        omega
      have hE_inc : E A + 1 ≤ E A' := by
        dsimp only [E, A']
        rw [Finset.sum_insert hyA]
        have hmono_A : ∀ a ∈ A,
            ((G.adj a).map (fun b => if b ∈ A ∧ last a < last b then 1 else 0)).sum ≤
            ((G.adj a).map (fun b => if b ∈ insert y A ∧ last a < last b then 1 else 0)).sum := by
          intro a _
          have aux : ∀ l : List V,
              (l.map (fun b => if b ∈ A ∧ last a < last b then 1 else 0)).sum ≤
              (l.map (fun b => if b ∈ insert y A ∧ last a < last b then 1 else 0)).sum := by
            intro l
            induction l with
            | nil => simp
            | cons b bs ihl =>
              simp only [List.map_cons, List.sum_cons]
              have h1 : (if b ∈ A ∧ last a < last b then 1 else 0) ≤
                  if b ∈ insert y A ∧ last a < last b then 1 else 0 := by
                split_ifs with h1 h2
                · exact le_rfl
                · exact (h2 ⟨Finset.mem_insert_of_mem h1.1, h1.2⟩).elim
                · exact Nat.zero_le _
                · exact le_rfl
              omega
          exact aux (G.adj a)
        rcases hxy_ord with hlt | hgt
        · have hx_inc :
              ((G.adj x).map (fun b => if b ∈ A ∧ last x < last b then 1 else 0)).sum + 1 ≤
              ((G.adj x).map (fun b => if b ∈ insert y A ∧ last x < last b then 1 else 0)).sum := by
            have aux : ∀ l : List V, y ∈ l →
                (l.map (fun b => if b ∈ A ∧ last x < last b then 1 else 0)).sum + 1 ≤
                (l.map (fun b => if b ∈ insert y A ∧ last x < last b then 1 else 0)).sum := by
              intro l hyl
              induction l with
              | nil => simp at hyl
              | cons b bs ihl =>
                simp only [List.map_cons, List.sum_cons]
                rcases List.mem_cons.mp hyl with rfl | hybs
                · have h1 : (if y ∈ A ∧ last x < last y then 1 else 0) = 0 := by
                    rw [ite_eq_right (fun h => hyA h.1)]
                  have h2 : (if y ∈ insert y A ∧ last x < last y then 1 else 0) = 1 := by
                    rw [ite_eq_left ⟨Finset.mem_insert_self y A, hlt⟩]
                  have hrest : (bs.map (fun b => if b ∈ A ∧ last x < last b then 1 else 0)).sum ≤
                      (bs.map
                        (fun b => if b ∈ insert y A ∧ last x < last b then 1 else 0)).sum := by
                    clear ihl hyl
                    induction bs with
                    | nil => simp
                    | cons c cs ihc =>
                      simp only [List.map_cons, List.sum_cons]
                      have hc : (if c ∈ A ∧ last x < last c then 1 else 0) ≤
                          if c ∈ insert y A ∧ last x < last c then 1 else 0 := by
                        split_ifs with h1' h2'
                        · exact le_rfl
                        · exact (h2' ⟨Finset.mem_insert_of_mem h1'.1, h1'.2⟩).elim
                        · exact Nat.zero_le _
                        · exact le_rfl
                      exact Nat.add_le_add hc ihc
                  omega
                · have h1 : (if b ∈ A ∧ last x < last b then 1 else 0) ≤
                      if b ∈ insert y A ∧ last x < last b then 1 else 0 := by
                    split_ifs with h1' h2'
                    · exact le_rfl
                    · exact (h2' ⟨Finset.mem_insert_of_mem h1'.1, h1'.2⟩).elim
                    · exact Nat.zero_le _
                    · exact le_rfl
                  have := ihl hybs
                  omega
            exact aux (G.adj x) hyx
          have hsum_inc :
              (∑ a ∈ A, ((G.adj a).map
                  (fun b => if b ∈ A ∧ last a < last b then 1 else 0)).sum) + 1 ≤
              ∑ a ∈ A, ((G.adj a).map
                  (fun b => if b ∈ insert y A ∧ last a < last b then 1 else 0)).sum := by
            have h1 := Finset.add_sum_erase A
              (fun a => ((G.adj a).map (fun b => if b ∈ A ∧ last a < last b then 1 else 0)).sum) hxA
            have h2 := Finset.add_sum_erase A
              (fun a => ((G.adj a).map
                  (fun b => if b ∈ insert y A ∧ last a < last b then 1 else 0)).sum) hxA
            have hrest :
                ∑ a ∈ A.erase x, ((G.adj a).map
                    (fun b => if b ∈ A ∧ last a < last b then 1 else 0)).sum ≤
                ∑ a ∈ A.erase x, ((G.adj a).map
                    (fun b => if b ∈ insert y A ∧ last a < last b then 1 else 0)).sum :=
              Finset.sum_le_sum fun a ha => hmono_A a (Finset.mem_of_mem_erase ha)
            omega
          omega
        · have hxy_adj : x ∈ G.adj y := by
            have hc := List.count_pos_iff.mpr hyx
            rw [G.symmetric] at hc
            exact List.count_pos_iff.mp hc
          have hy_pos :
              1 ≤ ((G.adj y).map
                  (fun b => if b ∈ insert y A ∧ last y < last b then 1 else 0)).sum := by
            have aux (l : List V) (hl : x ∈ l) :
                1 ≤ (l.map (fun b => if b ∈ insert y A ∧ last y < last b then 1 else 0)).sum := by
              induction l with
              | nil => simp at hl
              | cons a as iha =>
                rw [List.map_cons, List.sum_cons]
                rcases List.mem_cons.mp hl with rfl | hl
                · rw [ite_eq_left ⟨Finset.mem_insert_of_mem hxA, hgt⟩]
                  omega
                · have := iha hl
                  omega
            exact aux _ hxy_adj
          have hsum_le := Finset.sum_le_sum hmono_A
          omega
      exact ih A' hA'D (Finset.mem_insert_of_mem hoA) (by omega) (by omega)
  exact hstep {o} (Finset.singleton_subset_iff.mpr ho) (Finset.mem_singleton_self o)
    (by simp [E]) (D.card - 1) (by simp)

/-- Section 2 finite support theorem: starting from `m` grains at `o`, at most `m + 1`
distinct sites topple in any legal run. -/
theorem run_card_support_le {G : Sandpile.Tip.Graph V} {o : V} {m : ℕ} {h f : V → ℕ} {t : ℕ}
    (r : Sandpile.Tip.Run G (fun x => if x = o then m else 0) h f t) :
    ∃ D : Finset V, (∀ x, x ∈ D ↔ 0 < f x) ∧ D.card ≤ m + 1 := by
  classical
  obtain ⟨D, last, hD, _, hinj, hdom⟩ := run_exists_last_order r
  obtain ⟨D', hD', hreach, _⟩ := run_toppled_reachable r
  have hDD' : D = D' := by ext x; rw [hD, hD']
  subst hDD'
  refine ⟨D, hD, ?_⟩
  by_cases hempty : D = ∅
  · subst hempty; simp
  · obtain ⟨z, hzD⟩ := Finset.ne_empty_iff_nonempty.mp hempty
    have hoD : o ∈ D := by
      have hrec := hreach z hzD
      induction hrec with
      | refl ho => exact ho
      | step h _ _ ih => exact ih h.mem_right
    have h1 := connected_oriented_edges_ge G D o last hoD hreach hinj
    have h2 : ∑ x ∈ D, ((G.adj x).map (fun y => if y ∈ D ∧ last x < last y then 1 else 0)).sum ≤
        ∑ x ∈ D, h x := Finset.sum_le_sum hdom
    let S := D ∪ D.biUnion (fun x => (G.adj x).toFinset)
    have hDS : D ⊆ S := Finset.subset_union_left
    have hSclosed : ∀ x, 0 < f x → x ∈ S ∧ ∀ y ∈ G.adj x, y ∈ S := by
      intro x hx
      have hxD : x ∈ D := (hD x).mpr hx
      refine ⟨hDS hxD, fun y hy => ?_⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxD, List.mem_toFinset.mpr hy⟩)
    have htot := run_total_grains r S hSclosed
    have hstart : ∑ x ∈ S, (if x = o then m else 0) = m := by
      rw [Finset.sum_eq_single o]
      · simp
      · intro x _ hxo; simp [hxo]
      · intro hno; exact (hno (hDS hoD)).elim
    have hle : ∑ x ∈ D, h x ≤ ∑ x ∈ S, h x :=
      Finset.sum_le_sum_of_subset hDS
    omega

end GraphTheory

end Sandpile.Extremal

end

end Papers.sandpile_density
