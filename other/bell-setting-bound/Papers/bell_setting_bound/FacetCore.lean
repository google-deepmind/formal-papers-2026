module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "How Many Measurement Settings Can Quantum Nonlocality Require?",
Hexagon 2612.03323v1 (2026), https://hexagonmath.org/2612.03323v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/bell-setting-bound/tree/ab18fec137d1681a56a7152df98a306f79330061
-/

public import Papers.bell_setting_bound.Coords
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# General Facet Algebra, Diagonal Centroid `p°`, and Full Affine Span (Theorem 7)

Self-contained algebraic core shared by both the `X = 2` and `X ≥ 3` facet families:
- Additive functions `IsAdditive` and uniqueness of normalized representations.
- Structure `FacetFamily` axiomatizing conditions **(A0)**, **(A1)**, **(A2)**.
- Outcome-lifted Bell functional `evalBell`, nonnegativity on local behaviors, affinity.
- Minimizing sets `minSet`, uniform response `R`, diagonal quantum centroid `pCirc`
  realized in dimension `d_A = d_B = A ^ X`, and strictly positive product weights `muS`.
- **Theorem 7 (`span_sat_eq_top`)**: pure linear-algebra dual-annihilator proof that
  the restricted saturating deterministic vertices span `CoordSpace × ℝ` on every
  deleted setting `S = Finset.univ.erase y₀`, yielding `exists_signed_decomp`.
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-- A function of Alice's deterministic response string `α : Fin X → Fin A` is additive
if it is a constant plus a sum of single-setting contributions. -/
def IsAdditive {X A : ℕ} (h : (Fin X → Fin A) → ℝ) : Prop :=
  ∃ (h₀ : ℝ) (u : Fin X → Fin A → ℝ), ∀ α, h α = h₀ + ∑ x : Fin X, u x (α x)

/-- Re-center any additive function so that every single-setting term vanishes at `0`. -/
lemma isAdditive_normalized {X A : ℕ} [NeZero A] {h : (Fin X → Fin A) → ℝ}
    (hh : IsAdditive h) :
    ∃ (h₀ : ℝ) (u : Fin X → Fin A → ℝ),
      (∀ x, u x 0 = 0) ∧ ∀ α, h α = h₀ + ∑ x : Fin X, u x (α x) := by
  rcases hh with ⟨c, v, hv⟩
  refine ⟨c + ∑ x : Fin X, v x 0, fun x a => v x a - v x 0, fun x => sub_self _, fun α => ?_⟩
  rw [hv α, Finset.sum_sub_distrib]
  ring

/-- Uniqueness of the normalized additive representation: an identically zero normalized
additive function has all coefficients zero. -/
lemma additive_eq_zero_of_normalized {X A : ℕ} [NeZero A]
    {h₀ : ℝ} {u : Fin X → Fin A → ℝ}
    (hu0 : ∀ x, u x 0 = 0)
    (hzero : ∀ α : Fin X → Fin A, h₀ + ∑ x : Fin X, u x (α x) = 0) :
    h₀ = 0 ∧ ∀ x a, u x a = 0 := by
  have hh0 : h₀ = 0 := by
    have h0 := hzero (fun _ => 0)
    simpa [hu0] using h0
  refine ⟨hh0, fun x a => ?_⟩
  have h1 := hzero (Function.update (fun _ : Fin X => (0 : Fin A)) x a)
  rw [hh0, zero_add] at h1
  have hsum : (∑ x' : Fin X, u x' (Function.update (fun _ : Fin X => (0 : Fin A)) x a x')) =
      u x a := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'
      simp [Function.update_of_ne hx', hu0]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hsum] at h1
  exact h1

/-- Axiomatic package of a ZCG-type facet family satisfying **(A0)**, **(A1)**, **(A2)**. -/
structure FacetFamily (X A K : ℕ) [NeZero X] [NeZero A] [NeZero K] where
  /-- Field `ell`. -/
  ell : Fin K → (Fin X → Fin A) → ℝ
  /-- Field `c`. -/
  c : Fin K → ℝ
  /-- Field `u`. -/
  u : Fin K → Fin X → Fin A → ℝ
  /-- Field `u_zero`. -/
  u_zero : ∀ y x, u y x 0 = 0
  /-- Field `ell_eq`. -/
  ell_eq : ∀ y α, ell y α = c y + ∑ x : Fin X, u y x (α x)
  /-- Field `g₀`. -/
  g₀ : ℝ
  /-- Field `gx`. -/
  gx : Fin X → Fin A → ℝ
  /-- Field `gx_zero`. -/
  gx_zero : ∀ x, gx x 0 = 0
  /-- Field `g_eq`. -/
  g_eq : ∀ α, - ∑ y : Fin K, min 0 (ell y α) = g₀ + ∑ x : Fin X, gx x (α x)
  /-- Field `exists_neg`. -/
  exists_neg : ∀ y : Fin K, ∃ α : Fin X → Fin A, ell y α < 0
  /-- Field `prop_i`. -/
  prop_i : ∀ y (h : (Fin X → Fin A) → ℝ),
    IsAdditive h → (∀ α, ell y α = 0 → h α = 0) → ∃ lam : ℝ, ∀ α, h α = lam * ell y α
  /-- Field `prop_ii`. -/
  prop_ii : ∀ lam : Fin K → ℝ,
    IsAdditive (fun α => ∑ y : Fin K, lam y * min 0 (ell y α)) →
      ∀ y₁ y₂ : Fin K, lam y₁ = lam y₂

/-! ### Outcome-lifted Bell functional `evalBell` -/

/-- The outcome-lifted Bell functional `F̃(p)` evaluated directly on behavior entries. -/
def evalBell {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (p : Behavior X A K B) : ℝ :=
  F.g₀
    + ∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val * ∑ b : Fin B, p a.val b x 0
    + ∑ y : Fin K, F.c y * ∑ a : Fin A, ∑ b : PosFin B, p a b.val 0 y
    + ∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
        F.u y x a.val * p a.val b.val x y

private lemma sum_comm_pair {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) :
    (∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, f i j k) = ∑ j : ι₂, ∑ k : ι₃, ∑ i : ι₁, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma evalBell_convexComb {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (p₁ p₂ : Behavior X A K B) (lam : ℝ) :
    evalBell F (fun a b x y => (1 - lam) * p₁ a b x y + lam * p₂ a b x y) =
      (1 - lam) * evalBell F p₁ + lam * evalBell F p₂ := by
  have h1 :
      (∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val *
        ∑ b : Fin B, ((1 - lam) * p₁ a.val b x 0 + lam * p₂ a.val b x 0)) =
      (1 - lam) * (∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val * ∑ b : Fin B, p₁ a.val b x 0) +
      lam * (∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val * ∑ b : Fin B, p₂ a.val b x 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have h2 :
      (∑ y : Fin K, F.c y *
        ∑ a : Fin A, ∑ b : PosFin B, ((1 - lam) * p₁ a b.val 0 y + lam * p₂ a b.val 0 y)) =
      (1 - lam) * (∑ y : Fin K, F.c y * ∑ a : Fin A, ∑ b : PosFin B, p₁ a b.val 0 y) +
      lam * (∑ y : Fin K, F.c y * ∑ a : Fin A, ∑ b : PosFin B, p₂ a b.val 0 y) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have h3 :
      (∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
        F.u y x a.val * ((1 - lam) * p₁ a.val b.val x y + lam * p₂ a.val b.val x y)) =
      (1 - lam) * (∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
        F.u y x a.val * p₁ a.val b.val x y) +
      lam * (∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
        F.u y x a.val * p₂ a.val b.val x y) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [evalBell]
  rw [h1, h2, h3]
  ring

lemma evalBell_det {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (α : Fin X → Fin A) (β : ↥(Finset.univ : Finset (Fin K)) → Fin B) :
    evalBell F (detBehaviorOn Finset.univ α β) =
      ∑ y : Fin K,
        ((if β ⟨y, Finset.mem_univ y⟩ ≠ 0 then (1 : ℝ) else 0) * F.ell y α - min 0 (F.ell y α)) :=
          by
  have hterm1 :
      (∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val *
          ∑ b : Fin B, detBehaviorOn Finset.univ α β a.val b x 0) =
      ∑ x : Fin X, F.gx x (α x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinner : ∀ a : PosFin A,
        (∑ b : Fin B, detBehaviorOn Finset.univ α β a.val b x 0) =
          if α x = a.val then (1 : ℝ) else 0 := by
      intro a
      simp only [detBehaviorOn, Finset.mem_univ, dite_true, ← Finset.mul_sum]
      simp
    simp_rw [hinner]
    by_cases h0 : α x = 0
    · rw [h0, F.gx_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [a.property.symm]
    · rw [Finset.sum_eq_single ⟨α x, h0⟩]
      · simp
      · intro a _ ha
        have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hterm2 :
      (∑ y : Fin K, F.c y *
          ∑ a : Fin A, ∑ b : PosFin B, detBehaviorOn Finset.univ α β a b.val 0 y) =
      ∑ y : Fin K, (if β ⟨y, Finset.mem_univ y⟩ ≠ 0 then (1 : ℝ) else 0) * F.c y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsum :
        (∑ a : Fin A, ∑ b : PosFin B, detBehaviorOn Finset.univ α β a b.val 0 y) =
          if β ⟨y, Finset.mem_univ y⟩ ≠ 0 then (1 : ℝ) else 0 := by
      simp only [detBehaviorOn, Finset.mem_univ, dite_true, ← Finset.mul_sum, ← Finset.sum_mul]
      have hA : (∑ a : Fin A, if α 0 = a then (1 : ℝ) else 0) = 1 := by simp
      rw [hA, one_mul]
      by_cases hb0 : β ⟨y, Finset.mem_univ y⟩ = 0
      · rw [ite_eq_right (not_not.mpr hb0)]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [hb0, b.property.symm]
      · rw [ite_eq_left hb0]
        rw [Finset.sum_eq_single ⟨β ⟨y, Finset.mem_univ y⟩, hb0⟩]
        · simp
        · intro b _ hb
          have hne : β ⟨y, Finset.mem_univ y⟩ ≠ b.val := fun h => hb (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; ring
  have hterm3 :
      (∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
          F.u y x a.val * detBehaviorOn Finset.univ α β a.val b.val x y) =
      ∑ y : Fin K, (if β ⟨y, Finset.mem_univ y⟩ ≠ 0 then (1 : ℝ) else 0) *
          ∑ x : Fin X, F.u y x (α x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [detBehaviorOn, Finset.mem_univ, dite_true]
    have hfactor :
        (∑ a : PosFin A, ∑ b : PosFin B,
            F.u y x a.val * ((if α x = a.val then (1 : ℝ) else 0) *
              (if β ⟨y, Finset.mem_univ y⟩ = b.val then (1 : ℝ) else 0))) =
        (∑ a : PosFin A, F.u y x a.val * (if α x = a.val then (1 : ℝ) else 0)) *
        (∑ b : PosFin B, if β ⟨y, Finset.mem_univ y⟩ = b.val then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfactor]
    have hA : (∑ a : PosFin A, F.u y x a.val * (if α x = a.val then (1 : ℝ) else 0)) =
        F.u y x (α x) := by
      by_cases h0 : α x = 0
      · rw [h0, F.u_zero]
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [a.property.symm]
      · rw [Finset.sum_eq_single ⟨α x, h0⟩]
        · simp
        · intro a _ ha
          have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hB : (∑ b : PosFin B, if β ⟨y, Finset.mem_univ y⟩ = b.val then (1 : ℝ) else 0) =
        if β ⟨y, Finset.mem_univ y⟩ ≠ 0 then (1 : ℝ) else 0 := by
      by_cases hb0 : β ⟨y, Finset.mem_univ y⟩ = 0
      · rw [ite_eq_right (not_not.mpr hb0)]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [hb0, b.property.symm]
      · rw [ite_eq_left hb0, Finset.sum_eq_single ⟨β ⟨y, Finset.mem_univ y⟩, hb0⟩]
        · simp
        · intro b _ hb
          have hne : β ⟨y, Finset.mem_univ y⟩ ≠ b.val := fun h => hb (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA, hB]; ring
  rw [evalBell, hterm1, hterm2, hterm3]
  have hg := F.g_eq α
  have hsum_ell :
      (∑ y : Fin K, (if β ⟨y, Finset.mem_univ y⟩ ≠ 0 then (1 : ℝ) else 0) * F.c y) +
      (∑ y : Fin K, (if β ⟨y, Finset.mem_univ y⟩ ≠ 0 then (1 : ℝ) else 0) *
          ∑ x : Fin X, F.u y x (α x)) =
      ∑ y : Fin K, (if β ⟨y, Finset.mem_univ y⟩ ≠ 0 then (1 : ℝ) else 0) * F.ell y α := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [F.ell_eq y α]; ring
  rw [Finset.sum_sub_distrib]
  linarith

lemma evalBell_det_nonneg {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (α : Fin X → Fin A) (β : ↥(Finset.univ : Finset (Fin K)) → Fin B) :
    0 ≤ evalBell F (detBehaviorOn Finset.univ α β) := by
  rw [evalBell_det]
  refine Finset.sum_nonneg fun y _ => ?_
  by_cases hb : β ⟨y, Finset.mem_univ y⟩ ≠ 0
  · simp [hb]
  · simp [hb]

/-- Every local behavior on `Finset.univ` satisfies `evalBell F p ≥ 0`. -/
lemma evalBell_nonneg_of_isLocalOn {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) {p : Behavior X A K B} (hloc : IsLocalOn Finset.univ p) :
    0 ≤ evalBell F p := by
  rcases hloc with ⟨w, hw0, hwsum, hpeq⟩
  have hlin : evalBell F p =
      ∑ α : Fin X → Fin A, ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B,
        w α β * evalBell F (detBehaviorOn Finset.univ α β) := by
    have hp' : ∀ a b x y, p a b x y =
        ∑ α : Fin X → Fin A, ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B,
          w α β * detBehaviorOn Finset.univ α β a b x y := by
      intro a b x y
      simpa [detBehaviorOn, mul_assoc] using hpeq a b x ⟨y, Finset.mem_univ y⟩
    have h0 : F.g₀ =
        ∑ α : Fin X → Fin A, ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B,
          w α β * F.g₀ := by
      simp_rw [← Finset.sum_mul, hwsum, one_mul]
    have h1 :
        (∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val * ∑ b : Fin B, p a.val b x 0) =
        ∑ α : Fin X → Fin A, ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B,
          w α β * (∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val *
            ∑ b : Fin B, detBehaviorOn Finset.univ α β a.val b x 0) := by
      simp_rw [hp', Finset.mul_sum]
      calc
        _ = ∑ x : Fin X, ∑ a : PosFin A, ∑ α : Fin X → Fin A,
              ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B, ∑ b : Fin B,
                F.gx x a.val * (w α β * detBehaviorOn Finset.univ α β a.val b x 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_comm_pair _
        _ = ∑ x : Fin X, ∑ α : Fin X → Fin A,
              ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B, ∑ a : PosFin A, ∑ b : Fin B,
                F.gx x a.val * (w α β * detBehaviorOn Finset.univ α β a.val b x 0) :=
              Finset.sum_congr rfl fun _ _ => sum_comm_pair _
        _ = ∑ α : Fin X → Fin A, ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B,
              ∑ x : Fin X, ∑ a : PosFin A, ∑ b : Fin B,
                w α β * (F.gx x a.val * detBehaviorOn Finset.univ α β a.val b x 0) := by
              rw [sum_comm_pair]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
                Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
                  Finset.sum_congr rfl fun b _ => by ring
    have h2 :
        (∑ y : Fin K, F.c y * ∑ a : Fin A, ∑ b : PosFin B, p a b.val 0 y) =
        ∑ α : Fin X → Fin A, ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B,
          w α β * (∑ y : Fin K, F.c y *
            ∑ a : Fin A, ∑ b : PosFin B, detBehaviorOn Finset.univ α β a b.val 0 y) := by
      simp_rw [hp', Finset.mul_sum]
      calc
        _ = ∑ y : Fin K, ∑ a : Fin A, ∑ α : Fin X → Fin A,
              ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B, ∑ b : PosFin B,
                F.c y * (w α β * detBehaviorOn Finset.univ α β a b.val 0 y) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_comm_pair _
        _ = ∑ y : Fin K, ∑ α : Fin X → Fin A,
              ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B, ∑ a : Fin A, ∑ b : PosFin B,
                F.c y * (w α β * detBehaviorOn Finset.univ α β a b.val 0 y) :=
              Finset.sum_congr rfl fun _ _ => sum_comm_pair _
        _ = ∑ α : Fin X → Fin A, ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B,
              ∑ y : Fin K, ∑ a : Fin A, ∑ b : PosFin B,
                w α β * (F.c y * detBehaviorOn Finset.univ α β a b.val 0 y) := by
              rw [sum_comm_pair]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
                Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
                  Finset.sum_congr rfl fun b _ => by ring
    have h3 :
        (∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
          F.u y x a.val * p a.val b.val x y) =
        ∑ α : Fin X → Fin A, ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B,
          w α β * (∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
            F.u y x a.val * detBehaviorOn Finset.univ α β a.val b.val x y) := by
      simp_rw [hp', Finset.mul_sum]
      calc
        _ = ∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ α : Fin X → Fin A,
              ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B, ∑ b : PosFin B,
                F.u y x a.val * (w α β * detBehaviorOn Finset.univ α β a.val b.val x y) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => sum_comm_pair _
        _ = ∑ x : Fin X, ∑ y : Fin K, ∑ α : Fin X → Fin A,
              ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B, ∑ a : PosFin A, ∑ b : PosFin B,
                F.u y x a.val * (w α β * detBehaviorOn Finset.univ α β a.val b.val x y) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_comm_pair _
        _ = ∑ x : Fin X, ∑ α : Fin X → Fin A,
              ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B, ∑ y : Fin K,
                ∑ a : PosFin A, ∑ b : PosFin B,
                  F.u y x a.val * (w α β * detBehaviorOn Finset.univ α β a.val b.val x y) :=
              Finset.sum_congr rfl fun _ _ => sum_comm_pair _
        _ = ∑ α : Fin X → Fin A, ∑ β : ↥(Finset.univ : Finset (Fin K)) → Fin B,
              ∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
                w α β * (F.u y x a.val * detBehaviorOn Finset.univ α β a.val b.val x y) := by
              rw [sum_comm_pair]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
                Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
                  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    conv_rhs => simp only [evalBell]
    conv_lhs => rw [evalBell, h0, h1, h2, h3]
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
  rw [hlin]
  exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
    mul_nonneg (hw0 α β) (evalBell_det_nonneg F α β)

/-! ### Minimizing sets `minSet`, uniform response `R`, and diagonal quantum centroid `pCirc` -/

/-- Set of minimizing Bob outcomes `M_y(α) ⊆ Fin B` at Alice string `α` and Bob setting `y`. -/
noncomputable def minSet {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (y : Fin K) (α : Fin X → Fin A) : Finset (Fin B) :=
  by
    classical
    exact Finset.univ.filter fun b =>
      (if b ≠ 0 then (1 : ℝ) else 0) * F.ell y α = min 0 (F.ell y α)

lemma mem_minSet_iff {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (y : Fin K) (α : Fin X → Fin A) (b : Fin B) :
    b ∈ (minSet (B := B) F y α) ↔
      (if b ≠ 0 then (1 : ℝ) else 0) * F.ell y α = min 0 (F.ell y α) := by
  classical
  simp [minSet]

lemma minSet_nonempty {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) (y : Fin K) (α : Fin X → Fin A) :
    (minSet (B := B) F y α).Nonempty := by
  by_cases hneg : F.ell y α < 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    rw [mem_minSet_iff]
    have hne : (⟨1, by omega⟩ : Fin B) ≠ 0 :=
      by intro h; exact absurd (congrArg Fin.val h) (by simp)
    simp [hne, min_eq_right (le_of_lt hneg)]
  · push Not at hneg
    refine ⟨0, ?_⟩
    rw [mem_minSet_iff]
    simp [min_eq_left hneg]

/-- Uniform minimizing response `R_y(b | α) = 1[b ∈ M_y(α)] / |M_y(α)|`. -/
noncomputable def respR {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (y : Fin K) (α : Fin X → Fin A) (b : Fin B) : ℝ :=
  by
    classical
    exact if b ∈ (minSet (B := B) F y α) then ((minSet (B := B) F y α).card : ℝ)⁻¹ else 0

lemma respR_nonneg {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (y : Fin K) (α : Fin X → Fin A) (b : Fin B) :
    0 ≤ respR (B := B) F y α b := by
  classical
  unfold respR
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

lemma respR_pos_of_mem {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (y : Fin K) (α : Fin X → Fin A) {b : Fin B}
    (hb : b ∈ (minSet (B := B) F y α)) :
    0 < respR (B := B) F y α b := by
  classical
  unfold respR
  rw [ite_eq_left hb]
  have hpos : 0 < (minSet (B := B) F y α).card := Finset.card_pos.mpr ⟨b, hb⟩
  exact inv_pos.mpr (Nat.cast_pos.mpr hpos)

lemma sum_respR {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) (y : Fin K) (α : Fin X → Fin A) :
    ∑ b : Fin B, respR (B := B) F y α b = 1 := by
  classical
  unfold respR
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun b : Fin B => b ∈ minSet (B := B) F y α) =
      minSet (B := B) F y α := by
    ext b; simp
  rw [hcard]
  have hne : ((minSet (B := B) F y α).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (minSet_nonempty F hB y α))
  exact mul_inv_cancel₀ hne

/-- The relative-interior facet centroid `p°(a, b | x, y)`. -/
noncomputable def pCirc {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) : Behavior X A K B :=
  fun a b x y =>
    ((A ^ X : ℕ) : ℝ)⁻¹ *
      ∑ α : Fin X → Fin A, (if α x = a then (1 : ℝ) else 0) * respR (B := B) F y α b

/-- Restricted saturating deterministic vertices `W_S`. -/
def SatVert {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (S : Finset (Fin K)) :=
  { u : (Fin X → Fin A) × (S → Fin B) // ∀ y : S, u.2 y ∈ minSet (B := B) F y.val u.1 }

noncomputable instance {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (S : Finset (Fin K)) : Fintype (SatVert (B := B) F S) := by
  classical
  unfold SatVert
  infer_instance

/-- Strictly positive product weights `μ_S(α, g) = A^{-X} ∏_{y ∈ S} R_y(g(y) | α)` on `W_S`. -/
noncomputable def muS {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (S : Finset (Fin K))
    (α : Fin X → Fin A) (g : S → Fin B) : ℝ :=
  ((A ^ X : ℕ) : ℝ)⁻¹ * ∏ y : S, respR (B := B) F y.val α (g y)

lemma muS_pos_of_sat {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (S : Finset (Fin K)) (u : SatVert (B := B) F S) :
    0 < muS F S u.val.1 u.val.2 := by
  unfold muS
  have hAX : 0 < ((A ^ X : ℕ) : ℝ)⁻¹ := by
    have hA : 0 < A := Nat.pos_of_ne_zero (NeZero.ne A)
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pow_pos hA))
  refine mul_pos hAX (Finset.prod_pos fun y _ => respR_pos_of_mem F y.val u.val.1 (u.property y))

lemma muS_eq_zero_of_not_sat {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (S : Finset (Fin K)) {α : Fin X → Fin A} {g : S → Fin B}
    (h : ¬ ∀ y : S, g y ∈ minSet (B := B) F y.val α) :
    muS F S α g = 0 := by
  classical
  push Not at h
  rcases h with ⟨y, hy⟩
  unfold muS
  have hzero : respR (B := B) F y.val α (g y) = 0 := by
    unfold respR; rw [ite_eq_right hy]
  rw [Finset.prod_eq_zero (Finset.mem_univ y) hzero, mul_zero]

lemma sum_muS_eq_one {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) (S : Finset (Fin K)) :
    ∑ α : Fin X → Fin A, ∑ g : S → Fin B, muS F S α g = 1 := by
  have hinner : ∀ α : Fin X → Fin A,
      (∑ g : S → Fin B, ∏ y : S, respR (B := B) F y.val α (g y)) = 1 := by
    intro α
    rw [← Fintype.prod_sum (fun (y : S) (b : Fin B) => respR (B := B) F y.val α b)]
    exact Finset.prod_eq_one fun y _ => sum_respR F hB y.val α
  simp only [muS, ← Finset.mul_sum, hinner, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hne : ((A ^ X : ℕ) : ℝ) ≠ 0 := by
    have hA : 0 < A := Nat.pos_of_ne_zero (NeZero.ne A)
    exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pow_pos hA))
  exact mul_inv_cancel₀ hne

lemma pCirc_eq_sum_muS {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) (S : Finset (Fin K))
    (a : Fin A) (b : Fin B) (x : Fin X) (y : S) :
    pCirc (B := B) F a b x y.val =
      ∑ α : Fin X → Fin A, ∑ g : S → Fin B,
        muS F S α g * (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0) := by
  unfold pCirc muS
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hfactor :
      (∑ g : S → Fin B,
        ((A ^ X : ℕ) : ℝ)⁻¹ * (∏ y' : S, respR (B := B) F y'.val α (g y')) *
          (if α x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)) =
      ((A ^ X : ℕ) : ℝ)⁻¹ * (if α x = a then (1 : ℝ) else 0) *
        ∑ g : S → Fin B, ∏ y' : S,
          (if y' = y then respR (B := B) F y'.val α (g y') * (if g y' = b then (1 : ℝ) else 0)
           else respR (B := B) F y'.val α (g y')) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hprod :
        (∏ y' : S, if y' = y then respR (B := B) F y'.val α (g y') *
          (if g y' = b then (1 : ℝ) else 0)
                   else respR (B := B) F y'.val α (g y')) =
        (∏ y' : S, respR (B := B) F y'.val α (g y')) * (if g y = b then (1 : ℝ) else 0) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y),
          ← Finset.mul_prod_erase Finset.univ (fun y' : S => respR (B := B) F y'.val α (g y'))
            (Finset.mem_univ y)]
      simp only [↓reduceIte]
      have hrest :
          (∏ y' ∈ Finset.univ.erase y,
            if y' = y then respR (B := B) F y'.val α (g y') * (if g y' = b then (1 : ℝ) else 0)
            else respR (B := B) F y'.val α (g y')) =
          ∏ y' ∈ Finset.univ.erase y, respR (B := B) F y'.val α (g y') :=
        Finset.prod_congr rfl fun y' hy' => ite_eq_right (Finset.ne_of_mem_erase hy')
      rw [hrest]; ring
    rw [hprod]; ring
  rw [hfactor]
  rw [← Fintype.prod_sum (fun (y' : S) (b' : Fin B) =>
    if y' = y then respR (B := B) F y'.val α b' * (if b' = b then (1 : ℝ) else 0)
    else respR (B := B) F y'.val α b')]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y)]
  have hy_sum :
      (∑ b' : Fin B, if y = y then respR (B := B) F y.val α b' * (if b' = b then (1 : ℝ) else 0)
                     else respR (B := B) F y.val α b') =
      respR (B := B) F y.val α b := by
    simp
  have hrest_prod :
      (∏ y' ∈ Finset.univ.erase y,
        ∑ b' : Fin B, if y' = y then respR (B := B) F y'.val α b' * (if b' = b then (1 : ℝ) else 0)
                      else respR (B := B) F y'.val α b') = 1 := by
    refine Finset.prod_eq_one fun y' hy' => ?_
    simp [Finset.ne_of_mem_erase hy', sum_respR F hB y'.val α]
  rw [hy_sum, hrest_prod, mul_one]
  ring

/-- **Lemma 11(1):** `pCirc` is finite-dimensional quantum in dimension `d_A = d_B = A ^ X`. -/
lemma isQuantum_pCirc {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) :
    IsQuantum (pCirc (B := B) F) := by
  have hApos : 0 < A := Nat.pos_of_ne_zero (NeZero.ne A)
  have hd : 0 < A ^ X := Nat.pow_pos hApos
  refine ⟨A ^ X, A ^ X, hd, hd, ?_⟩
  let e : (Fin X → Fin A) ≃ Fin (A ^ X) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])
  let ρ₀ : Matrix (Fin (A ^ X) × Fin (A ^ X)) (Fin (A ^ X) × Fin (A ^ X)) ℂ :=
    Matrix.diagonal fun p => if p.1 = p.2 then (((A ^ X : ℕ) : ℝ)⁻¹ : ℂ) else 0
  let M₀ : Fin X → Fin A → Matrix (Fin (A ^ X)) (Fin (A ^ X)) ℂ :=
    fun x a => Matrix.diagonal fun i => if e.symm i x = a then 1 else 0
  let N₀ : Fin K → Fin B → Matrix (Fin (A ^ X)) (Fin (A ^ X)) ℂ :=
    fun y b => Matrix.diagonal fun j => ((respR (B := B) F y (e.symm j) b : ℝ) : ℂ)
  refine ⟨ρ₀, M₀, N₀, ?_, ?_, ?_, ?_⟩
  · -- IsDensityMatrix ρ₀
    refine ⟨?_, ?_⟩
    · have hdiag : ρ₀ = Matrix.diagonal fun p : Fin (A ^ X) × Fin (A ^ X) =>
          ((if p.1 = p.2 then ((A ^ X : ℕ) : ℝ)⁻¹ else 0 : ℝ) : ℂ) := by
        ext p q; simp [ρ₀, Matrix.diagonal]; split_ifs <;> simp
      rw [hdiag]
      refine posSemidef_diagonal_ofReal fun p => ?_
      split_ifs
      · exact inv_nonneg.mpr (Nat.cast_nonneg _)
      · exact le_rfl
    · simp only [ρ₀, Matrix.trace_diagonal]
      have hsum : (∑ p : Fin (A ^ X) × Fin (A ^ X),
            if p.1 = p.2 then (((A ^ X : ℕ) : ℝ)⁻¹ : ℂ) else 0) =
          ∑ _i : Fin (A ^ X), (((A ^ X : ℕ) : ℝ)⁻¹ : ℂ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hne : ((A ^ X : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
      have hcast : (((A ^ X : ℕ) : ℝ)⁻¹ : ℂ) = ((A ^ X : ℕ) : ℂ)⁻¹ := by push_cast; rfl
      rw [hcast, mul_inv_cancel₀ hne]
  · -- ∀ x, IsPOVM (M₀ x)
    intro x
    refine ⟨fun a => ?_, ?_⟩
    · have hdiag : M₀ x a = Matrix.diagonal fun i : Fin (A ^ X) =>
          ((if e.symm i x = a then (1 : ℝ) else 0 : ℝ) : ℂ) := by
        ext i j; simp [M₀, Matrix.diagonal]; split_ifs <;> simp
      rw [hdiag]
      exact posSemidef_diagonal_ofReal fun i => by split_ifs <;> norm_num
    · ext i j
      simp only [M₀, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  · -- ∀ y, IsPOVM (N₀ y)
    intro y
    refine ⟨fun b => posSemidef_diagonal_ofReal fun j => respR_nonneg F y (e.symm j) b, ?_⟩
    ext i j
    simp only [N₀, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← Complex.ofReal_sum, sum_respR F hB y (e.symm i),
        Complex.ofReal_one]
    · simp [hij]
  · -- Born rule
    intro a b x y
    have htr : (ρ₀ * (M₀ x a ⊗ₖ N₀ y b)).trace =
        (((A ^ X : ℕ) : ℝ)⁻¹ : ℂ) *
          ∑ i : Fin (A ^ X),
            (if e.symm i x = a then (1 : ℂ) else 0) * ((respR (B :=
              B) F y (e.symm i) b : ℝ) : ℂ) := by
      simp only [ρ₀, M₀, N₀, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.kroneckerMap_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (i, i)]
        · simp
        · intro q _ hq
          have hne : (i, i) ≠ q := fun h => hq h.symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hij
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : (i, j) = q
        · subst hq; simp [hij.symm]
        · simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr]
    unfold pCirc
    push_cast
    congr 1
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- **Lemma 11(2):** `evalBell F (pCirc F) = 0`. -/
lemma evalBell_pCirc_eq_zero {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) :
    evalBell F (pCirc (B := B) F) = 0 := by
  have h1 :
      (∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val * ∑ b : Fin B, pCirc (B := B) F a.val b x 0) =
      ((A ^ X : ℕ) : ℝ)⁻¹ * ∑ α : Fin X → Fin A, ∑ x : Fin X, F.gx x (α x) := by
    simp only [pCirc]
    have hstep : ∀ x : Fin X, ∀ a : PosFin A,
        (∑ b : Fin B, ((A ^ X : ℕ) : ℝ)⁻¹ *
          ∑ α : Fin X → Fin A, (if α x = a.val then (1 : ℝ) else 0) * respR (B := B) F 0 α b) =
        ((A ^ X : ℕ) : ℝ)⁻¹ * ∑ α : Fin X → Fin A, (if α x = a.val then (1 : ℝ) else 0) := by
      intro x a
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.mul_sum, sum_respR F hB 0 α, mul_one]
    simp_rw [hstep]
    calc
      ∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val *
          (((A ^ X : ℕ) : ℝ)⁻¹ * ∑ α : Fin X → Fin A, if α x = a.val then (1 : ℝ) else 0)
        = ((A ^ X : ℕ) : ℝ)⁻¹ * ∑ α : Fin X → Fin A, ∑ x : Fin X,
            ∑ a : PosFin A, F.gx x a.val * (if α x = a.val then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
          calc
            _ = ∑ x : Fin X, ∑ α : Fin X → Fin A, ∑ a : PosFin A,
                  F.gx x a.val * (((A ^ X : ℕ) : ℝ)⁻¹ * (if α x = a.val then (1 : ℝ) else 0)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α : Fin X → Fin A, ∑ x : Fin X, ∑ a : PosFin A,
                  ((A ^ X : ℕ) : ℝ)⁻¹ * (F.gx x a.val * (if α x = a.val then (1 : ℝ) else 0)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun α _ =>
                  Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
      _ = ((A ^ X : ℕ) : ℝ)⁻¹ * ∑ α : Fin X → Fin A, ∑ x : Fin X, F.gx x (α x) := by
          congr 1
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun x _ => ?_
          by_cases h0 : α x = 0
          · rw [h0, F.gx_zero]
            refine Finset.sum_eq_zero fun a _ => by simp [a.property.symm]
          · rw [Finset.sum_eq_single ⟨α x, h0⟩]
            · simp
            · intro a _ ha
              have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
  have hR_ell : ∀ y : Fin K, ∀ α : Fin X → Fin A,
      (∑ b : PosFin B, respR (B := B) F y α b.val) * F.ell y α = min 0 (F.ell y α) := by
    intro y α
    have hmul : (∑ b : PosFin B, respR (B := B) F y α b.val) * F.ell y α =
        ∑ b : Fin B, respR (B := B) F y α b * ((if b ≠ 0 then (1 : ℝ) else 0) * F.ell y α) := by
      rw [sum_fin_eq_zero_add_pos, Finset.sum_mul]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [b.property]
    rw [hmul]
    have heq : ∀ b : Fin B,
        respR (B := B) F y α b * ((if b ≠ 0 then (1 : ℝ) else 0) * F.ell y α) =
        respR (B := B) F y α b * min 0 (F.ell y α) := by
      intro b
      classical
      by_cases hb : b ∈ minSet (B := B) F y α
      · rw [(mem_minSet_iff F y α b).mp hb]
      · have h0 : respR (B := B) F y α b = 0 := by unfold respR; rw [ite_eq_right hb]
        simp [h0]
    simp_rw [heq, ← Finset.sum_mul, sum_respR F hB y α, one_mul]
  have h2 : (∑ y : Fin K, F.c y * ∑ a : Fin A, ∑ b : PosFin B, pCirc (B := B) F a b.val 0 y) =
      ((A ^ X : ℕ) : ℝ)⁻¹ * ∑ α : Fin X → Fin A, ∑ y : Fin K,
        (∑ b : PosFin B, respR (B := B) F y α b.val) * F.c y := by
    simp only [pCirc]
    have hstep : ∀ y : Fin K,
        (∑ a : Fin A, ∑ b : PosFin B, ((A ^ X : ℕ) : ℝ)⁻¹ *
          ∑ α : Fin X → Fin A, (if α 0 = a then (1 : ℝ) else 0) * respR (B := B) F y α b.val) =
        ((A ^ X : ℕ) : ℝ)⁻¹ * ∑ α : Fin X → Fin A, ∑ b : PosFin B, respR (B := B) F y α b.val := by
      intro y
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      calc
        ∑ b : PosFin B, ∑ a : Fin A, ∑ α : Fin X → Fin A,
            (if α 0 = a then (1 : ℝ) else 0) * respR (B := B) F y α b.val
          = ∑ b : PosFin B, ∑ α : Fin X → Fin A,
              (∑ a : Fin A, if α 0 = a then (1 : ℝ) else 0) * respR (B := B) F y α b.val := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => by rw [Finset.sum_mul]
        _ = ∑ α : Fin X → Fin A, ∑ b : PosFin B, respR (B := B) F y α b.val := by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul]
            exact Finset.sum_comm
    simp_rw [hstep, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have h3 : (∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
        F.u y x a.val * pCirc (B := B) F a.val b.val x y) =
      ((A ^ X : ℕ) : ℝ)⁻¹ * ∑ α : Fin X → Fin A, ∑ y : Fin K,
        (∑ b : PosFin B, respR (B := B) F y α b.val) * ∑ x : Fin X, F.u y x (α x) := by
    simp only [pCirc]
    calc
      ∑ x : Fin X, ∑ y : Fin K, ∑ a : PosFin A, ∑ b : PosFin B,
          F.u y x a.val * (((A ^ X : ℕ) : ℝ)⁻¹ *
            ∑ α : Fin X → Fin A, (if α x = a.val then (1 : ℝ) else 0) * respR (B := B) F y α b.val)
        = ((A ^ X : ℕ) : ℝ)⁻¹ * ∑ α : Fin X → Fin A, ∑ y : Fin K, ∑ x : Fin X,
            (∑ a : PosFin A, F.u y x a.val * (if α x = a.val then (1 : ℝ) else 0)) *
            (∑ b : PosFin B, respR (B := B) F y α b.val) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          -- swap sums cleanly: (y, x, a, b, α) -> (α, y, x, a, b)
          calc
            _ = ∑ y : Fin K, ∑ x : Fin X, ∑ a : PosFin A, ∑ α : Fin X → Fin A, ∑ b : PosFin B,
                  F.u y x a.val * (((A ^ X : ℕ) : ℝ)⁻¹ *
                    ((if α x = a.val then (1 : ℝ) else 0) * respR (B := B) F y α b.val)) := by
                  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ y : Fin K, ∑ x : Fin X, ∑ α : Fin X → Fin A, ∑ a : PosFin A, ∑ b : PosFin B,
                  F.u y x a.val * (((A ^ X : ℕ) : ℝ)⁻¹ *
                    ((if α x = a.val then (1 : ℝ) else 0) * respR (B := B) F y α b.val)) := by
                  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_comm
            _ = ∑ y : Fin K, ∑ α : Fin X → Fin A, ∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
                  F.u y x a.val * (((A ^ X : ℕ) : ℝ)⁻¹ *
                    ((if α x = a.val then (1 : ℝ) else 0) * respR (B := B) F y α b.val)) := by
                  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α : Fin X → Fin A, ∑ y : Fin K, ∑ x : Fin X, ∑ a : PosFin A, ∑ b : PosFin B,
                  ((A ^ X : ℕ) : ℝ)⁻¹ *
                    (F.u y x a.val * (if α x = a.val then (1 : ℝ) else 0) * respR (B :=
                      B) F y α b.val) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ =>
                    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
                      Finset.sum_congr rfl fun b _ => by ring
      _ = ((A ^ X : ℕ) : ℝ)⁻¹ * ∑ α : Fin X → Fin A, ∑ y : Fin K,
            (∑ b : PosFin B, respR (B := B) F y α b.val) * ∑ x : Fin X, F.u y x (α x) := by
          congr 1
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hA : (∑ a : PosFin A, F.u y x a.val * (if α x = a.val then (1 : ℝ) else 0)) =
              F.u y x (α x) := by
            by_cases h0 : α x = 0
            · rw [h0, F.u_zero]
              refine Finset.sum_eq_zero fun a _ => by simp [a.property.symm]
            · rw [Finset.sum_eq_single ⟨α x, h0⟩]
              · simp
              · intro a _ ha
                have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          rw [hA]; ring
  rw [evalBell, h1, h2, h3]
  have hAX : ((A ^ X : ℕ) : ℝ)⁻¹ * ∑ _α : Fin X → Fin A, F.g₀ = F.g₀ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    have hA : 0 < A := Nat.pos_of_ne_zero (NeZero.ne A)
    have hne : ((A ^ X : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pow_pos hA))
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [← hAX]
  simp only [← mul_add, ← Finset.sum_add_distrib]
  have hzero : ∀ α : Fin X → Fin A,
      F.g₀ + ∑ x : Fin X, F.gx x (α x) +
        (∑ y : Fin K, (∑ b : PosFin B, respR (B := B) F y α b.val) * F.c y) +
        (∑ y : Fin K, (∑ b : PosFin B, respR (B :=
          B) F y α b.val) * ∑ x : Fin X, F.u y x (α x)) = 0 := by
    intro α
    have hsum :
        (∑ y : Fin K, (∑ b : PosFin B, respR (B := B) F y α b.val) * F.c y) +
        (∑ y : Fin K, (∑ b : PosFin B, respR (B := B) F y α b.val) * ∑ x : Fin X, F.u y x (α x)) =
        ∑ y : Fin K, min 0 (F.ell y α) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_add, ← F.ell_eq y α, hR_ell y α]
    have hg := F.g_eq α
    linarith
  have hall : (∑ α : Fin X → Fin A,
      (F.g₀ + ∑ x : Fin X, F.gx x (α x) +
        (∑ y : Fin K, (∑ b : PosFin B, respR (B := B) F y α b.val) * F.c y) +
        (∑ y : Fin K, (∑ b : PosFin B, respR (B :=
          B) F y α b.val) * ∑ x : Fin X, F.u y x (α x)))) = 0 :=
    Finset.sum_eq_zero fun α _ => hzero α
  rw [hall, mul_zero]

/-! ### Theorem 7: Full affine span on every deleted setting `S = Finset.univ.erase y₀` -/

/-- Over `ℝ`, a subspace whose dual annihilator is `{0}` equals `⊤`. -/
lemma submodule_eq_top_of_dual_annihilator_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (U : Submodule ℝ V)
    (h : ∀ φ : V →ₗ[ℝ] ℝ, (∀ x ∈ U, φ x = 0) → φ = 0) : U = ⊤ := by
  by_contra hne
  have hlt : U < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨v, -, hvU⟩ : ∃ v ∈ (⊤ : Submodule ℝ V), v ∉ U :=
    not_le_iff_exists_mem_notMem.mp (not_le_of_gt hlt)
  have hq : Submodule.Quotient.mk (p := U) v ≠ 0 := by
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  let f : ℝ →ₗ[ℝ] (V ⧸ U) := LinearMap.toSpanSingleton ℝ (V ⧸ U) (Submodule.Quotient.mk v)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hsub : (a - b) • Submodule.Quotient.mk (p := U) v = 0 := by
      have : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
      simpa [f] using this
    rcases smul_eq_zero.mp hsub with h0 | h0
    · linarith
    · exact absurd h0 hq
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf_inj)
  let φ : V →ₗ[ℝ] ℝ := g.comp U.mkQ
  have hφU : ∀ x ∈ U, φ x = 0 := by
    intro x hx
    simp [φ, (Submodule.Quotient.mk_eq_zero U).mpr hx]
  have hφ0 : φ = 0 := h φ hφU
  have hφv : φ v = 1 := by
    have h1 := LinearMap.congr_fun hg (1 : ℝ)
    simpa [φ, f] using h1
  rw [hφ0] at hφv
  simp at hφv

private lemma dual_eval_basis {X A K B : ℕ} [NeZero A] [NeZero B]
    (S : Finset (Fin K)) (φ : (CoordSpace X A K B S × ℝ) →ₗ[ℝ] ℝ)
    (v : CoordSpace X A K B S) (t : ℝ) :
    φ (v, t) =
      φ ((0, 0, 0), 1) * t
      + ∑ x : Fin X, ∑ a : PosFin A,
          (if ha : a.val ≠ 0 then φ ((Pi.single (x, ⟨a.val, ha⟩) (1 : ℝ), 0, 0), 0) else 0) *
            v.1 (x, a)
      + ∑ y : S, ∑ b : PosFin B, φ ((0, Pi.single (y, b) (1 : ℝ), 0), 0) * v.2.1 (y, b)
      + ∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
          (if ha : a.val ≠ 0 then φ ((0, 0, Pi.single (x, y, ⟨a.val, ha⟩, b) (1 : ℝ)), 0) else 0) *
            v.2.2 (x, y, a, b) := by
  rcases v with ⟨pA, pB, pAB⟩
  have hsplit : ((pA, pB, pAB), t) =
      t • (((0, 0, 0), (1 : ℝ)) : CoordSpace X A K B S × ℝ)
      + ∑ xa : Fin X × PosFin A, pA xa • ((Pi.single xa (1 : ℝ), 0, 0), (0 : ℝ))
      + ∑ yb : S × PosFin B, pB yb • ((0, Pi.single yb (1 : ℝ), 0), (0 : ℝ))
      + ∑ xyab : Fin X × S × PosFin A × PosFin B,
          pAB xyab • ((0, 0, Pi.single xyab (1 : ℝ)), (0 : ℝ)) := by
    ext
    · simp [Prod.fst_sum, Pi.single_apply]
    · simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    · simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hsplit, map_add, map_add, map_add, map_smul, map_sum, map_sum, map_sum]
  simp_rw [map_smul, smul_eq_mul, Fintype.sum_prod_type]
  have h1 : (∑ x : Fin X, ∑ a : PosFin A, pA (x, a) * φ ((Pi.single (x, a) 1, 0, 0), 0)) =
      ∑ x : Fin X, ∑ a : PosFin A,
        (if ha : a.val ≠ 0 then φ ((Pi.single (x, ⟨a.val, ha⟩) (1 : ℝ), 0, 0), 0) else 0) *
          pA (x, a) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    simp [a.property, mul_comm]
  have h2 : (∑ y : S, ∑ b : PosFin B, pB (y, b) * φ ((0, Pi.single (y, b) 1, 0), 0)) =
      ∑ y : S, ∑ b : PosFin B, φ ((0, Pi.single (y, b) (1 : ℝ), 0), 0) * pB (y, b) := by
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => by
      simp [mul_comm]
  have h3 : (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
        pAB (x, y, a, b) * φ ((0, 0, Pi.single (x, y, a, b) 1), 0)) =
      ∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
        (if ha : a.val ≠ 0 then φ ((0, 0, Pi.single (x, y, ⟨a.val, ha⟩, b) (1 : ℝ)), 0) else 0) *
          pAB (x, y, a, b) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [a.property, mul_comm]
  rw [h1, h2, h3, mul_comm t]

private lemma dual_eval_on_det {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (S : Finset (Fin K)) (yStar : S) (φ : (CoordSpace X A K B S × ℝ) →ₗ[ℝ] ℝ)
    (α : Fin X → Fin A) (g : S → Fin B) :
    φ (coordMap S yStar (detBehaviorOn S α g), (1 : ℝ)) =
      (φ ((0, 0, 0), 1) + ∑ x : Fin X,
        if ha : α x ≠ 0 then φ ((Pi.single (x, ⟨α x, ha⟩) (1 : ℝ), 0, 0), 0) else 0) +
      ∑ y : S, ∑ b : PosFin B, (if g y = b.val then (1 : ℝ) else 0) *
        (φ ((0, Pi.single (y, b) (1 : ℝ), 0), 0) + ∑ x : Fin X,
          if ha : α x ≠ 0 then
            φ ((0, 0, Pi.single (x, y, ⟨α x, ha⟩, b) (1 : ℝ)), 0)
          else 0) := by
  let h₀ : ℝ := φ ((0, 0, 0), 1)
  let ux : Fin X → Fin A → ℝ := fun x a =>
    if ha : a ≠ 0 then φ ((Pi.single (x, ⟨a, ha⟩) (1 : ℝ), 0, 0), 0) else 0
  let cyb : S → PosFin B → ℝ := fun y b =>
    φ ((0, Pi.single (y, b) (1 : ℝ), 0), 0)
  let wxyab : Fin X → S → Fin A → PosFin B → ℝ := fun x y a b =>
    if ha : a ≠ 0 then φ ((0, 0, Pi.single (x, y, ⟨a, ha⟩, b) (1 : ℝ)), 0) else 0
  rw [dual_eval_basis]
  have hpA : ∀ x (a : PosFin A),
      (coordMap S yStar (detBehaviorOn S α g)).1 (x, a) = if α x = a.val then 1 else 0 := by
    intro x a
    have hyS : yStar.val ∈ S := yStar.property
    simp only [coordMap, LinearMap.coe_mk, AddHom.coe_mk, detBehaviorOn, hyS, dite_true,
      ← Finset.mul_sum]
    simp
  have hpB : ∀ (y : S) (b : PosFin B),
      (coordMap S yStar (detBehaviorOn S α g)).2.1 (y, b) = if g y = b.val then 1 else 0 := by
    intro y b
    simp only [coordMap, LinearMap.coe_mk, AddHom.coe_mk, detBehaviorOn, y.property, dite_true,
      ← Finset.sum_mul]
    simp
  have hpAB : ∀ x (y : S) (a : PosFin A) (b : PosFin B),
      (coordMap S yStar (detBehaviorOn S α g)).2.2 (x, y, a, b) =
        (if α x = a.val then 1 else 0) * (if g y = b.val then 1 else 0) := by
    intro x y a b
    simp [coordMap, detBehaviorOn]
  simp_rw [hpA, hpB, hpAB]
  have hA_collapse : ∀ x : Fin X,
      (∑ a : PosFin A, ux x a.val * (if α x = a.val then (1 : ℝ) else 0)) = ux x (α x) := by
    intro x
    by_cases ha0 : α x = 0
    · rw [ha0]
      have h0 : ux x 0 = 0 := by simp [ux]
      rw [h0]
      refine Finset.sum_eq_zero fun a _ => by simp [a.property.symm]
    · rw [Finset.sum_eq_single ⟨α x, ha0⟩]
      · simp
      · intro a _ ha
        have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hAB_collapse : ∀ x : Fin X, ∀ (y : S) (b : PosFin B),
      (∑ a : PosFin A, wxyab x y a.val b * ((if α x = a.val then (1 : ℝ) else 0) *
          (if g y = b.val then (1 : ℝ) else 0))) =
      (if g y = b.val then (1 : ℝ) else 0) * wxyab x y (α x) b := by
    intro x y b
    by_cases ha0 : α x = 0
    · rw [ha0]
      have h0 : wxyab x y 0 b = 0 := by simp [wxyab]
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun a _ => by simp [a.property.symm]
    · rw [Finset.sum_eq_single ⟨α x, ha0⟩]
      · simp [mul_comm]
      · intro a _ ha
        have hne : α x ≠ a.val := fun h => ha (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsumAB :
      (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
        wxyab x y a.val b * ((if α x = a.val then (1 : ℝ) else 0) *
          (if g y = b.val then (1 : ℝ) else 0))) =
      ∑ y : S, ∑ b : PosFin B, (if g y = b.val then (1 : ℝ) else 0) *
        ∑ x : Fin X, wxyab x y (α x) b := by
    calc
      _ = ∑ x : Fin X, ∑ y : S, ∑ b : PosFin B, ∑ a : PosFin A,
            wxyab x y a.val b * ((if α x = a.val then (1 : ℝ) else 0) *
              (if g y = b.val then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_comm
      _ = ∑ y : S, ∑ b : PosFin B, ∑ x : Fin X,
            (if g y = b.val then (1 : ℝ) else 0) * wxyab x y (α x) b := by
            simp_rw [hAB_collapse]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => by
              rw [Finset.mul_sum]
  have hmerge :
      (∑ y : S, ∑ b : PosFin B, cyb y b * (if g y = b.val then (1 : ℝ) else 0)) +
      (∑ y : S, ∑ b : PosFin B, (if g y = b.val then (1 : ℝ) else 0) *
        ∑ x : Fin X, wxyab x y (α x) b) =
      ∑ y : S, ∑ b : PosFin B, (if g y = b.val then (1 : ℝ) else 0) *
        (cyb y b + ∑ x : Fin X, wxyab x y (α x) b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  change h₀ * 1 + (∑ x : Fin X, ∑ a : PosFin A, ux x a.val * (if α x = a.val then 1 else 0)) +
    (∑ y : S, ∑ b : PosFin B, cyb y b * (if g y = b.val then 1 else 0)) +
    (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
      wxyab x y a.val b * ((if α x = a.val then 1 else 0) * (if g y = b.val then 1 else 0))) =
    (h₀ + ∑ x : Fin X, ux x (α x)) +
    ∑ y : S, ∑ b : PosFin B, (if g y = b.val then (1 : ℝ) else 0) *
      (cyb y b + ∑ x : Fin X, wxyab x y (α x) b)
  simp_rw [hA_collapse]
  rw [hsumAB]
  linarith

private lemma sum_update_posFin_diff {K B : ℕ} [NeZero B] {S : Finset (Fin K)}
    (f : S → PosFin B → ℝ) (g : S → Fin B) (y : S) (v₁ v₂ : Fin B) :
    (∑ y' : S, ∑ b' : PosFin B,
        (if Function.update g y v₁ y' = b'.val then (1 : ℝ) else 0) * f y' b') -
    (∑ y' : S, ∑ b' : PosFin B,
        (if Function.update g y v₂ y' = b'.val then (1 : ℝ) else 0) * f y' b') =
    (∑ b' : PosFin B, (if v₁ = b'.val then (1 : ℝ) else 0) * f y b') -
    (∑ b' : PosFin B, (if v₂ = b'.val then (1 : ℝ) else 0) * f y b') := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single y]
  · simp only [Function.update_self]
  · intro y' _ hy'
    simp only [Function.update_of_ne hy', sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_posFin_ite_eq {B : ℕ} [NeZero B] (f : PosFin B → ℝ) (b : PosFin B) :
    (∑ b' : PosFin B, (if b.val = b'.val then (1 : ℝ) else 0) * f b') = f b := by
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, one_mul]
  · intro b' _ hb'
    have hne : b.val ≠ b'.val := fun h => hb' (Subtype.ext h.symm)
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Theorem 7:** For every omitted setting `y₀` with `S = Finset.univ.erase y₀`,
the lifted coordinates `(Φ_S(δ_u), 1)` of restricted saturating vertices `u ∈ W_S`
span the full space `CoordSpace X A K B S × ℝ`. -/
theorem span_sat_eq_top {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) (y₀ : Fin K)
    (yStar : Finset.univ.erase y₀) :
    Submodule.span ℝ
      (Set.range fun u : SatVert (B := B) F (Finset.univ.erase y₀) =>
        (coordMap (Finset.univ.erase y₀) yStar
          (detBehaviorOn (Finset.univ.erase y₀) u.val.1 u.val.2), (1 : ℝ))) = ⊤ := by
  let S : Finset (Fin K) := Finset.univ.erase y₀
  change Submodule.span ℝ
    (Set.range fun u : SatVert (B := B) F S =>
      (coordMap S yStar (detBehaviorOn S u.val.1 u.val.2), (1 : ℝ))) = ⊤
  apply submodule_eq_top_of_dual_annihilator_zero
  intro φ hφ
  let h₀ : ℝ := φ ((0, 0, 0), 1)
  let ux : Fin X → Fin A → ℝ := fun x a =>
    if ha : a ≠ 0 then φ ((Pi.single (x, ⟨a, ha⟩) (1 : ℝ), 0, 0), 0) else 0
  let cyb : S → PosFin B → ℝ := fun y b =>
    φ ((0, Pi.single (y, b) (1 : ℝ), 0), 0)
  let wxyab : Fin X → S → Fin A → PosFin B → ℝ := fun x y a b =>
    if ha : a ≠ 0 then φ ((0, 0, Pi.single (x, y, ⟨a, ha⟩, b) (1 : ℝ)), 0) else 0
  let hfun : (Fin X → Fin A) → ℝ := fun α => h₀ + ∑ x : Fin X, ux x (α x)
  let hyb : S → PosFin B → (Fin X → Fin A) → ℝ :=
    fun y b α => cyb y b + ∑ x : Fin X, wxyab x y (α x) b
  have hφ_on_sat : ∀ (α : Fin X → Fin A) (g : S → Fin B),
      (∀ y : S, g y ∈ minSet (B := B) F y.val α) →
      hfun α + ∑ y : S, ∑ b : PosFin B,
        (if g y = b.val then (1 : ℝ) else 0) * hyb y b α = 0 := by
    intro α g hsat
    have hmem : (coordMap S yStar (detBehaviorOn S α g), (1 : ℝ)) ∈
        Submodule.span ℝ (Set.range fun u : SatVert (B := B) F S =>
          (coordMap S yStar (detBehaviorOn S u.val.1 u.val.2), (1 : ℝ))) :=
      Submodule.subset_span ⟨⟨(α, g), hsat⟩, rfl⟩
    have h0 := hφ _ hmem
    rw [dual_eval_on_det] at h0
    exact h0
  -- Helper: pick an arbitrary minimizing strategy on `S` for any `α`
  have pick_min : ∀ α : Fin X → Fin A,
      ∃ g : S → Fin B, ∀ y : S, g y ∈ minSet (B := B) F y.val α := by
    intro α
    exact ⟨fun y => (minSet_nonempty F hB y.val α).choose,
           fun y => (minSet_nonempty F hB y.val α).choose_spec⟩
  -- Step 1 (Ties): `h_{y, b} = λ_{y, b} * ℓ_y` for every `y ∈ S` and `b ∈ PosFin B`
  have hStep1 : ∀ (y : S) (b : PosFin B), ∃ lam : ℝ, ∀ α, hyb y b α = lam * F.ell y.val α := by
    intro y b
    refine F.prop_i y.val (hyb y b) ⟨cyb y b, fun x a => wxyab x y a b, fun _ => rfl⟩ ?_
    intro α htie
    rcases pick_min α with ⟨g, hg⟩
    let g0 : S → Fin B := Function.update g y 0
    let g1 : S → Fin B := Function.update g y b.val
    have hg0 : ∀ y' : S, g0 y' ∈ minSet (B := B) F y'.val α := by
      intro y'
      by_cases hy' : y' = y
      · subst hy'; simp [g0, mem_minSet_iff, htie]
      · simp [g0, Function.update_of_ne hy', hg y']
    have hg1 : ∀ y' : S, g1 y' ∈ minSet (B := B) F y'.val α := by
      intro y'
      by_cases hy' : y' = y
      · subst hy'; simp [g1, mem_minSet_iff, htie]
      · simp [g1, Function.update_of_ne hy', hg y']
    have eq0 := hφ_on_sat α g0 hg0
    have eq1 := hφ_on_sat α g1 hg1
    have hdiff :
        (∑ y' : S, ∑ b' : PosFin B, (if g1 y' = b'.val then (1 : ℝ) else 0) * hyb y' b' α) -
        (∑ y' : S, ∑ b' : PosFin B, (if g0 y' = b'.val then (1 : ℝ) else 0) * hyb y' b' α) =
        hyb y b α := by
      rw [sum_update_posFin_diff (fun y' b' => hyb y' b' α) g y b.val 0,
        sum_posFin_ite_eq (fun b' => hyb y b' α) b]
      have h0term :
          (∑ b' : PosFin B, (if (0 : Fin B) = b'.val then (1 : ℝ) else 0) * hyb y b' α) = 0 :=
        Finset.sum_eq_zero fun b' _ => by simp only [b'.property.symm, ↓reduceIte, zero_mul]
      rw [h0term, sub_zero]
    linarith
  choose lam_yb hlam_yb using hStep1
  -- Step 2 (Outcome independence): `lam_yb y b = lam_yb y b₁` for all `b ∈ PosFin B`
  let b1 : PosFin B := ⟨⟨1, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
  have hStep2 : ∀ (y : S) (b : PosFin B), lam_yb y b = lam_yb y b1 := by
    intro y b
    rcases F.exists_neg y.val with ⟨αStar, hneg⟩
    rcases pick_min αStar with ⟨g, hg⟩
    let gb : S → Fin B := Function.update g y b.val
    let gb1 : S → Fin B := Function.update g y b1.val
    have hgb : ∀ y' : S, gb y' ∈ minSet (B := B) F y'.val αStar := by
      intro y'
      by_cases hy' : y' = y
      · subst hy'
        simp [gb, mem_minSet_iff, b.property, min_eq_right (le_of_lt hneg)]
      · simp [gb, Function.update_of_ne hy', hg y']
    have hgb1 : ∀ y' : S, gb1 y' ∈ minSet (B := B) F y'.val αStar := by
      intro y'
      by_cases hy' : y' = y
      · subst hy'
        simp [gb1, mem_minSet_iff, b1.property, min_eq_right (le_of_lt hneg)]
      · simp [gb1, Function.update_of_ne hy', hg y']
    have eqb := hφ_on_sat αStar gb hgb
    have eqb1 := hφ_on_sat αStar gb1 hgb1
    have hdiff :
        (∑ y' : S, ∑ b' : PosFin B, (if gb y' = b'.val then (1 : ℝ) else 0) * hyb y' b' αStar) -
        (∑ y' : S, ∑ b' : PosFin B, (if gb1 y' = b'.val then (1 : ℝ) else 0) * hyb y' b' αStar) =
        hyb y b αStar - hyb y b1 αStar := by
      rw [sum_update_posFin_diff (fun y' b' => hyb y' b' αStar) g y b.val b1.val,
        sum_posFin_ite_eq (fun b' => hyb y b' αStar) b,
        sum_posFin_ite_eq (fun b' => hyb y b' αStar) b1]
    have hzero_mul : (lam_yb y b - lam_yb y b1) * F.ell y.val αStar = 0 := by
      rw [sub_mul, ← hlam_yb y b αStar, ← hlam_yb y b1 αStar]
      linarith
    rcases mul_eq_zero.mp hzero_mul with h0 | h0
    · linarith
    · exact absurd h0 (ne_of_lt hneg)
  -- Step 3 (Global proportionality via `(A2)`): extend `lam` by `lam y₀ = 0`
  let lamFull : Fin K → ℝ := fun y =>
    if hy : y ∈ S then lam_yb ⟨y, hy⟩ b1 else 0
  have hStep3_add : ∀ α : Fin X → Fin A,
      hfun α + ∑ y : Fin K, lamFull y * min 0 (F.ell y α) = 0 := by
    intro α
    classical
    let gα : S → Fin B := fun y => if F.ell y.val α < 0 then b1.val else 0
    have hgα : ∀ y : S, gα y ∈ minSet (B := B) F y.val α := by
      intro y
      rw [mem_minSet_iff]
      by_cases hneg : F.ell y.val α < 0
      · simp [gα, hneg, b1.property, min_eq_right (le_of_lt hneg)]
      · push Not at hneg
        simp [gα, not_lt.mpr hneg, min_eq_left hneg]
    have heq := hφ_on_sat α gα hgα
    have hsum_eq :
        (∑ y : S, ∑ b : PosFin B, (if gα y = b.val then (1 : ℝ) else 0) * hyb y b α) =
        ∑ y : Fin K, lamFull y * min 0 (F.ell y α) := by
      have hS_term : ∀ y : S,
          (∑ b : PosFin B, (if gα y = b.val then (1 : ℝ) else 0) * hyb y b α) =
          lam_yb y b1 * min 0 (F.ell y.val α) := by
        intro y
        by_cases hneg : F.ell y.val α < 0
        · rw [Finset.sum_eq_single b1]
          · simp [gα, hneg, hlam_yb y b1 α, min_eq_right (le_of_lt hneg)]
          · intro b _ hb
            have hne : b1.val ≠ b.val := fun h => hb (Subtype.ext h.symm)
            simp [gα, hneg, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · push Not at hneg
          rw [min_eq_left hneg, mul_zero]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp only [gα, not_lt.mpr hneg, ↓reduceIte, b.property.symm, zero_mul]
      simp_rw [hS_term]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
      have hy0_zero : lamFull y₀ * min 0 (F.ell y₀ α) = 0 := by
        have : y₀ ∉ S := Finset.notMem_erase y₀ Finset.univ
        simp [lamFull, this]
      rw [hy0_zero, zero_add]
      refine Finset.sum_nbij (fun y : S => y.val) ?_ ?_ ?_ ?_
      · intro y _; exact y.property
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro y hy; exact ⟨⟨y, Finset.mem_coe.mp hy⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro y _; simp [lamFull, y.property]
    rw [hsum_eq] at heq
    exact heq
  have hlam_add : IsAdditive (fun α => ∑ y : Fin K, lamFull y * min 0 (F.ell y α)) := by
    refine ⟨-h₀, fun x a => -ux x a, fun α => ?_⟩
    have h := hStep3_add α
    simp only [hfun] at h
    rw [Finset.sum_neg_distrib]
    linarith
  have hlam_zero : ∀ y : Fin K, lamFull y = 0 := by
    intro y
    have heq := F.prop_ii lamFull hlam_add y y₀
    have hy0 : lamFull y₀ = 0 := by
      have : y₀ ∉ S := Finset.notMem_erase y₀ Finset.univ
      simp [lamFull, this]
    rw [heq, hy0]
  -- Step 4 (Vanishing of all canonical coefficients)
  have hhyb_zero : ∀ (y : S) (b : PosFin B) α, hyb y b α = 0 := by
    intro y b α
    rw [hlam_yb y b α, hStep2 y b]
    have h0 := hlam_zero y.val
    simp only [lamFull, y.property, dite_true] at h0
    rw [h0, zero_mul]
  have hhfun_zero : ∀ α, hfun α = 0 := by
    intro α
    simpa [hlam_zero] using hStep3_add α
  have hcoeffs_h : h₀ = 0 ∧ ∀ x a, ux x a = 0 :=
    additive_eq_zero_of_normalized (fun x => by simp [ux]) hhfun_zero
  have hcoeffs_yb : ∀ (y : S) (b : PosFin B), cyb y b = 0 ∧ ∀ x a, wxyab x y a b = 0 :=
    fun y b => additive_eq_zero_of_normalized (fun x => by simp [wxyab]) (hhyb_zero y b)
  have hcyb_zero : ∀ (y : S) (b : PosFin B), cyb y b = 0 := fun y b => (hcoeffs_yb y b).1
  have hwxyab_zero : ∀ (x : Fin X) (y : S) (a : Fin A) (b : PosFin B), wxyab x y a b = 0 :=
    fun x y a b => (hcoeffs_yb y b).2 x a
  apply LinearMap.ext
  rintro ⟨v, t⟩
  rw [dual_eval_basis]
  change h₀ * t + (∑ x : Fin X, ∑ a : PosFin A, ux x a.val * v.1 (x, a)) +
    (∑ y : S, ∑ b : PosFin B, cyb y b * v.2.1 (y, b)) +
    (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
      wxyab x y a.val b * v.2.2 (x, y, a, b)) = 0
  rw [hcoeffs_h.1]
  simp [hcoeffs_h.2, hcyb_zero, hwxyab_zero]

/-- Signed affine decomposition of any behavior `p` on `S = Finset.univ.erase y₀` over `W_S`. -/
lemma exists_signed_decomp {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) (y₀ : Fin K)
    (yStar : Finset.univ.erase y₀) (p : Behavior X A K B) :
    ∃ γ : SatVert (B := B) F (Finset.univ.erase y₀) → ℝ,
      (∑ u : SatVert (B := B) F (Finset.univ.erase y₀), γ u = 1) ∧
      (∑ u : SatVert (B := B) F (Finset.univ.erase y₀),
        γ u • coordMap (Finset.univ.erase y₀) yStar
          (detBehaviorOn (Finset.univ.erase y₀) u.val.1 u.val.2) =
        coordMap (Finset.univ.erase y₀) yStar p) := by
  have htop := span_sat_eq_top F hB y₀ yStar
  have hmem : (coordMap (Finset.univ.erase y₀) yStar p, (1 : ℝ)) ∈
      Submodule.span ℝ (Set.range fun u : SatVert (B := B) F (Finset.univ.erase y₀) =>
        (coordMap (Finset.univ.erase y₀) yStar
          (detBehaviorOn (Finset.univ.erase y₀) u.val.1 u.val.2), (1 : ℝ))) := by
    rw [htop]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨γ, hγ⟩
  refine ⟨γ, ?_, ?_⟩
  · have h2 := congrArg Prod.snd hγ
    simpa [Prod.snd_sum, smul_eq_mul] using h2
  · have h1 := congrArg Prod.fst hγ
    simpa [Prod.fst_sum] using h1

end SharpBell

end

end Papers.bell_setting_bound
