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

public import Papers.sandpile_density.PortClusterHoles

/-!
# Lattice plaquettes and connectivity of the exterior boundary
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Filter Topology Finset MeasureTheory Asymptotics

/-!
# Lattice plaquettes and the connectivity of the exterior boundary

A single plaquette meets each component of the boundary an even number
of times. The same parity holds on every closed walk, by commuting steps
and deleting consecutive inverse steps. Joining two bonds through the
interior and the exterior then proves that there is only one component.
-/

section PlaquetteConnectivity

/-- The 6 other bonds in the two unit squares containing `e` in the `(e.2, j)` plane. -/
def squareNeighborsAt {d : ℕ} (e : Bond d) (j : Fin d) : Finset (Bond d) :=
  {(e.1, j), (e.1 + unitVec e.2, j), (e.1 + unitVec j, e.2),
   (e.1 - unitVec j, j), (e.1 + unitVec e.2 - unitVec j, j), (e.1 - unitVec j, e.2)}

/-- Plaquette neighbors of a bond `e`: all other bonds sharing a unit square with `e`. -/
def plaqNeighbors {d : ℕ} (e : Bond d) : Finset (Bond d) :=
  ((Finset.univ : Finset (Fin d)).erase e.2).biUnion (squareNeighborsAt e)

lemma card_squareNeighborsAt_le {d : ℕ} (e : Bond d) (j : Fin d) :
    (squareNeighborsAt e j).card ≤ 6 := by
  unfold squareNeighborsAt
  calc
    _ ≤ ({(e.1 + unitVec e.2, j), (e.1 + unitVec j, e.2), (e.1 - unitVec j, j),
          (e.1 + unitVec e.2 - unitVec j, j), (e.1 - unitVec j, e.2)} : Finset _).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ ({(e.1 + unitVec j, e.2), (e.1 - unitVec j, j),
          (e.1 + unitVec e.2 - unitVec j, j), (e.1 - unitVec j, e.2)} : Finset _).card + 2 := by
      have := Finset.card_insert_le (e.1 + unitVec e.2, j)
        {(e.1 + unitVec j, e.2), (e.1 - unitVec j, j),
         (e.1 + unitVec e.2 - unitVec j, j), (e.1 - unitVec j, e.2)}
      omega
    _ ≤ ({(e.1 - unitVec j, j),
          (e.1 + unitVec e.2 - unitVec j, j), (e.1 - unitVec j, e.2)} : Finset _).card + 3 := by
      have := Finset.card_insert_le (e.1 + unitVec j, e.2)
        {(e.1 - unitVec j, j), (e.1 + unitVec e.2 - unitVec j, j), (e.1 - unitVec j, e.2)}
      omega
    _ ≤ ({(e.1 + unitVec e.2 - unitVec j, j), (e.1 - unitVec j, e.2)} : Finset _).card + 4 := by
      have := Finset.card_insert_le (e.1 - unitVec j, j)
        {(e.1 + unitVec e.2 - unitVec j, j), (e.1 - unitVec j, e.2)}
      omega
    _ ≤ ({(e.1 - unitVec j, e.2)} : Finset _).card + 5 := by
      have := Finset.card_insert_le (e.1 + unitVec e.2 - unitVec j, j) {(e.1 - unitVec j, e.2)}
      omega
    _ = 6 := by simp

/-- Each bond has at most `6(d - 1)` plaquette neighbors. -/
theorem card_plaqNeighbors_le {d : ℕ} (e : Bond d) :
    (plaqNeighbors e).card ≤ 6 * (d - 1) := by
  unfold plaqNeighbors
  calc
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin d)).erase e.2, (squareNeighborsAt e j).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin d)).erase e.2, 6 :=
      Finset.sum_le_sum fun j _ => card_squareNeighborsAt_le e j
    _ = ((Finset.univ : Finset (Fin d)).erase e.2).card * 6 := by simp
    _ = 6 * (d - 1) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, mul_comm]

/-- The 4 bonds of the unit square with base `base` in coordinate directions `i ≠ j`. -/
def squareBonds {d : ℕ} (base : Site d) (i j : Fin d) : Finset (Bond d) :=
  {(base, i), (base + unitVec i, j), (base + unitVec j, i), (base, j)}

lemma squareBonds_comm {d : ℕ} (base : Site d) (i j : Fin d) :
    squareBonds base i j = squareBonds base j i := by
  ext e
  simp only [squareBonds, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Any two distinct bonds of the same unit square are plaquette neighbors. -/
lemma mem_plaqNeighbors_of_squareBonds {d : ℕ} {base : Site d} {i j : Fin d} (hij : i ≠ j)
    {e₁ e₂ : Bond d} (h1 : e₁ ∈ squareBonds base i j) (h2 : e₂ ∈ squareBonds base i j)
    (hne : e₁ ≠ e₂) : e₂ ∈ plaqNeighbors e₁ := by
  have hcase : ∀ {a b : Fin d}, a ≠ b → ∀ {u v : Bond d},
      (u = (base, a) ∨ u = (base + unitVec b, a)) → v ∈ squareBonds base a b → u ≠ v →
      v ∈ plaqNeighbors u := by
    intro a b hab u v hu hv hne'
    rcases hu with rfl | rfl
    · refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩, ?_⟩
      simp only [squareBonds, Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [squareNeighborsAt, Finset.mem_insert, Finset.mem_singleton]
      rcases hv with rfl | rfl | rfl | rfl
      · exact absurd rfl hne'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩, ?_⟩
      simp only [squareBonds, Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [squareNeighborsAt, Finset.mem_insert, Finset.mem_singleton]
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
          ext <;> simp [add_right_comm])))))
      · exact absurd rfl hne'
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
  simp only [squareBonds, Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with rfl | rfl | rfl | rfl
  · exact hcase hij (Or.inl rfl) h2 hne
  · rw [squareBonds_comm] at h2
    exact hcase hij.symm (Or.inr rfl) h2 hne
  · exact hcase hij (Or.inr rfl) h2 hne
  · rw [squareBonds_comm] at h2
    exact hcase hij.symm (Or.inl rfl) h2 hne

/-- Plaquette adjacency is symmetric. -/
theorem plaqNeighbors_symm {d : ℕ} {e₁ e₂ : Bond d} (h : e₂ ∈ plaqNeighbors e₁) :
    e₁ ∈ plaqNeighbors e₂ := by
  rcases Finset.mem_biUnion.mp h with ⟨j, hj, hmem⟩
  have hji : j ≠ e₁.2 := Finset.ne_of_mem_erase hj
  simp only [squareNeighborsAt, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine mem_plaqNeighbors_of_squareBonds (base := e₁.1) hji.symm ?_ ?_ ?_
    · simp [squareBonds]
    · simp [squareBonds]
    · intro he; exact hji (congrArg Prod.snd he)
  · refine mem_plaqNeighbors_of_squareBonds (base := e₁.1) hji.symm ?_ ?_ ?_
    · simp [squareBonds]
    · simp [squareBonds]
    · intro he; exact hji (congrArg Prod.snd he)
  · refine mem_plaqNeighbors_of_squareBonds (base := e₁.1) hji.symm ?_ ?_ ?_
    · simp [squareBonds]
    · simp [squareBonds]
    · intro he
      have := congrFun (congrArg Prod.fst he) j
      simp [unitVec] at this
  · refine mem_plaqNeighbors_of_squareBonds (base := e₁.1 - unitVec j) hji.symm ?_ ?_ ?_
    · simp [squareBonds]
    · simp [squareBonds]
    · intro he; exact hji (congrArg Prod.snd he)
  · refine mem_plaqNeighbors_of_squareBonds (base := e₁.1 - unitVec j) hji.symm ?_ ?_ ?_
    · simp [squareBonds, sub_eq_add_neg, add_right_comm]
    · simp [squareBonds]
    · intro he; exact hji (congrArg Prod.snd he)
  · refine mem_plaqNeighbors_of_squareBonds (base := e₁.1 - unitVec j) hji.symm ?_ ?_ ?_
    · simp [squareBonds]
    · simp [squareBonds]
    · intro he
      have := congrFun (congrArg Prod.fst he) j
      simp [unitVec] at this

/-- Plaquette adjacency relation between bonds. -/
def PlaqAdj {d : ℕ} (e₁ e₂ : Bond d) : Prop := e₂ ∈ plaqNeighbors e₁

lemma PlaqAdj.symm {d : ℕ} {e₁ e₂ : Bond d} (h : PlaqAdj e₁ e₂) : PlaqAdj e₂ e₁ :=
  plaqNeighbors_symm h

/-- Mod-2 crossing parity of a bond set `P` around the unit square `(base, i, j)`. -/
def squareParity {d : ℕ} (P : Bond d → Bool) (base : Site d) (i j : Fin d) : Bool :=
  xor (xor (P (base, i)) (P (base + unitVec i, j)))
      (xor (P (base + unitVec j, i)) (P (base, j)))

/-- Every unit square contains an even number of boundary bonds of `K`. -/
lemma squareParity_isBoundary {d : ℕ} (K : Finset (Site d)) (base : Site d) (i j : Fin d) :
    squareParity (isBoundary K) base i j = false := by
  unfold squareParity isBoundary bondLo bondHi
  have hcomm : base + unitVec j + unitVec i = base + unitVec i + unitVec j := by
    rw [add_right_comm]
  rw [hcomm]
  generalize decide (base ∈ K) = a
  generalize decide (base + unitVec i ∈ K) = b
  generalize decide (base + unitVec i + unitVec j ∈ K) = c
  generalize decide (base + unitVec j ∈ K) = e'
  cases a <;> cases b <;> cases c <;> cases e' <;> rfl

/-- Endpoint of a lattice walk given by a list of steps starting at `x`. -/
def walkEnd {d : ℕ} (x : Site d) : List (Step d) → Site d
  | [] => x
  | s :: ws => walkEnd (stepSite x s) ws

/-- Mod-2 intersection parity of a walk with a bond predicate `C`. -/
def walkParity {d : ℕ} (C : Bond d → Bool) (x : Site d) : List (Step d) → Bool
  | [] => false
  | s :: ws => xor (C (stepBond x s)) (walkParity C (stepSite x s) ws)

lemma walkEnd_append {d : ℕ} (x : Site d) (ws₁ ws₂ : List (Step d)) :
    walkEnd x (ws₁ ++ ws₂) = walkEnd (walkEnd x ws₁) ws₂ := by
  induction ws₁ generalizing x with
  | nil => rfl
  | cons s ws ih => exact ih (stepSite x s)

lemma walkParity_append {d : ℕ} (C : Bond d → Bool) (x : Site d) (ws₁ ws₂ : List (Step d)) :
    walkParity C x (ws₁ ++ ws₂) =
      xor (walkParity C x ws₁) (walkParity C (walkEnd x ws₁) ws₂) := by
  induction ws₁ generalizing x with
  | nil => simp [walkParity, walkEnd]
  | cons s ws ih =>
    simp only [List.cons_append, walkParity, walkEnd, ih, Bool.xor_assoc]

/-- Commuting any two consecutive steps preserves `walkParity` whenever every unit square
has even parity under `C`. -/
lemma walkParity_swap_two {d : ℕ} {C : Bond d → Bool}
    (hsq : ∀ base i j, i ≠ j → squareParity C base i j = false)
    (x : Site d) (s₁ s₂ : Step d) :
    xor (C (stepBond x s₁)) (C (stepBond (stepSite x s₁) s₂)) =
      xor (C (stepBond x s₂)) (C (stepBond (stepSite x s₂) s₁)) := by
  rcases s₁ with ⟨i, b₁⟩
  rcases s₂ with ⟨j, b₂⟩
  by_cases hij : i = j
  · subst hij
    cases b₁ <;> cases b₂
    · rfl
    · have h1 := stepBond_opposite x (i, false)
      have h2 := stepBond_opposite x (i, true)
      simp only [oppositeStep, Bool.not_false, Bool.not_true] at h1 h2
      rw [h1, h2]
      simp
    · have h1 := stepBond_opposite x (i, true)
      have h2 := stepBond_opposite x (i, false)
      simp only [oppositeStep, Bool.not_false, Bool.not_true] at h1 h2
      rw [h1, h2]
      simp
    · rfl
  · cases b₁ <;> cases b₂
    · have h := hsq (x - unitVec i - unitVec j) i j hij
      unfold squareParity at h
      have e1 : stepBond x (i, false) = (x - unitVec i - unitVec j + unitVec j, i) := by
        simp [stepBond]
      have e2 : stepBond (stepSite x (i, false)) (j, false) = (x - unitVec i - unitVec j, j) := by
        simp [stepBond, stepSite, stepDelta, sub_eq_add_neg]
      have e3 : stepBond x (j, false) = (x - unitVec i - unitVec j + unitVec i, j) := by
        simp only [stepBond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
        abel
      have e4 : stepBond (stepSite x (j, false)) (i, false) = (x - unitVec i - unitVec j, i) := by
        simp only [stepBond, stepSite, stepDelta, Bool.false_eq_true, ↓reduceIte,
          Prod.mk.injEq, and_true]
        abel
      rw [e1, e2, e3, e4]
      generalize C (x - unitVec i - unitVec j, i) = a₁ at h ⊢
      generalize C (x - unitVec i - unitVec j + unitVec i, j) = a₂ at h ⊢
      generalize C (x - unitVec i - unitVec j + unitVec j, i) = a₃ at h ⊢
      generalize C (x - unitVec i - unitVec j, j) = a₄ at h ⊢
      cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> first | rfl | contradiction
    · have h := hsq (x - unitVec i) i j hij
      unfold squareParity at h
      have e1 : stepBond x (i, false) = (x - unitVec i, i) := by simp [stepBond]
      have e2 : stepBond (stepSite x (i, false)) (j, true) = (x - unitVec i, j) := by
        simp [stepBond, stepSite, stepDelta, sub_eq_add_neg]
      have e3 : stepBond x (j, true) = (x - unitVec i + unitVec i, j) := by simp [stepBond]
      have e4 : stepBond (stepSite x (j, true)) (i, false) = (x - unitVec i + unitVec j, i) := by
        simp only [stepBond, stepSite, stepDelta, Bool.false_eq_true, ↓reduceIte,
          Prod.mk.injEq, and_true]
        abel
      rw [e1, e2, e3, e4]
      generalize C (x - unitVec i, i) = a₁ at h ⊢
      generalize C (x - unitVec i + unitVec i, j) = a₂ at h ⊢
      generalize C (x - unitVec i + unitVec j, i) = a₃ at h ⊢
      generalize C (x - unitVec i, j) = a₄ at h ⊢
      cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> first | rfl | contradiction
    · have h := hsq (x - unitVec j) i j hij
      unfold squareParity at h
      have e1 : stepBond x (i, true) = (x - unitVec j + unitVec j, i) := by simp [stepBond]
      have e2 : stepBond (stepSite x (i, true)) (j, false) = (x - unitVec j + unitVec i, j) := by
        simp only [stepBond, stepSite, stepDelta, Bool.false_eq_true, ↓reduceIte,
          Prod.mk.injEq, and_true]
        abel
      have e3 : stepBond x (j, false) = (x - unitVec j, j) := by simp [stepBond]
      have e4 : stepBond (stepSite x (j, false)) (i, true) = (x - unitVec j, i) := by
        simp [stepBond, stepSite, stepDelta, sub_eq_add_neg]
      rw [e1, e2, e3, e4]
      generalize C (x - unitVec j, i) = a₁ at h ⊢
      generalize C (x - unitVec j + unitVec i, j) = a₂ at h ⊢
      generalize C (x - unitVec j + unitVec j, i) = a₃ at h ⊢
      generalize C (x - unitVec j, j) = a₄ at h ⊢
      cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> first | rfl | contradiction
    · have h := hsq x i j hij
      unfold squareParity at h
      have e1 : stepBond x (i, true) = (x, i) := by simp [stepBond]
      have e2 : stepBond (stepSite x (i, true)) (j, true) = (x + unitVec i, j) := by
        simp [stepBond, stepSite, stepDelta]
      have e3 : stepBond x (j, true) = (x, j) := by simp [stepBond]
      have e4 : stepBond (stepSite x (j, true)) (i, true) = (x + unitVec j, i) := by
        simp [stepBond, stepSite, stepDelta]
      rw [e1, e2, e3, e4]
      generalize C (x, i) = a₁ at h ⊢
      generalize C (x + unitVec i, j) = a₂ at h ⊢
      generalize C (x + unitVec j, i) = a₃ at h ⊢
      generalize C (x, j) = a₄ at h ⊢
      cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> first | rfl | contradiction

lemma walkEnd_perm {d : ℕ} {ws₁ ws₂ : List (Step d)} (h : List.Perm ws₁ ws₂) :
    ∀ x : Site d, walkEnd x ws₁ = walkEnd x ws₂ := by
  induction h with
  | nil => intro _; rfl
  | cons s _ ih => intro x; exact ih (stepSite x s)
  | swap s₁ s₂ l =>
    intro x
    simp only [walkEnd, stepSite_comm x s₂ s₁]
  | trans _ _ ih₁ ih₂ => intro x; exact (ih₁ x).trans (ih₂ x)

lemma walkParity_perm {d : ℕ} {C : Bond d → Bool}
    (hsq : ∀ base i j, i ≠ j → squareParity C base i j = false)
    {ws₁ ws₂ : List (Step d)} (h : List.Perm ws₁ ws₂) :
    ∀ x : Site d, walkParity C x ws₁ = walkParity C x ws₂ := by
  induction h with
  | nil => intro _; rfl
  | cons s _ ih =>
    intro x
    simp only [walkParity, ih (stepSite x s)]
  | swap s₁ s₂ l =>
    intro x
    simp only [walkParity, ← Bool.xor_assoc, stepSite_comm x s₂ s₁]
    rw [walkParity_swap_two hsq x s₂ s₁]
  | trans _ _ ih₁ ih₂ => intro x; exact (ih₁ x).trans (ih₂ x)

private def coordDisp {d : ℕ} (i : Fin d) : List (Step d) → ℤ
  | [] => 0
  | s :: ws => (if s.1 = i then (if s.2 then 1 else -1) else 0) + coordDisp i ws

private lemma walkEnd_coord {d : ℕ} (i : Fin d) (x : Site d) (ws : List (Step d)) :
    walkEnd x ws i = x i + coordDisp i ws := by
  induction ws generalizing x with
  | nil => simp [walkEnd, coordDisp]
  | cons s ws ih =>
    rcases s with ⟨j, b⟩
    rw [walkEnd, ih, coordDisp]
    by_cases hji : j = i
    · subst hji
      cases b <;> simp [stepSite, stepDelta] <;> omega
    · cases b <;> simp [stepSite, stepDelta, unitVec_ne (Ne.symm hji), hji]

private lemma coordDisp_nonneg_of_notMem_false {d : ℕ} (i : Fin d) (ws : List (Step d))
    (h : (i, false) ∉ ws) : 0 ≤ coordDisp i ws := by
  induction ws with
  | nil => simp [coordDisp]
  | cons s ws ih =>
    have hne : s ≠ (i, false) := fun he => h (he ▸ List.mem_cons_self ..)
    have htail : (i, false) ∉ ws := fun hm => h (List.mem_cons_of_mem _ hm)
    have hih := ih htail
    rcases s with ⟨j, b⟩
    simp only [coordDisp]
    by_cases hji : j = i
    · subst hji
      cases b
      · exact absurd rfl hne
      · simp; omega
    · simp [hji, hih]

private lemma coordDisp_nonpos_of_notMem_true {d : ℕ} (i : Fin d) (ws : List (Step d))
    (h : (i, true) ∉ ws) : coordDisp i ws ≤ 0 := by
  induction ws with
  | nil => simp [coordDisp]
  | cons s ws ih =>
    have hne : s ≠ (i, true) := fun he => h (he ▸ List.mem_cons_self ..)
    have htail : (i, true) ∉ ws := fun hm => h (List.mem_cons_of_mem _ hm)
    have hih := ih htail
    rcases s with ⟨j, b⟩
    simp only [coordDisp]
    by_cases hji : j = i
    · subst hji
      cases b
      · simp; omega
      · exact absurd rfl hne
    · simp [hji, hih]

private lemma exists_perm_cons_of_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ l', List.Perm l (a :: l') := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact ⟨xs, List.Perm.refl _⟩
    · rcases ih hm with ⟨l', hl'⟩
      exact ⟨x :: l', (List.Perm.cons x hl').trans (List.Perm.swap a x l')⟩

/-- Every closed lattice walk has even intersection (parity `false`) with any bond set `C`
that meets every unit square an even number of times. -/
theorem walkParity_closed_eq_false {d : ℕ} {C : Bond d → Bool}
    (hsq : ∀ base i j, i ≠ j → squareParity C base i j = false) :
    ∀ (n : ℕ) (ws : List (Step d)) (x : Site d), ws.length ≤ n → walkEnd x ws = x →
      walkParity C x ws = false := by
  intro n
  induction n with
  | zero =>
    intro ws x hlen _
    cases ws with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ws x hlen hclosed
    cases ws with
    | nil => rfl
    | cons s rest =>
      have hopp_mem : oppositeStep s ∈ rest := by
        have hc := walkEnd_coord s.1 x (s :: rest)
        rw [hclosed] at hc
        simp only [coordDisp, ↓reduceIte] at hc
        rcases s with ⟨i, b⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc
          by_contra hnot
          have := coordDisp_nonpos_of_notMem_true i rest hnot
          omega
        · simp only [↓reduceIte] at hc
          by_contra hnot
          have := coordDisp_nonneg_of_notMem_false i rest hnot
          omega
      rcases exists_perm_cons_of_mem hopp_mem with ⟨rest', hperm⟩
      have hperm_full : List.Perm (s :: rest) (s :: oppositeStep s :: rest') :=
        List.Perm.cons s hperm
      have hlen' : rest'.length ≤ n := by
        have hl := hperm.length_eq
        simp only [List.length_cons] at hlen hl
        omega
      have hclosed' : walkEnd x rest' = x := by
        have h1 := walkEnd_perm hperm_full x
        rw [hclosed] at h1
        simp only [walkEnd, stepSite_opposite] at h1
        exact h1.symm
      rw [walkParity_perm hsq hperm_full x]
      simp only [walkParity, stepBond_opposite, stepSite_opposite, ← Bool.xor_assoc,
        Bool.xor_self, Bool.false_xor]
      exact ih rest' x hlen' hclosed'

/-- Convert `ConnectedIn S x y` into an explicit walk staying inside `S`. -/
private lemma walk_of_connectedIn {d : ℕ} {S : Set (Site d)} {x y : Site d}
    (h : ConnectedIn S x y) :
    ∃ ws : List (Step d), walkEnd x ws = y ∧
      ∀ (C : Bond d → Bool),
        (∀ e, C e = true → (bondLo e ∈ S ∧ bondHi e ∉ S) ∨ (bondLo e ∉ S ∧ bondHi e ∈ S)) →
        walkParity C x ws = false := by
  obtain ⟨_, chain⟩ := h
  induction chain with
  | refl =>
    exact ⟨[], rfl, fun _ _ => rfl⟩
  | @tail u v hxu huv ih =>
    rcases ih with ⟨ws, hws, hpar⟩
    rcases huv with ⟨hu, hv, s, rfl⟩
    refine ⟨ws ++ [s], ?_, fun C hC => ?_⟩
    · rw [walkEnd_append, hws]; rfl
    · rw [walkParity_append, hpar C hC, hws]
      simp only [walkParity, Bool.false_xor, Bool.xor_false]
      cases hval : C (stepBond u s)
      · rfl
      · rcases hC _ hval with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases stepBond_endpoints u s with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact absurd (e2.symm ▸ hv) h2
        · exact absurd (e2.symm ▸ hu) h2
        · exact absurd (e1.symm ▸ hu) h1
        · exact absurd (e1.symm ▸ hv) h1

/-- Reachability inside a bond set `cut` under plaquette adjacency `PlaqAdj`. -/
def PlaqConnIn {d : ℕ} (cut : Finset (Bond d)) (e₁ e₂ : Bond d) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ cut ∧ v ∈ cut ∧ PlaqAdj u v) e₁ e₂

lemma PlaqConnIn.symm {d : ℕ} {cut : Finset (Bond d)} {e₁ e₂ : Bond d}
    (h : PlaqConnIn cut e₁ e₂) : PlaqConnIn cut e₂ e₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih => exact Relation.ReflTransGen.head ⟨huv.2.1, huv.1, huv.2.2.symm⟩ ih

/-- Connectivity of the Peierls boundary, Section 6 of the density paper.
For any finite connected `K ⊆ ℤ^d` (`d ≥ 2`), the boundary of its hole filling is connected in the
unit-square (plaquette) adjacency graph. -/
theorem boundary_plaq_connected {d : ℕ} (hd : 2 ≤ d) {K : Finset (Site d)}
    (hKconn : ∀ a ∈ K, ∀ b ∈ K, ConnectedIn (K : Set (Site d)) a b)
    {e₁ e₂ : Bond d} (he₁ : e₁ ∈ boundaryBonds (filledK K hd))
    (he₂ : e₂ ∈ boundaryBonds (filledK K hd)) :
    PlaqConnIn (boundaryBonds (filledK K hd)) e₁ e₂ := by
  classical
  set hull := filledK K hd
  set cut := boundaryBonds hull
  let C : Bond d → Bool := fun e => decide (e ∈ cut ∧ PlaqConnIn cut e₁ e)
  have hC_sub : ∀ e, C e = true →
      (bondLo e ∈ (hull : Set (Site d)) ∧ bondHi e ∉ (hull : Set (Site d))) ∨
      (bondLo e ∉ (hull : Set (Site d)) ∧ bondHi e ∈ (hull : Set (Site d))) := by
    intro e he
    have hm : e ∈ cut := (of_decide_eq_true he).1
    exact (mem_boundaryBonds_iff hull e).mp hm
  have hC_sq : ∀ base i j, i ≠ j → squareParity C base i j = false := by
    intro base i j hij
    by_cases hex : ∃ b ∈ squareBonds base i j, C b = true
    · rcases hex with ⟨b₀, hb₀, hCb₀⟩
      have hagree : ∀ b ∈ squareBonds base i j, C b = isBoundary hull b := by
        intro b hb
        cases hbd : isBoundary hull b
        · cases hCb : C b
          · rfl
          · have hm : b ∈ cut := (of_decide_eq_true hCb).1
            have hbtrue := (isBoundary_eq_true_iff hull b).mpr hm
            rw [hbd] at hbtrue
            contradiction
        · have hbcut : b ∈ cut := (isBoundary_eq_true_iff hull b).mp hbd
          have hb₀' := of_decide_eq_true hCb₀
          have hconn : PlaqConnIn cut e₁ b := by
            by_cases heq : b₀ = b
            · exact heq ▸ hb₀'.2
            · exact hb₀'.2.tail ⟨hb₀'.1, hbcut, mem_plaqNeighbors_of_squareBonds hij hb₀ hb heq⟩
          simp [C, hbcut, hconn]
      unfold squareParity
      rw [hagree (base, i) (by simp [squareBonds]),
        hagree (base + unitVec i, j) (by simp [squareBonds]),
        hagree (base + unitVec j, i) (by simp [squareBonds]),
        hagree (base, j) (by simp [squareBonds])]
      exact squareParity_isBoundary hull base i j
    · push Not at hex
      have hfalse : ∀ b ∈ squareBonds base i j, C b = false := fun b hb =>
        Bool.eq_false_iff.mpr (hex b hb)
      unfold squareParity
      rw [hfalse (base, i) (by simp [squareBonds]),
        hfalse (base + unitVec i, j) (by simp [squareBonds]),
        hfalse (base + unitVec j, i) (by simp [squareBonds]),
        hfalse (base, j) (by simp [squareBonds])]
      rfl
  by_contra hnot
  -- Extract inner and outer endpoints and steps across `e₁` and `e₂`.
  have hstep_of : ∀ e ∈ cut, ∃ u v s,
      u ∈ hull ∧ v ∉ hull ∧ v = stepSite u s ∧ stepBond u s = e := by
    intro e he
    rcases (mem_boundaryBonds_iff hull e).mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨bondLo e, bondHi e, (e.2, true), h1, h2,
        by simp [stepSite, stepDelta, bondLo, bondHi], by simp [stepBond, bondLo]⟩
    · exact ⟨bondHi e, bondLo e, (e.2, false), h2, h1,
        by simp [stepSite, stepDelta, bondLo, bondHi], by simp [stepBond, bondHi]⟩
  rcases hstep_of e₁ he₁ with ⟨u₁, v₁, s₁, hu₁, hv₁, hv₁Eq, he₁Eq⟩
  rcases hstep_of e₂ he₂ with ⟨u₂, v₂, s₂, hu₂, hv₂, hv₂Eq, he₂Eq⟩
  rcases walk_of_connectedIn (filledK_connected hd hKconn hu₂ hu₁) with ⟨w_in, hw_in_end, hw_in_par⟩
  rcases walk_of_connectedIn (compl_filledK_connected K hd hv₁ hv₂) with
    ⟨w_out, hw_out_end, hw_out_par⟩
  have hC_sub_compl : ∀ e, C e = true →
      (bondLo e ∈ (hull : Set (Site d))ᶜ ∧ bondHi e ∉ (hull : Set (Site d))ᶜ) ∨
      (bondLo e ∉ (hull : Set (Site d))ᶜ ∧ bondHi e ∈ (hull : Set (Site d))ᶜ) := by
    intro e he
    rcases hC_sub e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨not_not.mpr h1, h2⟩
    · exact Or.inl ⟨h1, not_not.mpr h2⟩
  let w : List (Step d) := w_in ++ [s₁] ++ w_out ++ [oppositeStep s₂]
  have hw_closed : walkEnd u₂ w = u₂ := by
    simp only [w, walkEnd_append, hw_in_end, walkEnd, ← hv₁Eq, hw_out_end, hv₂Eq, stepSite_opposite]
  have hw_par : walkParity C u₂ w = false :=
    walkParity_closed_eq_false hC_sq w.length w u₂ le_rfl hw_closed
  have hCe₁ : C e₁ = true := decide_eq_true ⟨he₁, Relation.ReflTransGen.refl⟩
  have hCe₂ : C e₂ = false := decide_eq_false (fun h => hnot h.2)
  have hw_calc : walkParity C u₂ w = true := by
    simp only [w, walkParity_append, walkEnd_append, hw_in_end, walkEnd, ← hv₁Eq, hw_out_end,
      hw_in_par C hC_sub, hw_out_par C hC_sub_compl]
    simp only [walkParity, he₁Eq, hCe₁, hv₂Eq, stepBond_opposite, he₂Eq, hCe₂]
    rfl
  rw [hw_calc] at hw_par
  exact absurd hw_par (by decide)

end PlaquetteConnectivity

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
