module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Why Thirds Cost More Than Quarters in Search on a Circle",
Hexagon 2612.05288v1 (2026), https://hexagonmath.org/2612.05288v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/circle-search/tree/c328901d24a212e05a3e06dbf5cebd93ecfb167e
-/

public import Mathlib
public import Papers.circle_search.RotationRanks
public import Papers.circle_search.BatchCapacity
public import Papers.circle_search.RotationCost

/-!
# RotationProjectedBounds

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

/-!
# Finite Combinatorial Lower Bounds (Equations (6) and (7))

Purely combinatorial proofs of the manuscript's finite lower bounds on `D_r(N, α)`:
1. Eq. (6): `2 * b * h ≥ N` by double counting cell windows.
2. Eq. (7): `b * (q * h + E) ≥ N * ⌈q / 2⌉` (with `E = max_i |q d_i - p N|`, no divisibility
   assumption on `N`) by subdividing each cell into `q` sites and projecting modulo `N`.
3. Link between `maxApproxError` and `RotationRanks.testCellCount_approx_error`:
   `E / q ≤ N * |α - p / q| + 1`.
-/

namespace RotationProjectedBounds

open RotationRanks BatchCapacity RotationCost

/-! ## Section 1: Elementary Finite Helpers -/

private lemma card_le_one_of_forall_eq {α : Type*} {s : Finset α}
    (h : ∀ a ∈ s, ∀ b ∈ s, a = b) : s.card ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hs : s ⊆ {a} := by
      intro b hb
      rw [Finset.mem_singleton]
      exact h b hb a ha
    exact (Finset.card_le_card hs).trans (by simp)

private lemma exists_mem_eq_sup_nat {α : Type*}
    (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    ∃ a ∈ s, s.sup f = f a := by
  classical
  refine Finset.induction_on s ?_ ?_ hs
  · intro h; simp at h
  · intro a t hat ih _
    rw [Finset.sup_insert]
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_insert_self a ∅, by simp⟩
    · rcases ih ht with ⟨b, hb, hbf⟩
      rw [hbf]
      by_cases hle : f a ≤ f b
      · exact ⟨b, Finset.mem_insert_of_mem hb, sup_eq_right.2 hle⟩
      · exact ⟨a, Finset.mem_insert_self a t, sup_eq_left.2 (by omega)⟩

private lemma card_filter_eq_sum_ite {α : Type*}
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ a ∈ s, if p a then (1 : ℕ) else 0 := by
  calc (s.filter p).card
      = ∑ _a ∈ s.filter p, (1 : ℕ) := by
          symm
          rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ a ∈ s, if p a then (1 : ℕ) else 0 := Finset.sum_filter p (fun _ => 1)

private lemma nat_mod_eq_of_int_sub_mul {a b N : ℕ} (hN : 0 < N) {K : ℤ}
    (h : (a : ℤ) = (b : ℤ) + K * (N : ℤ)) : a % N = b % N := by
  have ha : N * (a / N) + a % N = a := Nat.div_add_mod a N
  have hb : N * (b / N) + b % N = b := Nat.div_add_mod b N
  have ha_lt : a % N < N := Nat.mod_lt a hN
  have hb_lt : b % N < N := Nat.mod_lt b hN
  have hdiff : ((a % N : ℕ) : ℤ) - ((b % N : ℕ) : ℤ) =
      (N : ℤ) * (((b / N : ℕ) : ℤ) + K - ((a / N : ℕ) : ℤ)) := by
    have haZ : (N : ℤ) * ((a / N : ℕ) : ℤ) + ((a % N : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast ha
    have hbZ : (N : ℤ) * ((b / N : ℕ) : ℤ) + ((b % N : ℕ) : ℤ) = (b : ℤ) := by exact_mod_cast hb
    linarith
  set M : ℤ := ((b / N : ℕ) : ℤ) + K - ((a / N : ℕ) : ℤ)
  have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  have hM0 : M = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (N : ℤ) * M ≤ -(N : ℤ) := by nlinarith
      omega
    · have : (N : ℤ) ≤ (N : ℤ) * M := by nlinarith
      omega
  rw [hM0, mul_zero] at hdiff
  omega

/-! ## Section 2: Basic Covering Bound — Equation (6) -/

/-- Forward cyclic cell window of length `h` starting at `ep`. -/
def cellWindow {N : ℕ} (hN : 0 < N) (h : ℕ) (ep : Fin N) : Finset (Fin N) :=
  (Finset.range h).image (fun u => ⟨(ep.val + u) % N, Nat.mod_lt _ hN⟩)

lemma card_cellWindow_le {N : ℕ} (hN : 0 < N) (h : ℕ) (ep : Fin N) :
    (cellWindow hN h ep).card ≤ h := by
  calc (cellWindow hN h ep).card
      ≤ (Finset.range h).card := Finset.card_image_le
    _ = h := Finset.card_range h

theorem card_le_mul_of_endpointsCoverWithin {N h : ℕ} (hN : 0 < N)
    {E : Finset (Fin N)} (hcov : EndpointsCoverWithin E h) :
    N ≤ E.card * h := by
  have hsub : (Finset.univ : Finset (Fin N)) ⊆ E.biUnion (cellWindow hN h) := by
    intro x _
    rcases hcov x with ⟨ep, hep, u, hu, hxeq⟩
    rw [Finset.mem_biUnion]
    refine ⟨ep, hep, Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, Fin.ext hxeq.symm⟩⟩
  calc N = (Finset.univ : Finset (Fin N)).card := by rw [Finset.card_univ, Fintype.card_fin]
    _ ≤ (E.biUnion (cellWindow hN h)).card := Finset.card_le_card hsub
    _ ≤ ∑ ep ∈ E, (cellWindow hN h ep).card := Finset.card_biUnion_le
    _ ≤ ∑ _ep ∈ E, h := Finset.sum_le_sum (fun ep _ => card_cellWindow_le hN h ep)
    _ = E.card * h := by rw [Finset.sum_const, smul_eq_mul]

lemma card_batchEndpoints_le (N : ℕ) (α : ℝ) {b : ℕ} (qs : Fin b → Fin (N - 1)) :
    (batchEndpoints N α qs).card ≤ 2 * b := by
  unfold batchEndpoints
  calc ((Finset.univ.image (fun j : Fin b => testStartRank N α (qs j))) ∪
        (Finset.univ.image (fun j : Fin b => testEndRank N α (qs j)))).card
      ≤ (Finset.univ.image (fun j : Fin b => testStartRank N α (qs j))).card +
        (Finset.univ.image (fun j : Fin b => testEndRank N α (qs j))).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin b)).card + (Finset.univ : Finset (Fin b)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * b := by rw [Finset.card_univ, Fintype.card_fin]; omega

/-- Equation (6): `2 * b * h ≥ N` whenever `b` first-round tests cover all ranks within `< h`. -/
theorem basic_covering_lower_bound {N : ℕ} (hN : 0 < N) (α : ℝ) {b h : ℕ}
    (qs : Fin b → Fin (N - 1))
    (hcov : EndpointsCoverWithin (batchEndpoints N α qs) h) :
    N ≤ 2 * b * h :=
  le_trans (card_le_mul_of_endpointsCoverWithin hN hcov)
    (Nat.mul_le_mul_right h (card_batchEndpoints_le N α qs))

/-! ## Section 3: Projected Incidence Bound — Equation (7) -/

/-- The manuscript's rational-length discrepancy `E = max_i |q d_i - p N|`. -/
noncomputable def maxApproxError (N : ℕ) (α : ℝ) (hα : Irrational α) (p q : ℕ) : ℕ :=
  Finset.univ.sup (fun i : Fin (N - 1) =>
    Int.natAbs ((q : ℤ) * (testCellCount N α hα i : ℤ) - (p : ℤ) * (N : ℤ)))

/-- Projected residues modulo `N` touched by the `q * h` subdivided sites starting at `q * ep`. -/
def projWindow {N : ℕ} (hN : 0 < N) (q h : ℕ) (ep : Fin N) : Finset (Fin N) :=
  (Finset.range (q * h)).image (fun w => ⟨(q * ep.val + w) % N, Nat.mod_lt _ hN⟩)

/-- Projected residues modulo `N` touched by either endpoint window of test `i`. -/
noncomputable def queryProjResidues {N : ℕ} (hN : 0 < N) (α : ℝ) (q h : ℕ)
    (i : Fin (N - 1)) : Finset (Fin N) :=
  projWindow hN q h (testStartRank N α i) ∪ projWindow hN q h (testEndRank N α i)

/-- Site `(y + t * N)` (the `t`-th preimage of residue `y` modulo `N`) lies in a cell
within `< h` of endpoint `ep`. -/
private def coversSite {N q : ℕ} (h : ℕ) (ep y : Fin N) (t : Fin q) : Prop :=
  ∃ u < h, (y.val + t.val * N) / q = (ep.val + u) % N

private lemma site_div_lt {N q : ℕ} (_hq : 0 < q) (y : Fin N) (t : Fin q) :
    (y.val + t.val * N) / q < N := by
  have hy : y.val < N := y.isLt
  have ht : t.val < q := t.isLt
  have hdm : q * ((y.val + t.val * N) / q) + (y.val + t.val * N) % q = y.val + t.val * N :=
    Nat.div_add_mod _ q
  have hmul : y.val + t.val * N < q * N := by nlinarith
  by_contra hge
  have : q * N ≤ q * ((y.val + t.val * N) / q) := Nat.mul_le_mul_left q (by omega)
  omega

private lemma coversSite_residue {N q h : ℕ} (_hN : 0 < N) (hq : 0 < q)
    {ep y : Fin N} {t : Fin q} {u : ℕ} (hu : u < h)
    (heq : (y.val + t.val * N) / q = (ep.val + u) % N) :
    let w := q * u + (y.val + t.val * N) % q
    w < q * h ∧ (q * ep.val + w) % N = y.val := by
  intro w
  have hrem : (y.val + t.val * N) % q < q := Nat.mod_lt _ hq
  have hw_lt : w < q * h := by
    have : q * (u + 1) ≤ q * h := Nat.mul_le_mul_left q hu
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  refine ⟨hw_lt, ?_⟩
  have hdm_ep : N * ((ep.val + u) / N) + (ep.val + u) % N = ep.val + u :=
    Nat.div_add_mod (ep.val + u) N
  have hdm_site : q * ((y.val + t.val * N) / q) + (y.val + t.val * N) % q = y.val + t.val * N :=
    Nat.div_add_mod (y.val + t.val * N) q
  have hsum : q * ep.val + w = y.val + (q * ((ep.val + u) / N) + t.val) * N := by
    dsimp only [w]
    nlinarith
  rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]

private lemma coversSite_imp_mem_projWindow {N q h : ℕ} (hN : 0 < N) (hq : 0 < q)
    {ep y : Fin N} {t : Fin q} (hc : coversSite h ep y t) :
    y ∈ projWindow hN q h ep := by
  rcases hc with ⟨u, hu, heq⟩
  rcases coversSite_residue hN hq hu heq with ⟨hw_lt, hmod⟩
  exact Finset.mem_image.mpr ⟨q * u + (y.val + t.val * N) % q,
    Finset.mem_range.mpr hw_lt, Fin.ext hmod⟩

private lemma coversSite_unique {N q h : ℕ} (hN : 0 < N) (hq : 0 < q) (hqh : q * h ≤ N)
    (ep y : Fin N) {t₁ t₂ : Fin q}
    (hc₁ : coversSite h ep y t₁) (hc₂ : coversSite h ep y t₂) :
    t₁ = t₂ := by
  rcases hc₁ with ⟨u₁, hu₁, heq₁⟩
  rcases hc₂ with ⟨u₂, hu₂, heq₂⟩
  rcases coversSite_residue hN hq hu₁ heq₁ with ⟨hw₁_lt, hmod₁⟩
  rcases coversSite_residue hN hq hu₂ heq₂ with ⟨hw₂_lt, hmod₂⟩
  set w₁ := q * u₁ + (y.val + t₁.val * N) % q
  set w₂ := q * u₂ + (y.val + t₂.val * N) % q
  have hmodEq : ((q * ep.val) % N + w₁) % N = ((q * ep.val) % N + w₂) % N := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod, hmod₁, hmod₂]
  have hwEq : w₁ = w₂ :=
    mod_offset_inj ⟨(q * ep.val) % N, Nat.mod_lt _ hN⟩
      (lt_of_lt_of_le hw₁_lt hqh) (lt_of_lt_of_le hw₂_lt hqh) hmodEq
  have hrem₁ : (y.val + t₁.val * N) % q < q := Nat.mod_lt _ hq
  have hrem₂ : (y.val + t₂.val * N) % q < q := Nat.mod_lt _ hq
  have huEq : u₁ = u₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q * (u₁ + 1) ≤ q * u₂ := Nat.mul_le_mul_left q hlt
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · have : q * (u₂ + 1) ≤ q * u₁ := Nat.mul_le_mul_left q hgt
      rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hcEq : (y.val + t₁.val * N) % q = (y.val + t₂.val * N) % q := by
    dsimp only [w₁, w₂] at hwEq
    rw [huEq] at hwEq
    omega
  have hdivEq : (y.val + t₁.val * N) / q = (y.val + t₂.val * N) / q := by
    rw [heq₁, heq₂, huEq]
  have hsite₁ := Nat.div_add_mod (y.val + t₁.val * N) q
  have hsite₂ := Nat.div_add_mod (y.val + t₂.val * N) q
  have htot : y.val + t₁.val * N = y.val + t₂.val * N := by
    rw [← hsite₁, ← hsite₂, hdivEq, hcEq]
  have htval : t₁.val = t₂.val := by nlinarith
  exact Fin.ext htval

/-- Each question touches at most `q * h + E` projected residues modulo `N`. -/
lemma card_queryProjResidues_le {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α)
    (p q h : ℕ) (i : Fin (N - 1)) :
    (queryProjResidues hN α q h i).card ≤ q * h + maxApproxError N α hα p q := by
  set s := testStartRank N α i
  set e := testEndRank N α i
  set d := testCellCount N α hα i
  set E := maxApproxError N α hα p q
  have he_mod : e.val = (s.val + d) % N := testEndRank_val_eq_add_testCellCount_mod N hα0 hα1 hα i
  have hdm : N * ((s.val + d) / N) + e.val = s.val + d := by
    rw [he_mod]; exact Nat.div_add_mod (s.val + d) N
  set Q := (s.val + d) / N
  set δ : ℤ := (q : ℤ) * (d : ℤ) - (p : ℤ) * (N : ℤ)
  have hδ_le : δ.natAbs ≤ E :=
    Finset.le_sup (f := fun i : Fin (N - 1) =>
      Int.natAbs ((q : ℤ) * (testCellCount N α hα i : ℤ) - (p : ℤ) * (N : ℤ))) (Finset.mem_univ i)
  have hrel : (q : ℤ) * (e.val : ℤ) =
      (q : ℤ) * (s.val : ℤ) + δ + ((p : ℤ) - (q : ℤ) * (Q : ℤ)) * (N : ℤ) := by
    have hdmZ : (N : ℤ) * (Q : ℤ) + (e.val : ℤ) = (s.val : ℤ) + (d : ℤ) := by exact_mod_cast hdm
    dsimp only [δ]
    linear_combination (q : ℤ) * hdmZ
  rcases le_or_gt (0 : ℤ) δ with hδ0 | hδneg
  · set e_nat : ℕ := δ.natAbs
    have he_int : (e_nat : ℤ) = δ := by omega
    have hsub : queryProjResidues hN α q h i ⊆
        (Finset.range (q * h + E)).image (fun t => ⟨(q * s.val + t) % N, Nat.mod_lt _ hN⟩) := by
      intro y hy
      unfold queryProjResidues at hy
      rcases Finset.mem_union.mp hy with hs_mem | he_mem
      · rcases Finset.mem_image.mp hs_mem with ⟨w, hw, rfl⟩
        rw [Finset.mem_range] at hw
        exact Finset.mem_image.mpr ⟨w, Finset.mem_range.mpr (by omega), rfl⟩
      · rcases Finset.mem_image.mp he_mem with ⟨w, hw, rfl⟩
        rw [Finset.mem_range] at hw
        refine Finset.mem_image.mpr ⟨w + e_nat, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
        symm
        apply nat_mod_eq_of_int_sub_mul hN (K := (p : ℤ) - (q : ℤ) * (Q : ℤ))
        push_cast
        linarith
    calc (queryProjResidues hN α q h i).card
        ≤ ((Finset.range (q * h + E)).image
            (fun t => (⟨(q * s.val + t) % N, Nat.mod_lt _ hN⟩ : Fin N))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (q * h + E)).card := Finset.card_image_le
      _ = q * h + E := Finset.card_range _
  · set e_nat : ℕ := δ.natAbs
    have he_int : (e_nat : ℤ) = -δ := by omega
    have hsub : queryProjResidues hN α q h i ⊆
        (Finset.range (q * h + E)).image (fun t => ⟨(q * e.val + t) % N, Nat.mod_lt _ hN⟩) := by
      intro y hy
      unfold queryProjResidues at hy
      rcases Finset.mem_union.mp hy with hs_mem | he_mem
      · rcases Finset.mem_image.mp hs_mem with ⟨w, hw, rfl⟩
        rw [Finset.mem_range] at hw
        refine Finset.mem_image.mpr ⟨w + e_nat, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
        symm
        apply nat_mod_eq_of_int_sub_mul hN (K := (q : ℤ) * (Q : ℤ) - (p : ℤ))
        push_cast
        linarith
      · rcases Finset.mem_image.mp he_mem with ⟨w, hw, rfl⟩
        rw [Finset.mem_range] at hw
        exact Finset.mem_image.mpr ⟨w, Finset.mem_range.mpr (by omega), rfl⟩
    calc (queryProjResidues hN α q h i).card
        ≤ ((Finset.range (q * h + E)).image
            (fun t => (⟨(q * e.val + t) % N, Nat.mod_lt _ hN⟩ : Fin N))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (q * h + E)).card := Finset.card_image_le
      _ = q * h + E := Finset.card_range _

/-- Equation (7): Projected incidence lower bound `N * ⌈q / 2⌉ ≤ b * (q * h + E)`
whenever `q * h ≤ N` and the endpoints of `qs` cover every rank within `< h`. -/
theorem projected_covering_lower_bound {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α)
    {p q b h : ℕ} (hq : 0 < q) (hqh : q * h ≤ N)
    (qs : Fin b → Fin (N - 1))
    (hcov : EndpointsCoverWithin (batchEndpoints N α qs) h) :
    N * ((q + 1) / 2) ≤ b * (q * h + maxApproxError N α hα p q) := by
  classical
  have hhits : ∀ y : Fin N,
      (q + 1) / 2 ≤ (Finset.univ.filter (fun j : Fin b =>
        y ∈ queryProjResidues hN α q h (qs j))).card := by
    intro y
    let H := Finset.univ.filter (fun j : Fin b => y ∈ queryProjResidues hN α q h (qs j))
    let covBy : Fin b → Finset (Fin q) := fun j =>
      Finset.univ.filter (fun t : Fin q =>
        coversSite h (testStartRank N α (qs j)) y t ∨
        coversSite h (testEndRank N α (qs j)) y t)
    have hcovBy_le : ∀ j : Fin b, (covBy j).card ≤ 2 := by
      intro j
      let S₁ := Finset.univ.filter (fun t : Fin q => coversSite h (testStartRank N α (qs j)) y t)
      let S₂ := Finset.univ.filter (fun t : Fin q => coversSite h (testEndRank N α (qs j)) y t)
      have hunion : covBy j ⊆ S₁ ∪ S₂ := by
        intro t ht
        simp only [covBy, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at ht ⊢
        exact ht
      have h1 : S₁.card ≤ 1 := card_le_one_of_forall_eq (fun t₁ ht₁ t₂ ht₂ =>
        coversSite_unique hN hq hqh _ y (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2)
      have h2 : S₂.card ≤ 1 := card_le_one_of_forall_eq (fun t₁ ht₁ t₂ ht₂ =>
        coversSite_unique hN hq hqh _ y (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2)
      calc (covBy j).card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hunion
        _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
        _ ≤ 2 := by omega
    have hsub : (Finset.univ : Finset (Fin q)) ⊆ H.biUnion covBy := by
      intro t _
      let x : Fin N := ⟨(y.val + t.val * N) / q, site_div_lt hq y t⟩
      rcases hcov x with ⟨ep, hep, u, hu, hxeq⟩
      unfold batchEndpoints at hep
      rcases Finset.mem_union.mp hep with hs | he
      · rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩
        have hcs : coversSite h (testStartRank N α (qs j)) y t := ⟨u, hu, hxeq⟩
        have hyin : y ∈ queryProjResidues hN α q h (qs j) :=
          Finset.mem_union_left _ (coversSite_imp_mem_projWindow hN hq hcs)
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyin⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, Or.inl hcs⟩⟩
      · rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
        have hcs : coversSite h (testEndRank N α (qs j)) y t := ⟨u, hu, hxeq⟩
        have hyin : y ∈ queryProjResidues hN α q h (qs j) :=
          Finset.mem_union_right _ (coversSite_imp_mem_projWindow hN hq hcs)
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyin⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, Or.inr hcs⟩⟩
    have hq_le : q ≤ H.card * 2 := by
      calc q = (Finset.univ : Finset (Fin q)).card := by rw [Finset.card_univ, Fintype.card_fin]
        _ ≤ (H.biUnion covBy).card := Finset.card_le_card hsub
        _ ≤ ∑ j ∈ H, (covBy j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ H, 2 := Finset.sum_le_sum (fun j _ => hcovBy_le j)
        _ = H.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    change (q + 1) / 2 ≤ H.card
    omega
  calc N * ((q + 1) / 2)
      = ∑ _y : Fin N, ((q + 1) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ y : Fin N, (Finset.univ.filter (fun j : Fin b =>
          y ∈ queryProjResidues hN α q h (qs j))).card :=
          Finset.sum_le_sum (fun y _ => hhits y)
    _ = ∑ y : Fin N, ∑ j : Fin b,
          (if y ∈ queryProjResidues hN α q h (qs j) then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl (fun y _ => card_filter_eq_sum_ite _ _)
    _ = ∑ j : Fin b, ∑ y : Fin N,
          (if y ∈ queryProjResidues hN α q h (qs j) then (1 : ℕ) else 0) :=
          Finset.sum_comm
    _ = ∑ j : Fin b, (queryProjResidues hN α q h (qs j)).card := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← card_filter_eq_sum_ite]
          congr 1
          ext y
          simp
    _ ≤ ∑ _j : Fin b, (q * h + maxApproxError N α hα p q) :=
          Finset.sum_le_sum (fun j _ => card_queryProjResidues_le hN hα0 hα1 hα p q h (qs j))
    _ = b * (q * h + maxApproxError N α hα p q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ## Section 4: Combined Finite Lower Bounds on `D_r(N, α)` and Error Estimate -/

/-- Optimal first-batch decomposition for `D_{u+1}(N, α)` yielding Equations (6) and (7). -/
theorem rotationCost_optimal_bounds {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α) (u : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ rotationCost (u + 1) N α ∧
      let s := rotationCost (u + 1) N α - b
      let h := BatchCapacity.capacity u s
      (h ≤ ⌊(N : ℝ) * α⌋₊ → N ≤ 2 * b * h) ∧
      (∀ p q : ℕ, 0 < q → h ≤ ⌊(N : ℝ) * α⌋₊ → q * h ≤ N →
        N * ((q + 1) / 2) ≤ b * (q * h + maxApproxError N α hα p q)) := by
  have hNpos : 0 < N := by omega
  have hα1 : α < 1 := by linarith
  rcases exists_optimal_rank_strategy hNpos hα0 hα1 hα (Nat.succ_pos u) with ⟨t, ht⟩
  rcases exists_nonempty_first_batch hN t ht with ⟨b, qs, next, hb1, hbd, hbatch⟩
  refine ⟨b, hb1, hbd, ?_, ?_⟩
  · intro hh
    exact basic_covering_lower_bound hNpos α qs
      (first_batch_endpoints_cover hN hα0 hαhalf hα hbatch hbd hh)
  · intro p q hq hh hqh
    exact projected_covering_lower_bound hNpos hα0 hα1 hα hq hqh qs
      (first_batch_endpoints_cover hN hα0 hαhalf hα hbatch hbd hh)

/-- Rational discrepancy bound `E / q ≤ N * |α - p / q| + 1` from `RotationRanks`. -/
theorem maxApproxError_div_le {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    (maxApproxError N α hα p q : ℝ) / (q : ℝ) ≤
      (N : ℝ) * |α - (p : ℝ) / (q : ℝ)| + 1 := by
  have hne : (Finset.univ : Finset (Fin (N - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rcases exists_mem_eq_sup_nat Finset.univ hne (fun i : Fin (N - 1) =>
      Int.natAbs ((q : ℤ) * (testCellCount N α hα i : ℤ) - (p : ℤ) * (N : ℤ))) with
    ⟨i₀, _, hi₀⟩
  change ((Finset.univ.sup (fun i : Fin (N - 1) =>
      Int.natAbs ((q : ℤ) * (testCellCount N α hα i : ℤ) - (p : ℤ) * (N : ℤ))) : ℕ) : ℝ) /
      (q : ℝ) ≤ _
  rw [hi₀]
  set z : ℤ := (q : ℤ) * (testCellCount N α hα i₀ : ℤ) - (p : ℤ) * (N : ℤ)
  have hcast : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
    rcases le_total (0 : ℤ) z with hz | hz
    · have h1 : (z.natAbs : ℤ) = z := by omega
      have h1R : ((z.natAbs : ℕ) : ℝ) = (z : ℝ) := by rw [← Int.cast_natCast, h1]
      have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      rw [h1R, abs_of_nonneg hzR]
    · have h1 : (z.natAbs : ℤ) = -z := by omega
      have h1R : ((z.natAbs : ℕ) : ℝ) = -(z : ℝ) := by rw [← Int.cast_natCast, h1, Int.cast_neg]
      have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz
      rw [h1R, abs_of_nonpos hzR]
  rw [hcast]
  have hzR : (z : ℝ) = (q : ℝ) * (testCellCount N α hα i₀ : ℝ) - ((p : ℤ) : ℝ) * (N : ℝ) := by
    dsimp only [z]; push_cast; ring
  rw [hzR]
  simpa using testCellCount_approx_error N hα0 hα1 hα i₀ (p : ℤ) hq

end RotationProjectedBounds

end

end Papers.circle_search
