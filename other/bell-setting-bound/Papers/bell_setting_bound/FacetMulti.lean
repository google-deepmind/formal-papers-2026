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

public import Papers.bell_setting_bound.FacetCore

/-!
# Multi-Setting Facet Construction (`X ≥ 3`, `A ≥ 2`) — Proposition 6

Complete, self-contained construction of the `X ≥ 3` coordinate-line plus singleton
partition on `SettingMulti X A hX hA = Fin X ⊕ UncoveredSing X A hX hA` of cardinality
`X + (A ^ X - X * A) = settingBound X A`, proving pairwise disjointness, `0 ∈ UncoveredSing`,
and conditions **(A0)**, **(A1)**, and **(A2)** uniformly for all `X ≥ 3, A ≥ 2`.
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators

/-- Cyclic predecessor `(i - 1) mod X` on `Fin X` for `X ≥ 3`. -/
def predFin {X : ℕ} (hX : 3 ≤ X) (i : Fin X) : Fin X :=
  ⟨(i.val + X - 1) % X, Nat.mod_lt _ (by omega)⟩

lemma predFin_val_zero {X : ℕ} (hX : 3 ≤ X) :
    (predFin hX ⟨0, by omega⟩).val = X - 1 := by
  simp only [predFin, zero_add]
  exact Nat.mod_eq_of_lt (by omega)

lemma predFin_val_pos {X : ℕ} (hX : 3 ≤ X) {i : Fin X} (hi : 0 < i.val) :
    (predFin hX i).val = i.val - 1 := by
  simp only [predFin]
  have h1 : i.val + X - 1 = (i.val - 1) + X := by omega
  rw [h1, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

lemma predFin_ne_self {X : ℕ} (hX : 3 ≤ X) (i : Fin X) : predFin hX i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hi : i.val = 0
  · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [h0, predFin_val_zero hX] at hv
    simp at hv
    omega
  · rw [predFin_val_pos hX (by omega)] at hv
    omega

lemma predFin_injective {X : ℕ} (hX : 3 ≤ X) : Function.Injective (predFin hX) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (by omega)
  · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [h0, predFin_val_zero hX, predFin_val_pos hX (by omega)] at hv
    omega
  · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [h0, predFin_val_pos hX (by omega), predFin_val_zero hX] at hv
    omega
  · rw [predFin_val_pos hX (by omega), predFin_val_pos hX (by omega)] at hv
    exact Fin.ext (by omega)

lemma predFin_predFin_ne_self {X : ℕ} (hX : 3 ≤ X) (i : Fin X) :
    predFin hX (predFin hX i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    have h1 : predFin hX ⟨0, by omega⟩ = ⟨X - 1, by omega⟩ := Fin.ext (predFin_val_zero hX)
    rw [hi, h1, predFin_val_pos hX (i := ⟨X - 1, by omega⟩) (by dsimp; omega)] at hv
    simp at hv
    omega
  · by_cases h1 : i.val = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
      have hp : predFin hX ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [predFin_val_pos hX (by omega)]; simp
      rw [hi, hp, predFin_val_zero hX] at hv
      simp at hv
      omega
    · have hp : (predFin hX i).val = i.val - 1 := predFin_val_pos hX (by omega)
      rw [predFin_val_pos hX (by omega), hp] at hv
      omega

/-- Coordinate line `L_i`: `α(pred i) = 1` and `α(j) = 0` for all `j ∉ {i, pred i}`. -/
def inLine {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) (i : Fin X) (α : Fin X → Fin A) : Prop :=
  α (predFin hX i) = ⟨1, by omega⟩ ∧
    ∀ j : Fin X, j ≠ i → j ≠ predFin hX i → α j = ⟨0, by omega⟩

instance {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) (i : Fin X) (α : Fin X → Fin A) :
    Decidable (inLine hX hA i α) := by
  unfold inLine; infer_instance

/-- Explicit parameterization of the `A` points on coordinate line `L_i`. -/
def linePoint {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) (i : Fin X) (a : Fin A) : Fin X → Fin A :=
  fun j =>
    if j = i then a
    else if j = predFin hX i then ⟨1, by omega⟩
    else ⟨0, by omega⟩

lemma linePoint_mem_inLine {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) (i : Fin X) (a : Fin A) :
    inLine hX hA i (linePoint hX hA i a) := by
  refine ⟨?_, fun j hji hjp => ?_⟩
  · simp [linePoint, predFin_ne_self hX i]
  · simp [linePoint, hji, hjp]

lemma inLine_iff_exists_linePoint {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (i : Fin X) (α : Fin X → Fin A) :
    inLine hX hA i α ↔ ∃ a : Fin A, α = linePoint hX hA i a := by
  constructor
  · rintro ⟨hpred, hrest⟩
    refine ⟨α i, ?_⟩
    funext j
    simp only [linePoint]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2, hpred]
    · exact hrest j h1 h2
  · rintro ⟨a, rfl⟩
    exact linePoint_mem_inLine hX hA i a

lemma inLine_disjoint {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    {i k : Fin X} (hik : i ≠ k) {α : Fin X → Fin A}
    (hi : inLine hX hA i α) (hk : inLine hX hA k α) : False := by
  by_cases hkp : k = predFin hX i
  · -- Coordinate `j = predFin k` differs from `i` and `predFin i` because `X ≥ 3`
    let j := predFin hX k
    have hj_ne_i : j ≠ i := by
      dsimp [j]; rw [hkp]; exact predFin_predFin_ne_self hX i
    have hj_ne_pi : j ≠ predFin hX i := by
      dsimp [j]; rw [hkp]; exact predFin_ne_self hX (predFin hX i)
    have h0 : α j = ⟨0, by omega⟩ := hi.2 j hj_ne_i hj_ne_pi
    have h1 : α j = ⟨1, by omega⟩ := hk.1
    rw [h0] at h1
    exact absurd (congrArg Fin.val h1) (by simp)
  · -- Coordinate `j = predFin i` differs from `k` and `predFin k`
    let j := predFin hX i
    have hj_ne_k : j ≠ k := Ne.symm hkp
    have hj_ne_pk : j ≠ predFin hX k := fun h => hik (predFin_injective hX h)
    have h0 : α j = ⟨0, by omega⟩ := hk.2 j hj_ne_k hj_ne_pk
    have h1 : α j = ⟨1, by omega⟩ := hi.1
    rw [h0] at h1
    exact absurd (congrArg Fin.val h1) (by simp)

/-- Uncovered Alice response strings (forming the singleton cells). -/
abbrev UncoveredSing (X A : ℕ) (hX : 3 ≤ X) (hA : 2 ≤ A) :=
  {α : Fin X → Fin A // ∀ i : Fin X, ¬ inLine hX hA i α}

/-- The all-zero string `0 : Fin X → Fin A` is always an uncovered singleton. -/
def zeroUncovered {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) : UncoveredSing X A hX hA :=
  ⟨fun _ => ⟨0, by omega⟩, fun i hi => by
    have h1 := hi.1
    exact absurd (congrArg Fin.val h1) (by simp)⟩

/-- Structured cell labels for Bob's `K` settings when `X ≥ 3`. -/
abbrev SettingMulti (X A : ℕ) (hX : 3 ≤ X) (hA : 2 ≤ A) :=
  Fin X ⊕ UncoveredSing X A hX hA

lemma card_settingMulti {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :
    Fintype.card (SettingMulti X A hX hA) = settingBound X A := by
  let covered : Finset (Fin X → Fin A) :=
    Finset.univ.biUnion fun i : Fin X =>
      Finset.univ.image (fun a : Fin A => linePoint hX hA i a)
  have hmem_cov : ∀ α : Fin X → Fin A, α ∈ covered ↔ ∃ i : Fin X, inLine hX hA i α := by
    intro α
    simp only [covered, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, a, rfl⟩; exact ⟨i, linePoint_mem_inLine hX hA i a⟩
    · rintro ⟨i, hi⟩
      rcases (inLine_iff_exists_linePoint hX hA i α).mp hi with ⟨a, rfl⟩
      exact ⟨i, a, rfl⟩
  have hcard_cov : covered.card = X * A := by
    rw [Finset.card_biUnion]
    · have hline : ∀ i : Fin X,
          (Finset.univ.image (fun a : Fin A => linePoint hX hA i a)).card = A := by
        intro i
        rw [Finset.card_image_of_injective]
        · simp
        · intro a₁ a₂ h
          have hi := congrFun h i
          simpa [linePoint] using hi
      simp [hline]
    · intro i _ k _ hik
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro α hαi hαk
      rcases Finset.mem_image.mp hαi with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hαk with ⟨a₂, _, hαk'⟩
      have hi := linePoint_mem_inLine hX hA i a₁
      have hk := linePoint_mem_inLine hX hA k a₂
      rw [hαk'] at hk
      exact inLine_disjoint hX hA hik hi hk
  have hcov_le : X * A ≤ A ^ X := by
    have hle := Finset.card_le_univ covered
    rw [hcard_cov, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
    exact hle
  have hcard_uncov : Fintype.card (UncoveredSing X A hX hA) = A ^ X - X * A := by
    have hcomp : (Finset.univ \ covered).card = A ^ X - X * A := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ covered), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hcard_cov]
    rw [← hcomp]
    refine Fintype.card_of_subtype (Finset.univ \ covered) fun α => ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hmem_cov, not_exists]
  simp only [SettingMulti, Fintype.card_sum, Fintype.card_fin, hcard_uncov, settingBound]
  have hXA : X * A = X * (A - 1) + X := by
    have h1 : 1 ≤ A := by omega
    zify [h1]; ring
  omega

/-- Canonical bijection between `SettingMulti X A hX hA` and `Fin (settingBound X A)`. -/
noncomputable def equivMulti {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :
    SettingMulti X A hX hA ≃ Fin (settingBound X A) :=
  Fintype.equivFinOfCardEq (card_settingMulti hX hA)

/-- Fixed coordinate set `J_C ⊆ Fin X` for each cell `C ∈ SettingMulti`. -/
def fixedCoords {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :
    SettingMulti X A hX hA → Finset (Fin X)
  | Sum.inl i => Finset.univ.erase i
  | Sum.inr _ => Finset.univ

/-- Prescribed value `c_{C, j} ∈ Fin A` on coordinate `j` for cell `C`. -/
def cellVal {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :
    SettingMulti X A hX hA → Fin X → Fin A
  | Sum.inl i, j => if j = predFin hX i then ⟨1, by omega⟩ else ⟨0, by omega⟩
  | Sum.inr α, j => α.val j

/-- Cell membership predicate `α ∈ C`. -/
def memCell {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : SettingMulti X A hX hA) (α : Fin X → Fin A) : Prop :=
  ∀ j ∈ fixedCoords hX hA s, α j = cellVal hX hA s j

instance {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : SettingMulti X A hX hA) (α : Fin X → Fin A) : Decidable (memCell hX hA s α) := by
  unfold memCell; infer_instance

lemma memCell_line_iff {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) (i : Fin X) (α : Fin X → Fin A) :
    memCell hX hA (Sum.inl i) α ↔ inLine hX hA i α := by
  simp only [memCell, fixedCoords, cellVal, Finset.mem_erase, Finset.mem_univ, and_true, inLine]
  constructor
  · intro h
    refine ⟨?_, fun j hji hjp => ?_⟩
    · simpa using h (predFin hX i) (predFin_ne_self hX i)
    · simpa [hjp] using h j hji
  · rintro ⟨hpred, hrest⟩ j hji
    split_ifs with hjp
    · rw [hjp, hpred]
    · exact hrest j hji hjp

lemma memCell_sing_iff {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (u : UncoveredSing X A hX hA) (α : Fin X → Fin A) :
    memCell hX hA (Sum.inr u) α ↔ α = u.val := by
  simp only [memCell, fixedCoords, cellVal, Finset.mem_univ, forall_true_left, funext_iff]

/-- Every Alice string `α` belongs to a unique cell `s ∈ SettingMulti`. -/
lemma existsUnique_memCell {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) (α : Fin X → Fin A) :
    ∃! s : SettingMulti X A hX hA, memCell hX hA s α := by
  by_cases hline : ∃ i : Fin X, inLine hX hA i α
  · rcases hline with ⟨i, hi⟩
    refine ⟨Sum.inl i, (memCell_line_iff hX hA i α).mpr hi, ?_⟩
    intro s hs
    cases s with
    | inl k =>
      have hk := (memCell_line_iff hX hA k α).mp hs
      by_contra hne
      exact inLine_disjoint hX hA (fun h => hne (congrArg Sum.inl h.symm)) hi hk
    | inr u =>
      have hα := (memCell_sing_iff hX hA u α).mp hs
      rw [hα] at hi
      exact absurd hi (u.property i)
  · push Not at hline
    let u : UncoveredSing X A hX hA := ⟨α, hline⟩
    refine ⟨Sum.inr u, (memCell_sing_iff hX hA u α).mpr rfl, ?_⟩
    intro s hs
    cases s with
    | inl k =>
      exact absurd ((memCell_line_iff hX hA k α).mp hs) (hline k)
    | inr u' =>
      have hα := (memCell_sing_iff hX hA u' α).mp hs
      exact congrArg Sum.inr (Subtype.ext hα.symm)

/-- Raw Bell coefficient `ℓ_C(α) = ∑_{j ∈ J_C} 1[α(j) ≠ c_{C, j}] - 1`. -/
def ellMultiRaw {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : SettingMulti X A hX hA) (α : Fin X → Fin A) : ℝ :=
  (∑ j ∈ fixedCoords hX hA s, if α j ≠ cellVal hX hA s j then (1 : ℝ) else 0) - 1

/-- Auxiliary definition `cMultiRaw` in `FacetMulti`. -/
def cMultiRaw {X A : ℕ} [NeZero A] (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : SettingMulti X A hX hA) : ℝ :=
  (∑ j ∈ fixedCoords hX hA s, if (0 : Fin A) ≠ cellVal hX hA s j then (1 : ℝ) else 0) - 1

/-- Auxiliary definition `uMultiRaw` in `FacetMulti`. -/
def uMultiRaw {X A : ℕ} [NeZero A] (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : SettingMulti X A hX hA) (x : Fin X) (a : Fin A) : ℝ :=
  if x ∈ fixedCoords hX hA s then
    (if a ≠ cellVal hX hA s x then (1 : ℝ) else 0) -
    (if (0 : Fin A) ≠ cellVal hX hA s x then (1 : ℝ) else 0)
  else 0

lemma uMultiRaw_zero {X A : ℕ} [NeZero A] (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : SettingMulti X A hX hA) (x : Fin X) :
    uMultiRaw hX hA s x 0 = 0 := by
  simp [uMultiRaw]

lemma ellMultiRaw_eq {X A : ℕ} [NeZero A] (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : SettingMulti X A hX hA) (α : Fin X → Fin A) :
    ellMultiRaw hX hA s α = cMultiRaw hX hA s + ∑ x : Fin X, uMultiRaw hX hA s x (α x) := by
  unfold ellMultiRaw cMultiRaw uMultiRaw
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun x => x ∈ fixedCoords hX hA s)]
  have hfilt : Finset.univ.filter (fun x : Fin X => x ∈ fixedCoords hX hA s) =
      fixedCoords hX hA s := by
    ext x; simp
  rw [hfilt, Finset.sum_sub_distrib]
  ring

lemma min_ellMultiRaw {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : SettingMulti X A hX hA) (α : Fin X → Fin A) :
    min 0 (ellMultiRaw hX hA s α) = if memCell hX hA s α then (-1 : ℝ) else 0 := by
  unfold ellMultiRaw
  by_cases hm : memCell hX hA s α
  · have hzero : (∑ j ∈ fixedCoords hX hA s,
        if α j ≠ cellVal hX hA s j then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [hm j hj]
    rw [hzero, ite_eq_left hm, zero_sub]
    exact min_eq_right (by norm_num)
  · rw [ite_eq_right hm]
    unfold memCell at hm
    push Not at hm
    rcases hm with ⟨j₀, hj₀, hne⟩
    have hge1 : (1 : ℝ) ≤ ∑ j ∈ fixedCoords hX hA s,
        if α j ≠ cellVal hX hA s j then (1 : ℝ) else 0 := by
      calc
        (1 : ℝ) = if α j₀ ≠ cellVal hX hA s j₀ then (1 : ℝ) else 0 := (ite_eq_left hne).symm
        _ ≤ ∑ j ∈ fixedCoords hX hA s,
            if α j ≠ cellVal hX hA s j then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun j => if α j ≠ cellVal hX hA s j then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> norm_num) hj₀
    exact min_eq_left (by linarith)

/-- Every cell `s` contains an explicit witness string `cellWitness s`. -/
def cellWitness {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :
    SettingMulti X A hX hA → (Fin X → Fin A)
  | Sum.inl i => linePoint hX hA i ⟨0, by omega⟩
  | Sum.inr u => u.val

lemma cellWitness_mem {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) (s : SettingMulti X A hX hA) :
    memCell hX hA s (cellWitness hX hA s) := by
  cases s with
  | inl i => exact (memCell_line_iff hX hA i _).mpr (linePoint_mem_inLine hX hA i _)
  | inr u => exact (memCell_sing_iff hX hA u _).mpr rfl

/-- Complete self-contained construction of Proposition 6 (`X ≥ 3, A ≥ 2`). -/
noncomputable def facetFamilyMulti (X A : ℕ) [NeZero X] [NeZero A]
    (hX : 3 ≤ X) (hA : 2 ≤ A) [NeZero (settingBound X A)] :
    FacetFamily X A (settingBound X A) := by
  let e := equivMulti hX hA
  refine
    { ell := fun y α => ellMultiRaw hX hA (e.symm y) α
      c := fun y => cMultiRaw hX hA (e.symm y)
      u := fun y x a => uMultiRaw hX hA (e.symm y) x a
      u_zero := fun y x => uMultiRaw_zero hX hA (e.symm y) x
      ell_eq := fun y α => ellMultiRaw_eq hX hA (e.symm y) α
      g₀ := 1
      gx := fun _ _ => 0
      gx_zero := fun _ => rfl
      g_eq := ?_
      exists_neg := ?_
      prop_i := ?_
      prop_ii := ?_ }
  · -- g_eq: - ∑ C, (- 1[α ∈ C]) = 1
    intro α
    rw [Equiv.sum_comp e.symm (fun s => min 0 (ellMultiRaw hX hA s α))]
    simp_rw [min_ellMultiRaw]
    rcases existsUnique_memCell hX hA α with ⟨s₀, hs₀, huniq⟩
    rw [Finset.sum_eq_single s₀]
    · simp [hs₀]
    · intro s _ hs
      have hnot : ¬ memCell hX hA s α := fun hm => hs (huniq s hm)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- exists_neg
    intro y
    refine ⟨cellWitness hX hA (e.symm y), ?_⟩
    have hm := cellWitness_mem hX hA (e.symm y)
    have hzero : (∑ j ∈ fixedCoords hX hA (e.symm y),
        if cellWitness hX hA (e.symm y) j ≠ cellVal hX hA (e.symm y) j then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [hm j hj]
    unfold ellMultiRaw
    rw [hzero]; norm_num
  · -- prop_i (Section 7.3 self-contained proof)
    intro y h hh htie
    set s := e.symm y
    rcases hh with ⟨h₀, ux, hux⟩
    -- Re-center `h` at `cellVal s j` for fixed coordinates and `0` for any free coordinate
    let ref : Fin X → Fin A := fun k =>
      if k ∈ fixedCoords hX hA s then cellVal hX hA s k else 0
    let th₀ : ℝ := h₀ + ∑ k : Fin X, ux k (ref k)
    let tu : Fin X → Fin A → ℝ := fun k a => ux k a - ux k (ref k)
    have htu_ref : ∀ k, tu k (ref k) = 0 := fun k => sub_self _
    have hh_eq : ∀ α, h α = th₀ + ∑ k : Fin X, tu k (α k) := fun α => by
      rw [hux α]; simp only [th₀, tu, Finset.sum_sub_distrib]; ring
    -- Step A: any free coordinate `i ∉ fixedCoords s` has `tu i a = 0` for all `a`
    have hfree : ∀ i : Fin X, i ∉ fixedCoords hX hA s → ∀ a : Fin A, tu i a = 0 := by
      intro i hi a
      -- Only line cells have a free coordinate, namely `s = Sum.inl i`
      have hs_eq : s = Sum.inl i := by
        cases hs : s with
        | inl i' =>
          rw [hs] at hi
          simp only [fixedCoords, Finset.mem_erase, Finset.mem_univ, and_true, not_ne_iff] at hi
          rw [hi]
        | inr u =>
          rw [hs] at hi
          simp [fixedCoords] at hi
      let j₀ : Fin X := predFin hX i
      have hj₀_mem : j₀ ∈ fixedCoords hX hA s := by
        rw [hs_eq]; simp [fixedCoords, j₀, predFin_ne_self hX i]
      have h0_ne : (0 : Fin A) ≠ cellVal hX hA s j₀ := by
        rw [hs_eq]; simp only [cellVal, j₀, ↓reduceIte]
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      let mkTie : Fin A → (Fin X → Fin A) := fun v k =>
        if k = i then v else if k = j₀ then 0 else ref k
      have hmkTie : ∀ v : Fin A, ellMultiRaw hX hA s (mkTie v) = 0 := by
        intro v
        unfold ellMultiRaw
        rw [Finset.sum_eq_single j₀]
        · have hj₀_ne_i : j₀ ≠ i := predFin_ne_self hX i
          simp [mkTie, hj₀_ne_i, h0_ne]
        · intro j hj hjj₀
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [mkTie, hji, hjj₀, ref, hj]
        · intro h; exact absurd hj₀_mem h
      have hv_a : h (mkTie a) = 0 := htie (mkTie a) (hmkTie a)
      have hv_0 : h (mkTie 0) = 0 := htie (mkTie 0) (hmkTie 0)
      rw [hh_eq] at hv_a hv_0
      have hdiff : (∑ k : Fin X, tu k (mkTie a k)) - (∑ k : Fin X, tu k (mkTie 0 k)) = tu i a := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · have href_i : ref i = 0 := by simp [ref, hi]
          simp only [mkTie, ↓reduceIte]
          rw [← href_i, htu_ref i, sub_zero]
        · intro k _ hki; simp [mkTie, hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    -- Step B: for any fixed coordinate `j ∈ fixedCoords s` and `a ≠ cellVal s j`, `tu j a = -th₀`
    have hfixed : ∀ j ∈ fixedCoords hX hA s, ∀ a : Fin A,
        tu j a = -th₀ * (if a ≠ cellVal hX hA s j then (1 : ℝ) else 0) := by
      intro j hj a
      by_cases ha : a = cellVal hX hA s j
      · have href_j : ref j = cellVal hX hA s j := by simp [ref, hj]
        rw [ha, ← href_j, htu_ref j]; simp
      · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
        let α : Fin X → Fin A := Function.update ref j a
        have hell : ellMultiRaw hX hA s α = 0 := by
          unfold ellMultiRaw
          rw [Finset.sum_eq_single j]
          · simp [α, ha]
          · intro j' hj' hjj'
            simp [α, Function.update_of_ne hjj', ref, hj']
          · intro h; exact absurd hj h
        have hval := htie α hell
        rw [hh_eq] at hval
        have hsum : (∑ k : Fin X, tu k (α k)) = tu j a := by
          rw [Finset.sum_eq_single j]
          · simp [α]
          · intro k _ hkj
            simp [α, Function.update_of_ne hkj, htu_ref k]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum] at hval
        linarith
    refine ⟨-th₀, fun α => ?_⟩
    rw [hh_eq α]
    have hsplit : (∑ k : Fin X, tu k (α k)) =
        ∑ j ∈ fixedCoords hX hA s, tu j (α j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hfree k hk (α k)
    rw [hsplit]
    have hsum_fixed : (∑ j ∈ fixedCoords hX hA s, tu j (α j)) =
        -th₀ * ∑ j ∈ fixedCoords hX hA s, if α j ≠ cellVal hX hA s j then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => hfixed j hj (α j)
    rw [hsum_fixed]
    unfold ellMultiRaw
    ring
  · -- prop_ii (Section 7.4 self-contained proof)
    intro lam hadd
    rcases hadd with ⟨f₀, vx, hvx⟩
    dsimp only at hvx
    -- Define `f(α) = - ∑ y, lam y * min 0 (ℓ_y α) = lam (cell of α)`
    have hf_cell : ∀ s : SettingMulti X A hX hA, ∀ α,
        memCell hX hA s α →
        f₀ + ∑ k : Fin X, vx k (α k) = - lam (e s) := by
      intro s α hα
      rw [← hvx α, ← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply, min_ellMultiRaw]
      rcases existsUnique_memCell hX hA α with ⟨s₀, hs₀, huniq⟩
      have hss0 : s = s₀ := huniq s hα
      subst hss0
      rw [Finset.sum_eq_single s]
      · simp [hs₀]
      · intro s' _ hs'
        have hnot : ¬ memCell hX hA s' α := fun hm => hs' (huniq s' hm)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Each single-coordinate term `vx i` is constant along coordinate line `L_i`
    have hvx_const : ∀ i : Fin X, ∀ a : Fin A, vx i a = vx i 0 := by
      intro i a
      have h1 := hf_cell (Sum.inl i) (linePoint hX hA i a)
        ((memCell_line_iff hX hA i _).mpr (linePoint_mem_inLine hX hA i a))
      have h0 := hf_cell (Sum.inl i) (linePoint hX hA i 0)
        ((memCell_line_iff hX hA i _).mpr (linePoint_mem_inLine hX hA i 0))
      have hdiff :
          (∑ k : Fin X, vx k (linePoint hX hA i a k)) -
          (∑ k : Fin X, vx k (linePoint hX hA i 0 k)) = vx i a - vx i 0 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [linePoint]
        · intro k _ hki; simp [linePoint, hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    -- Hence `- lam (e s) = f₀ + ∑ k, vx k 0` is independent of `s`
    have hconst : ∀ y : Fin (settingBound X A), -lam y = f₀ + ∑ k : Fin X, vx k 0 := by
      intro y
      have h := hf_cell (e.symm y) (cellWitness hX hA (e.symm y)) (cellWitness_mem hX hA (e.symm y))
      rw [e.apply_symm_apply] at h
      have hsum : (∑ k : Fin X, vx k (cellWitness hX hA (e.symm y) k)) = ∑ k : Fin X, vx k 0 :=
        Finset.sum_congr rfl fun k _ => hvx_const k _
      rw [hsum] at h
      exact h.symm
    intro y₁ y₂
    have h1 := hconst y₁
    have h2 := hconst y₂
    linarith

end SharpBell

end

end Papers.bell_setting_bound
