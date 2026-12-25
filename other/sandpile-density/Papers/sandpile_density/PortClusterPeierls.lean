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

public import Papers.sandpile_density.PortClusterTriples
public import Papers.sandpile_density.PortClusterPlaquettes

/-!
# Spanning-walk Peierls counting and geometric tail bounds
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Filter Topology Finset MeasureTheory Asymptotics

/-!
## Part 5: Spanning-walk Peierls counting, geometric tail, and connected triple bound
-/

section PeierlsCounting

/-- A nonempty walk of vertices in an arbitrary graph `adj`. -/
inductive Walk {α : Type*} (adj : α → α → Prop) : List α → Prop
  | single (a : α) : Walk adj [a]
  | cons {a b : α} {l : List α} (h : adj a b) (hw : Walk adj (b :: l)) :
      Walk adj (a :: b :: l)

/-- Reachability inside `S` in exactly `n` steps, snoc-indexed for shortest-path induction. -/
inductive ReachInLen {α : Type*} (adj : α → α → Prop) (S : Finset α) : ℕ → α → α → Prop
  | zero {a : α} (ha : a ∈ S) : ReachInLen adj S 0 a a
  | snoc {n : ℕ} {a b c : α} (hab : ReachInLen adj S n a b) (hbc : adj b c) (hc : c ∈ S) :
      ReachInLen adj S (n + 1) a c

lemma reachInLen_of_reflTransGen {α : Type*} {adj : α → α → Prop} {S : Finset α}
    {r x : α} (hr : r ∈ S)
    (h : Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ adj u v) r x) :
    ∃ n, ReachInLen adj S n r x := by
  induction h with
  | refl => exact ⟨0, ReachInLen.zero hr⟩
  | tail _ huv ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, ReachInLen.snoc hn huv.2.2 huv.2.1⟩

private lemma list_split_of_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ s t : List α, l = s ++ a :: t := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact ⟨[], xs, rfl⟩
    · rcases ih hm with ⟨s, t, rfl⟩
      exact ⟨x :: s, t, rfl⟩

private lemma walk_insert_detour {α : Type*} {adj : α → α → Prop} {p v : α}
    (hpv : adj p v) (hvp : adj v p) :
    ∀ (s t : List α), Walk adj (s ++ p :: t) → Walk adj (s ++ p :: v :: p :: t) := by
  intro s
  induction s with
  | nil =>
    intro t hw
    exact Walk.cons hpv (Walk.cons hvp hw)
  | cons x xs ih =>
    intro t hw
    cases xs with
    | nil =>
      cases hw with
      | cons hxp hpt => exact Walk.cons hxp (Walk.cons hpv (Walk.cons hvp hpt))
    | cons y ys =>
      cases hw with
      | cons hxy hrest => exact Walk.cons hxy (ih t hrest)

/-- Every finite connected subset `S` of size `k ≥ 1` rooted at `r ∈ S` is covered by a walk
of length `2k - 1` (i.e. `2k - 2` steps) starting at `r`. -/
theorem exists_spanning_walk {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    (hsym : ∀ a b, adj a b → adj b a) :
    ∀ (k : ℕ) (S : Finset α) (r : α), S.card = k → r ∈ S →
      (∀ x ∈ S, ∃ n, ReachInLen adj S n r x) →
      ∃ w : List α, Walk adj w ∧ w.head? = some r ∧
        w.length = 2 * k - 1 ∧ w.toFinset = S := by
  intro k
  induction k with
  | zero =>
    intro S r hcard hr _
    have := Finset.card_pos.mpr ⟨r, hr⟩
    omega
  | succ m ih =>
    intro S r hcard hr hconn
    cases m with
    | zero =>
      have hSr : S = {r} := by
        rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
        have : r = a := Finset.mem_singleton.mp hr
        rw [this]
      refine ⟨[r], Walk.single r, rfl, rfl, ?_⟩
      simp [hSr]
    | succ m' =>
      classical
      let dist : α → ℕ := fun x => if hx : x ∈ S then Nat.find (hconn x hx) else 0
      have hdist_spec : ∀ x ∈ S, ReachInLen adj S (dist x) r x := by
        intro x hx
        simp only [dist, hx, ↓reduceDIte]
        exact Nat.find_spec (hconn x hx)
      have hdist_le : ∀ x ∈ S, ∀ n, ReachInLen adj S n r x → dist x ≤ n := by
        intro x hx n hn
        simp only [dist, hx, ↓reduceDIte]
        exact Nat.find_min' (hconn x hx) hn
      rcases S.exists_max_image dist ⟨r, hr⟩ with ⟨v, hvS, hvMax⟩
      have hdist_pos : 0 < dist v := by
        have herase : (S.erase r).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hr, hcard]
          omega
        rcases herase with ⟨u, hu⟩
        have huS : u ∈ S := Finset.mem_of_mem_erase hu
        have hne : u ≠ r := Finset.ne_of_mem_erase hu
        have hdu : 0 < dist u := by
          by_contra h0
          have hd0 : dist u = 0 := by omega
          have hreach := hdist_spec u huS
          rw [hd0] at hreach
          cases hreach
          exact hne rfl
        exact lt_of_lt_of_le hdu (hvMax u huS)
      have hv_ne_r : v ≠ r := by
        intro heq
        rw [heq] at hdist_pos
        have hr0 : dist r = 0 := Nat.eq_zero_of_le_zero (hdist_le r hr 0 (ReachInLen.zero hr))
        omega
      -- Extract a neighbor `p ∈ S.erase v` of `v` from a shortest path to `v`.
      obtain ⟨d0, hd0⟩ : ∃ d0, dist v = d0 + 1 := ⟨dist v - 1, by omega⟩
      have hreach_v : ReachInLen adj S (d0 + 1) r v := hd0 ▸ hdist_spec v hvS
      cases hreach_v with
      | @snoc _ _ p _ hrp hpv _ =>
        have hpS : p ∈ S := by
          cases hrp with
          | zero ha => exact ha
          | snoc _ _ hc => exact hc
        have hp_ne_v : p ≠ v := by
          intro heq
          subst heq
          have hle := hdist_le p hpS d0 hrp
          omega
        have hpS' : p ∈ S.erase v := Finset.mem_erase.mpr ⟨hp_ne_v, hpS⟩
        have hrS' : r ∈ S.erase v := Finset.mem_erase.mpr ⟨hv_ne_r.symm, hr⟩
        -- A shortest path to another vertex never visits a farthest vertex.
        have havoid : ∀ {a : α} {n : ℕ} {x : α},
            ReachInLen adj S n a x → (∀ k, ReachInLen adj S k a v → dist v ≤ k) →
            n ≤ dist v → x ≠ v → ReachInLen adj (S.erase v) n a x := by
          intro a n x hrx
          induction hrx with
          | zero ha =>
            intro _ _ hne
            exact ReachInLen.zero (Finset.mem_erase.mpr ⟨hne, ha⟩)
          | @snoc k a b c hrb hbc hc ihp =>
            intro hmin hle hne
            have hb_ne_v : b ≠ v := by
              intro heq
              have := hmin k (heq ▸ hrb)
              omega
            exact ReachInLen.snoc (ihp hmin (by omega) hb_ne_v) hbc
              (Finset.mem_erase.mpr ⟨hne, hc⟩)
        have hconn' : ∀ x ∈ S.erase v, ∃ n, ReachInLen adj (S.erase v) n r x := by
          intro x hx
          have hxS : x ∈ S := Finset.mem_of_mem_erase hx
          have hxne : x ≠ v := Finset.ne_of_mem_erase hx
          exact ⟨dist x, havoid (hdist_spec x hxS) (hdist_le v hvS) (hvMax x hxS) hxne⟩
        have hcard' : (S.erase v).card = m' + 1 := by
          rw [Finset.card_erase_of_mem hvS, hcard]
          omega
        rcases ih (S.erase v) r hcard' hrS' hconn' with ⟨w', hw', hhead', hlen', hset'⟩
        have hp_mem_w' : p ∈ w' := by
          rw [← List.mem_toFinset, hset']
          exact hpS'
        rcases list_split_of_mem hp_mem_w' with ⟨s, t, rfl⟩
        refine ⟨s ++ p :: v :: p :: t, walk_insert_detour hpv (hsym p v hpv) s t hw', ?_, ?_, ?_⟩
        · cases s <;> simpa using hhead'
        · simp only [List.length_append, List.length_cons] at hlen' ⊢
          omega
        · ext x
          simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
          have hmem' : x ∈ s ∨ x = p ∨ x ∈ t ↔ x ∈ S.erase v := by
            rw [← hset', List.mem_toFinset, List.mem_append, List.mem_cons]
          rw [Finset.mem_erase] at hmem'
          by_cases hxv : x = v
          · subst hxv
            simp [hvS]
          · constructor
            · rintro (hs | rfl | rfl | rfl | ht)
              · exact (hmem'.mp (Or.inl hs)).2
              · exact hpS
              · exact hvS
              · exact hpS
              · exact (hmem'.mp (Or.inr (Or.inr ht))).2
            · intro hxS
              rcases hmem'.mpr ⟨hxv, hxS⟩ with hs | rfl | ht
              · exact Or.inl hs
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inr ht)))

/-- All walks of `L` steps starting at `r` in a finite-neighbor graph `nbrs`. -/
def walksFrom {α : Type*} [DecidableEq α] (nbrs : α → Finset α) (r : α) : ℕ → Finset (List α)
  | 0 => {[r]}
  | L + 1 => (nbrs r).biUnion fun u => (walksFrom nbrs u L).image (fun w => r :: w)

lemma card_walksFrom_le {α : Type*} [DecidableEq α] (nbrs : α → Finset α) {D : ℕ}
    (hD : ∀ a, (nbrs a).card ≤ D) :
    ∀ (L : ℕ) (r : α), (walksFrom nbrs r L).card ≤ D ^ L := by
  intro L
  induction L with
  | zero => intro r; simp [walksFrom]
  | succ L ih =>
    intro r
    unfold walksFrom
    calc
      _ ≤ ∑ u ∈ nbrs r, ((walksFrom nbrs u L).image (fun w => r :: w)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ u ∈ nbrs r, (walksFrom nbrs u L).card :=
        Finset.sum_le_sum fun u _ => Finset.card_image_le
      _ ≤ ∑ _u ∈ nbrs r, D ^ L :=
        Finset.sum_le_sum fun u _ => ih u
      _ = (nbrs r).card * D ^ L := by simp
      _ ≤ D * D ^ L := Nat.mul_le_mul_right (D ^ L) (hD r)
      _ = D ^ (L + 1) := by rw [pow_succ']

lemma mem_walksFrom_of_walk {α : Type*} [DecidableEq α] (nbrs : α → Finset α) :
    ∀ {w : List α} {r : α} {L : ℕ},
      Walk (fun a b => b ∈ nbrs a) w → w.head? = some r → w.length = L + 1 →
      w ∈ walksFrom nbrs r L := by
  intro w r L hw
  induction hw generalizing r L with
  | single a =>
    intro hhead hlen
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [List.length_singleton] at hlen
    have hL : L = 0 := by omega
    subst hL
    simp [walksFrom]
  | @cons a b l hab hbl ih =>
    intro hhead hlen
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases L with
    | zero => simp at hlen
    | succ L' =>
      refine Finset.mem_biUnion.mpr ⟨b, hab, Finset.mem_image.mpr ⟨b :: l, ?_, rfl⟩⟩
      exact ih rfl (by simp only [List.length_cons] at hlen ⊢; omega)

private lemma nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

/-- Geometric tail starting at perimeter b with initial closed-edge exponent h. -/
private theorem peierls_geometric_bound {d b h : ℕ} (hb : 1 ≤ b) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : (36 * ((d - 1 : ℕ) : ℝ) ^ 2) * q ≤ 1 / 4) :
    (∑' n : ℕ, ENNReal.ofReal
      (((n + b : ℕ) : ℝ) * ((6 * (d - 1) : ℕ) : ℝ) ^ (2 * (n + b) - 2) * q ^ (n + h))) ≤
      ENNReal.ofReal
        (2 * (b : ℝ) * (36 * ((d - 1 : ℕ) : ℝ) ^ 2) ^ (b - 1) * q ^ h) := by
  set D : ℝ := ((6 * (d - 1) : ℕ) : ℝ)
  set R : ℝ := 36 * ((d - 1 : ℕ) : ℝ) ^ 2
  have hD2 : D ^ 2 = R := by
    simp only [D, R]
    push_cast
    ring
  have hR0 : 0 ≤ R := by positivity
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (((n + b : ℕ) : ℝ) * D ^ (2 * (n + b) - 2) * q ^ (n + h)) ≤
        ENNReal.ofReal ((b : ℝ) * R ^ (b - 1) * q ^ h) * (ENNReal.ofReal (1 / 2)) ^ n := by
    intro n
    have hexp : 2 * (n + b) - 2 = 2 * n + 2 * (b - 1) := by omega
    have hDpow : D ^ (2 * (n + b) - 2) = R ^ n * R ^ (b - 1) := by
      rw [hexp, pow_add, pow_mul, pow_mul, hD2]
    have hnh_nat : n + b ≤ b * 2 ^ n := by
      have h1 : n + b ≤ b * (n + 1) := by nlinarith
      exact h1.trans (Nat.mul_le_mul_left b (nat_add_one_le_two_pow n))
    have hnh : ((n + b : ℕ) : ℝ) ≤ (b : ℝ) * (2 : ℝ) ^ n := by
      exact_mod_cast hnh_nat
    have hRq : (R * q) ^ n ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hq1 n
    have hreal : ((n + b : ℕ) : ℝ) * D ^ (2 * (n + b) - 2) * q ^ (n + h) ≤
        ((b : ℝ) * R ^ (b - 1) * q ^ h) * (1 / 2 : ℝ) ^ n := by
      have hrewrite : ((n + b : ℕ) : ℝ) * D ^ (2 * (n + b) - 2) * q ^ (n + h) =
          ((n + b : ℕ) : ℝ) * (R ^ (b - 1) * q ^ h) * (R * q) ^ n := by
        rw [hDpow, pow_add, mul_pow]
        ring
      have hhalf : (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      rw [hrewrite]
      calc
        ((n + b : ℕ) : ℝ) * (R ^ (b - 1) * q ^ h) * (R * q) ^ n
          ≤ ((b : ℝ) * (2 : ℝ) ^ n) * (R ^ (b - 1) * q ^ h) * (1 / 4 : ℝ) ^ n := by
            have h1 : ((n + b : ℕ) : ℝ) * (R ^ (b - 1) * q ^ h) ≤
                ((b : ℝ) * (2 : ℝ) ^ n) * (R ^ (b - 1) * q ^ h) :=
              mul_le_mul_of_nonneg_right hnh (by positivity)
            exact mul_le_mul h1 hRq (by positivity) (by positivity)
        _ = ((b : ℝ) * R ^ (b - 1) * q ^ h) * ((2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n) := by ring
        _ = ((b : ℝ) * R ^ (b - 1) * q ^ h) * (1 / 2 : ℝ) ^ n := by rw [hhalf]
    calc
      ENNReal.ofReal (((n + b : ℕ) : ℝ) * D ^ (2 * (n + b) - 2) * q ^ (n + h))
        ≤ ENNReal.ofReal (((b : ℝ) * R ^ (b - 1) * q ^ h) * (1 / 2 : ℝ) ^ n) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ((b : ℝ) * R ^ (b - 1) * q ^ h) * (ENNReal.ofReal (1 / 2)) ^ n := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
  have hgeom : (∑' n : ℕ, (ENNReal.ofReal (1 / 2)) ^ n) = ENNReal.ofReal 2 := by
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((b : ℝ) * R ^ (b - 1) * q ^ h) * (ENNReal.ofReal (1 / 2)) ^ n :=
      tsum_le_tsum hterm
    _ = ENNReal.ofReal ((b : ℝ) * R ^ (b - 1) * q ^ h) * ∑' n : ℕ, (ENNReal.ofReal (1 / 2)) ^ n :=
      ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((b : ℝ) * R ^ (b - 1) * q ^ h) * ENNReal.ofReal 2 := by rw [hgeom]
    _ = ENNReal.ofReal (2 * (b : ℝ) * R ^ (b - 1) * q ^ h) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

/-- Geometric-series bound for the Peierls sum `∑_{k ≥ h} k [6(d-1)]^(2k-2) q^k`. -/
theorem peierls_series_bound {d h : ℕ} (_hd : 2 ≤ d) (hh : 1 ≤ h) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : (36 * ((d - 1 : ℕ) : ℝ) ^ 2) * q ≤ 1 / 4) :
    (∑' n : ℕ, ENNReal.ofReal
      (((n + h : ℕ) : ℝ) * ((6 * (d - 1) : ℕ) : ℝ) ^ (2 * (n + h) - 2) * q ^ (n + h))) ≤
      ENNReal.ofReal
        (2 * (h : ℝ) * (36 * ((d - 1 : ℕ) : ℝ) ^ 2) ^ (h - 1) * q ^ h) := by
  exact peierls_geometric_bound hh hq0 hq1

private lemma peierls_shifted_head (h M : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    (∑ k ∈ Finset.range (h + M), ENNReal.ofReal (c k * q ^ max h (k - M))) =
    ENNReal.ofReal ((∑ k ∈ Finset.range (h + M), c k) * q ^ h) := by
  rw [Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hc k) (pow_nonneg hq0 h))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hlt : k < h + M := Finset.mem_range.mp hk
  rw [max_eq_left (show k - M ≤ h by omega)]

private lemma split_tsum_le (f : ℕ → ENNReal) (N : ℕ) {a b : ENNReal}
    (ha : (∑ k ∈ Finset.range N, f k) = a) (hb : (∑' n : ℕ, f (n + N)) ≤ b) :
    (∑' k : ℕ, f k) ≤ a + b := by
  rw [ENNReal.tsum_eq_iSup_nat] at hb ⊢
  refine iSup_le fun n => ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (N + n), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_add_left n N)) (fun _ _ _ => zero_le)
    _ = a + ∑ k ∈ Finset.range n, f (k + N) := by
      rw [Finset.sum_range_add, ha]
      simp only [Nat.add_comm N]
    _ ≤ a + b := add_le_add le_rfl ((le_iSup _ n).trans hb)

private lemma peierls_shifted_sum (h M : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (u : ℝ) (hu : 0 ≤ u)
    (htail : (∑' n : ℕ, ENNReal.ofReal (c (n + (h + M)) * q ^ (n + h))) ≤
        ENNReal.ofReal (u * q ^ h)) :
    (∑' k : ℕ, ENNReal.ofReal (c k * q ^ max h (k - M))) ≤
      ENNReal.ofReal (((∑ k ∈ Finset.range (h + M), c k) + u) * q ^ h) := by
  have ha : 0 ≤ (∑ k ∈ Finset.range (h + M), c k) * q ^ h :=
    mul_nonneg (Finset.sum_nonneg fun k _ => hc k) (pow_nonneg hq0 h)
  have hb : 0 ≤ u * q ^ h := mul_nonneg hu (pow_nonneg hq0 h)
  rw [add_mul, ENNReal.ofReal_add ha hb]
  refine split_tsum_le _ (h + M) (peierls_shifted_head h M hq0 c hc) ?_
  have heq : ∀ n : ℕ, max h ((n + (h + M)) - M) = n + h := by intro n; omega
  simp_rw [heq]
  exact htail

/-- Shifted-exponent Peierls sum bound used in Section 6 `\eqref{rootexpansion}`:
`∑_k k [6(d-1)]^(2k-2) q^(max h (k - M)) = O_{d,h,M}(q^h)` for `36(d-1)^2 q ≤ 1/4`. -/
theorem peierls_shifted_series_bound {d h M : ℕ} (_hd : 2 ≤ d) (hh : 1 ≤ h) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : (36 * ((d - 1 : ℕ) : ℝ) ^ 2) * q ≤ 1 / 4) :
    (∑' k : ℕ, ENNReal.ofReal
      ((k : ℝ) * ((6 * (d - 1) : ℕ) : ℝ) ^ (2 * k - 2) * q ^ max h (k - M))) ≤
      ENNReal.ofReal
        (((∑ k ∈ Finset.range (h + M), (k : ℝ) * ((6 * (d - 1) : ℕ) : ℝ) ^ (2 * k - 2)) +
          2 * ((h + M : ℕ) : ℝ) * (36 * ((d - 1 : ℕ) : ℝ) ^ 2) ^ (h + M - 1)) * q ^ h) := by
  exact peierls_shifted_sum h M hq0
    (fun k => (k : ℝ) * ((6 * (d - 1) : ℕ) : ℝ) ^ (2 * k - 2))
    (fun k => by positivity)
    (2 * ((h + M : ℕ) : ℝ) * (36 * ((d - 1 : ℕ) : ℝ) ^ 2) ^ (h + M - 1))
    (by positivity)
    (peierls_geometric_bound (d := d) (h := h) (b := h + M) (by omega) hq0 hq1)

/-- Finite catalog of candidate Peierls boundaries of exact size `k` surrounding `0`. -/
def boundariesExact (d k : ℕ) (hd : 2 ≤ d) : Finset (Finset (Bond d)) :=
  ((Finset.range k).biUnion fun t =>
    (walksFrom (plaqNeighbors (d := d)) (setCoord 0 (axis0 hd) (t : ℤ), axis0 hd)
      (2 * k - 2)).image List.toFinset).filter (fun cut => cut.card = k)

/-- Peierls boundary count bound: at most `k [6(d - 1)]^(2k - 2)` boundaries of size `k`. -/
theorem card_boundariesExact_le {d k : ℕ} (hd : 2 ≤ d) :
    (boundariesExact d k hd).card ≤ k * (6 * (d - 1)) ^ (2 * k - 2) := by
  unfold boundariesExact
  calc
    _ ≤ ((Finset.range k).biUnion fun t =>
          (walksFrom (plaqNeighbors (d := d)) (setCoord 0 (axis0 hd) (t : ℤ), axis0 hd)
            (2 * k - 2)).image List.toFinset).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ ∑ t ∈ Finset.range k,
          ((walksFrom (plaqNeighbors (d := d)) (setCoord 0 (axis0 hd) (t : ℤ), axis0 hd)
            (2 * k - 2)).image List.toFinset).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Finset.range k,
          (walksFrom (plaqNeighbors (d := d)) (setCoord 0 (axis0 hd) (t : ℤ), axis0 hd)
            (2 * k - 2)).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ _t ∈ Finset.range k, (6 * (d - 1)) ^ (2 * k - 2) :=
      Finset.sum_le_sum fun _ _ => card_walksFrom_le plaqNeighbors card_plaqNeighbors_le _ _
    _ = k * (6 * (d - 1)) ^ (2 * k - 2) := by simp

/-- Every filled boundary `∂K̂` of a finite connected set `K ∋ 0` appears in `boundariesExact`. -/
theorem boundaryBonds_filledK_mem_boundariesExact {d : ℕ} (hd : 2 ≤ d) {K : Finset (Site d)}
    (h0 : (0 : Site d) ∈ K)
    (hKconn : ∀ a ∈ K, ∀ b ∈ K, ConnectedIn (K : Set (Site d)) a b) :
    boundaryBonds (filledK K hd) ∈
      boundariesExact d (boundaryBonds (filledK K hd)).card hd := by
  set hull := filledK K hd
  set cut := boundaryBonds hull
  set k := cut.card
  have h0Hull : (0 : Site d) ∈ hull := subset_filledK K hd h0
  rcases first_axis_boundary_bond hd h0Hull with ⟨t, ht, he0⟩
  set r : Bond d := (setCoord 0 (axis0 hd) (t : ℤ), axis0 hd)
  have hk_pos : 1 ≤ k := Finset.one_le_card.mpr ⟨r, he0⟩
  have hconn : ∀ x ∈ cut, ∃ n, ReachInLen (PlaqAdj (d := d)) cut n r x := fun x hx =>
    reachInLen_of_reflTransGen he0 (boundary_plaq_connected hd hKconn he0 hx)
  rcases exists_spanning_walk (fun _ _ => PlaqAdj.symm) k cut r rfl he0 hconn with
    ⟨w, hw, hhead, hlen, hset⟩
  have hw_mem : w ∈ walksFrom (plaqNeighbors (d := d)) r (2 * k - 2) :=
    mem_walksFrom_of_walk plaqNeighbors hw hhead (by omega)
  refine Finset.mem_filter.mpr ⟨?_, rfl⟩
  refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, ?_⟩
  exact Finset.mem_image.mpr ⟨w, hw_mem, hset⟩

lemma openCluster_connectedIn {d : ℕ} {ω : Config d} {K : Finset (Site d)}
    (hK : OpenCluster ω = (K : Set (Site d))) :
    ∀ a ∈ K, ∀ b ∈ K, ConnectedIn (K : Set (Site d)) a b := by
  have h0K : (0 : Site d) ∈ K := by
    have : (0 : Site d) ∈ OpenCluster ω := zero_mem_openCluster ω
    rwa [hK] at this
  have to_zero : ∀ x, x ∈ OpenCluster ω → ConnectedIn (K : Set (Site d)) 0 x := by
    intro x hxC
    refine ⟨h0K, ?_⟩
    change Relation.ReflTransGen (OpenAdj ω) 0 x at hxC
    induction hxC with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v h0u huv ih =>
      have huK : u ∈ (K : Set (Site d)) := by rw [← hK]; exact h0u
      have hvK : v ∈ (K : Set (Site d)) := by rw [← hK]; exact h0u.tail huv
      exact ih.tail ⟨huK, hvK, huv.latticeAdj⟩
  intro a ha b hb
  exact (to_zero a (by rw [hK]; exact ha)).symm.trans (to_zero b (by rw [hK]; exact hb))

/-- General Peierls tail bound for a Bernoulli(`p`) bond percolation law:
the probability that `0` has a finite open cluster `K` whose filled boundary `∂K̂` has
size at least `h` is at most `2 h [36(d - 1)^2]^(h - 1) (1 - p)^h` whenever
`36(d - 1)^2 (1 - p) ≤ 1/4`. -/
theorem peierls_tail_bound {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    {p : ℝ} {μ : Measure (Config d)} (hμ : BernoulliLaw d p μ)
    (hp1 : p ≤ 1) (hq1 : (36 * ((d - 1 : ℕ) : ℝ) ^ 2) * (1 - p) ≤ 1 / 4) :
    μ {ω : Config d | ∃ K : Finset (Site d),
        OpenCluster ω = (K : Set (Site d)) ∧ h ≤ (boundaryBonds (filledK K hd)).card} ≤
      ENNReal.ofReal
        (2 * (h : ℝ) * (36 * ((d - 1 : ℕ) : ℝ) ^ 2) ^ (h - 1) * (1 - p) ^ h) := by
  have hsub : {ω : Config d | ∃ K : Finset (Site d),
        OpenCluster ω = (K : Set (Site d)) ∧ h ≤ (boundaryBonds (filledK K hd)).card} ⊆
      ⋃ n : ℕ, ⋃ cut ∈ boundariesExact d (n + h) hd, {ω : Config d | ∀ e ∈ cut, ω e = false} := by
    rintro ω ⟨K, hK, hcard⟩
    have h0K : (0 : Site d) ∈ K := by
      have : (0 : Site d) ∈ OpenCluster ω := zero_mem_openCluster ω
      rwa [hK] at this
    have hKconn := openCluster_connectedIn hK
    set cut := boundaryBonds (filledK K hd)
    have hmem : cut ∈ boundariesExact d cut.card hd :=
      boundaryBonds_filledK_mem_boundariesExact hd h0K hKconn
    have hEq : (cut.card - h) + h = cut.card := by omega
    refine Set.mem_iUnion.mpr ⟨cut.card - h, Set.mem_iUnion.mpr ⟨cut, Set.mem_iUnion.mpr
      ⟨by rwa [hEq], fun e he => boundary_filledK_closed hd hK he⟩⟩⟩
  have hstep : ∀ n : ℕ,
      μ (⋃ cut ∈ boundariesExact d (n + h) hd, {ω : Config d | ∀ e ∈ cut, ω e = false}) ≤
        ENNReal.ofReal
          (((n + h : ℕ) : ℝ) * ((6 * (d - 1) : ℕ) : ℝ) ^ (2 * (n + h) - 2) *
            (1 - p) ^ (n + h)) := by
    intro n
    calc
      _ ≤ ∑ cut ∈ boundariesExact d (n + h) hd, μ {ω : Config d | ∀ e ∈ cut, ω e = false} :=
        measure_biUnion_finset_le _ _
      _ = ∑ _cut ∈ boundariesExact d (n + h) hd, ENNReal.ofReal ((1 - p) ^ (n + h)) := by
        refine Finset.sum_congr rfl fun cut hCut => ?_
        rw [hμ.all_closed hp1 cut, (Finset.mem_filter.mp hCut).2]
      _ = ((boundariesExact d (n + h) hd).card : ENNReal) *
            ENNReal.ofReal ((1 - p) ^ (n + h)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((n + h) * (6 * (d - 1)) ^ (2 * (n + h) - 2) : ℕ) : ENNReal) *
            ENNReal.ofReal ((1 - p) ^ (n + h)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_boundariesExact_le hd)) zero_le
      _ = ENNReal.ofReal
            (((n + h : ℕ) : ℝ) * ((6 * (d - 1) : ℕ) : ℝ) ^ (2 * (n + h) - 2) *
              (1 - p) ^ (n + h)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        ring
  calc
    _ ≤ μ (⋃ n : ℕ, ⋃ cut ∈ boundariesExact d (n + h) hd,
          {ω : Config d | ∀ e ∈ cut, ω e = false}) := measure_mono hsub
    _ ≤ ∑' n : ℕ, μ (⋃ cut ∈ boundariesExact d (n + h) hd,
          {ω : Config d | ∀ e ∈ cut, ω e = false}) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal
          (((n + h : ℕ) : ℝ) * ((6 * (d - 1) : ℕ) : ℝ) ^ (2 * (n + h) - 2) *
            (1 - p) ^ (n + h)) := tsum_le_tsum hstep
    _ ≤ ENNReal.ofReal
          (2 * (h : ℝ) * (36 * ((d - 1 : ℕ) : ℝ) ^ 2) ^ (h - 1) * (1 - p) ^ h) :=
      peierls_series_bound hd hh (sub_nonneg.mpr hp1) hq1

/-- Explicit Peierls upper bound on `ℙ(3 ≤ |C₀| < ∞)` for any Bernoulli(`p`) law. -/
theorem mu_largeFiniteEvent_le {d : ℕ} (hd : 2 ≤ d) {p : ℝ} {μ : Measure (Config d)}
    (hμ : BernoulliLaw d p μ) (hp1 : p ≤ 1)
    (hq1 : (36 * ((d - 1 : ℕ) : ℝ) ^ 2) * (1 - p) ≤ 1 / 4) :
    (μ (LargeFiniteEvent d)).toReal ≤
      2 * ((6 * d - 4 : ℕ) : ℝ) * (36 * ((d - 1 : ℕ) : ℝ) ^ 2) ^ (6 * d - 5) *
        (1 - p) ^ (6 * d - 4) := by
  have hsub : LargeFiniteEvent d ⊆
      {ω : Config d | ∃ K : Finset (Site d),
        OpenCluster ω = (K : Set (Site d)) ∧ 6 * d - 4 ≤ (boundaryBonds (filledK K hd)).card} := by
    intro ω hω
    rcases Set.mem_iUnion.mp hω with ⟨K, hK⟩
    rcases Set.mem_iUnion.mp hK with ⟨hc3, hEq⟩
    exact ⟨K, hEq, triple_boundary_ge hd (openCluster_connectedIn hEq) hc3⟩
  have hbound := (measure_mono hsub).trans
    (peierls_tail_bound hd (h := 6 * d - 4) (by omega) hμ hp1 hq1)
  have h65 : (6 * d - 4) - 1 = 6 * d - 5 := by omega
  rw [h65] at hbound
  exact ENNReal.toReal_le_of_le_ofReal (by
    have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity) hbound

/-- Asymptotic Peierls estimate: `ℙ_p(3 ≤ |C₀| < ∞) = O_d((1 - p)^(6d - 4))` as `p ↑ 1`. -/
theorem largeFiniteEvent_isBigO {d : ℕ} (hd : 2 ≤ d) :
    (fun p : ℝ => (bernoulliPercolation d p (LargeFiniteEvent d)).toReal) =O[𝓝[<] (1 : ℝ)]
      (fun p : ℝ => (1 - p) ^ (6 * d - 4)) := by
  let C : ℝ := 2 * ((6 * d - 4 : ℕ) : ℝ) * (36 * ((d - 1 : ℕ) : ℝ) ^ 2) ^ (6 * d - 5)
  have hp : Tendsto (fun p : ℝ => p) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have hp_pos : ∀ᶠ p in 𝓝[<] (1 : ℝ), (0 : ℝ) < p :=
    (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hp (by norm_num)
  have hRq_lt : ∀ᶠ p in 𝓝[<] (1 : ℝ),
      (36 * ((d - 1 : ℕ) : ℝ) ^ 2) * (1 - p) < 1 / 4 := by
    have hRq : Tendsto (fun p : ℝ => (36 * ((d - 1 : ℕ) : ℝ) ^ 2) * (1 - p))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hq.const_mul (36 * ((d - 1 : ℕ) : ℝ) ^ 2)
    exact hRq.eventually_lt tendsto_const_nhds (by norm_num)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hp_pos, self_mem_nhdsWithin, hRq_lt] with p hp0 hp1 hRq
  have hq0 : 0 ≤ (1 - p) ^ (6 * d - 4) := pow_nonneg (sub_pos.mpr hp1).le _
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_eq_abs, abs_of_nonneg hq0]
  exact mu_largeFiniteEvent_le hd (bernoulliPercolation_law hp0.le hp1.le) hp1.le hRq.le

end PeierlsCounting

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
