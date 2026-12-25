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

public import Papers.circle_search.CircleMultiRound1

/-!
# CircleMultiRound

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

open Finset
open CircleSearch

namespace CircleMultiRound

/-! ## General `r`-Round Subdivision & Upper Bounds -/

/-- Condition that every rank `c : Fin N` is either a start or an end of some allowed arc
    with width in `[wMin, wMax]`. Holds for polygons (every rank is a start) and for rotation
    words (ranks `1..N-1` are starts; rank `0` is the end of test `i = 0`). -/
def HasCutTests (N wMin wMax : ℕ) (Allowed : (Fin N → Bool) → Prop) : Prop :=
  ∀ c : Fin N, ∃ f : Fin N → Bool, Allowed f ∧
    ∃ u : Fin N, ∃ w : ℕ, wMin ≤ w ∧ w ≤ wMax ∧ f = inArc N w u ∧
      (u = c ∨ (u.val + w) % N = c.val)

private lemma cut_test_threshold {N wMin wMax G : ℕ} (hN : 0 < N)
    (hGw : G ≤ wMin) (hw : wMin ≤ wMax) (hwG : wMax + G ≤ N)
    (x₀ u : Fin N) (w : ℕ) (hw1 : wMin ≤ w) (hw2 : w ≤ wMax)
    (t_cut : ℕ) (ht_pos : 0 < t_cut) (ht_lt : t_cut < G)
    (hcut : u = shiftV N hN x₀ t_cut ∨ (u.val + w) % N = (shiftV N hN x₀ t_cut).val) :
    (∀ t < G, inArc N w u (shiftV N hN x₀ t) = decide (t_cut ≤ t)) ∨
    (∀ t < G, inArc N w u (shiftV N hN x₀ t) = decide (t < t_cut)) := by
  rcases hcut with hu_eq | hu_end
  · left
    intro t ht
    unfold inArc
    set v := shiftV N hN x₀ t
    have hrec : (u.val + (v.val + N - u.val) % N) % N = v.val := by
      rw [add_mod_right_eq]
      have : u.val + (v.val + N - u.val) = v.val + N := by
        have := u.isLt; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    by_cases hle : t_cut ≤ t
    · have hrec2 : (u.val + (t - t_cut)) % N = v.val := by
        rw [hu_eq]
        change ((x₀.val + t_cut) % N + (t - t_cut)) % N = (x₀.val + t) % N
        rw [mod_add_left_eq]
        congr 1
        omega
      have hdist : (v.val + N - u.val) % N = t - t_cut :=
        mod_add_cancel (Nat.mod_lt _ hN) (by omega) (hrec.trans hrec2.symm)
      rw [hdist]
      simp [hle, show t - t_cut < w by omega]
    · have hlt : t < t_cut := by omega
      have hrec2 : (u.val + (N - (t_cut - t))) % N = v.val := by
        rw [hu_eq]
        change ((x₀.val + t_cut) % N + (N - (t_cut - t))) % N = (x₀.val + t) % N
        rw [mod_add_left_eq]
        have heq : x₀.val + t_cut + (N - (t_cut - t)) = (x₀.val + t) + N := by omega
        rw [heq, Nat.add_mod_right]
      have hdist : (v.val + N - u.val) % N = N - (t_cut - t) :=
        mod_add_cancel (Nat.mod_lt _ hN) (by omega) (hrec.trans hrec2.symm)
      rw [hdist]
      simp [hle, show ¬ (N - (t_cut - t) < w) by omega]
  · right
    intro t ht
    unfold inArc
    set v := shiftV N hN x₀ t
    have hrec : (u.val + (v.val + N - u.val) % N) % N = v.val := by
      rw [add_mod_right_eq]
      have : u.val + (v.val + N - u.val) = v.val + N := by
        have := u.isLt; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    by_cases hlt : t < t_cut
    · set d := w - (t_cut - t)
      have hd_lt : d < w := by omega
      have h1 : ((t_cut - t) + (u.val + d) % N) % N = ((t_cut - t) + v.val) % N := by
        rw [add_mod_right_eq]
        have heq1 : (t_cut - t) + (u.val + d) = u.val + w := by omega
        rw [heq1, hu_end]
        change (x₀.val + t_cut) % N = ((t_cut - t) + (x₀.val + t) % N) % N
        rw [add_mod_right_eq]
        congr 1
        omega
      have hrec2 : (u.val + d) % N = v.val :=
        mod_add_cancel (Nat.mod_lt _ hN) v.isLt h1
      have hdist : (v.val + N - u.val) % N = d :=
        mod_add_cancel (Nat.mod_lt _ hN) (by omega) (hrec.trans hrec2.symm)
      rw [hdist]
      simp [hlt, hd_lt]
    · set d := w + (t - t_cut)
      have hd_ltN : d < N := by omega
      have hrec2 : (u.val + d) % N = v.val := by
        calc
          (u.val + d) % N = ((u.val + w) + (t - t_cut)) % N := by congr 1; omega
          _ = ((u.val + w) % N + (t - t_cut)) % N := (mod_add_left_eq _ _ _).symm
          _ = ((x₀.val + t_cut) % N + (t - t_cut)) % N := by rw [hu_end]; rfl
          _ = (x₀.val + t_cut + (t - t_cut)) % N := mod_add_left_eq _ _ _
          _ = (x₀.val + t) % N := by congr 1; omega
      have hdist : (v.val + N - u.val) % N = d :=
        mod_add_cancel (Nat.mod_lt _ hN) hd_ltN (hrec.trans hrec2.symm)
      rw [hdist]
      simp [hlt, show ¬ (d < w) by omega]

private lemma block_base_le_iff {B t j : ℕ} (hB : 0 < B) :
    (j + 1) * B ≤ (t / B) * B ↔ (j + 1) * B ≤ t := by
  have hdiv := Nat.div_add_mod t B
  have hmod := Nat.mod_lt t hB
  constructor
  · intro h
    rw [Nat.mul_comm (t / B) B] at h
    omega
  · intro h
    by_contra hlt
    have hj_ge : t / B + 1 ≤ j + 1 := by
      by_contra hge
      have h1 : (j + 1) * B ≤ (t / B) * B := Nat.mul_le_mul_right B (by omega)
      omega
    have hmul : (t / B + 1) * B = B * (t / B) + B := by ring
    have hmul2 : (t / B + 1) * B ≤ (j + 1) * B := Nat.mul_le_mul_right B hj_ge
    omega

/-- Recursive `(k + 1)`-ary subdivision: separates any contiguous run of length
    `G ≤ (k + 1)^u` in `u` rounds with total budget `u * k`, provided `G ≤ wMin` and
    `wMax + G ≤ N`. -/
theorem exists_subdivision {N wMin wMax : ℕ} {Allowed : (Fin N → Bool) → Prop}
    (hw0 : 0 < wMin) (hw : wMin ≤ wMax) (hwN : wMax < N)
    (hcut : HasCutTests N wMin wMax Allowed) :
    ∀ (u k : ℕ) (x₀ : Fin N) (G : ℕ), G ≤ wMin → wMax + G ≤ N → G ≤ (k + 1) ^ u →
      ∃ S : Strategy N Allowed u (u * k),
        ∀ t₁ < G, ∀ t₂ < G, t₁ ≠ t₂ →
          distinguishes S (shiftV N (by omega) x₀ t₁) (shiftV N (by omega) x₀ t₂)
  | 0, k, x₀, G, _, _, hG => by
      refine ⟨Strategy.done 0 (0 * k), ?_⟩
      intro t₁ ht₁ t₂ ht₂ hne
      simp at hG
      omega
  | u + 1, k, x₀, G, hGw, hwG, hGpow => by
      have hN : 0 < N := by omega
      by_cases hG0 : G ≤ 1
      · refine ⟨Strategy.done (u + 1) ((u + 1) * k), ?_⟩
        intro t₁ ht₁ t₂ ht₂ hne
        omega
      · set B := (k + 1) ^ u
        have hBpos : 1 ≤ B := Nat.one_le_pow u (k + 1) (by omega)
        set k' := (G - 1) / B
        have hk'_le_k : k' ≤ k := by
          by_contra hgt
          have h1 : k + 1 ≤ (G - 1) / B := by dsimp only [k'] at hgt; omega
          have hdiv := Nat.div_add_mod (G - 1) B
          have hpow' : (k + 1) ^ (u + 1) = (k + 1) * B := by
            dsimp only [B]; rw [pow_succ, Nat.mul_comm]
          rw [hpow'] at hGpow
          have hmul : (k + 1) * B ≤ B * ((G - 1) / B) := by
            rw [Nat.mul_comm B]; exact Nat.mul_le_mul_right B h1
          omega
        have hk'_le_bud : k' ≤ (u + 1) * k := by
          have : k ≤ (u + 1) * k := Nat.le_mul_of_pos_left k (by omega)
          omega
        have hcut_lt : ∀ j : Fin k', (j.val + 1) * B < G := by
          intro j
          have hdiv := Nat.div_add_mod (G - 1) B
          have hmul : (j.val + 1) * B ≤ B * ((G - 1) / B) := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_left B j.isLt
          omega
        let qs : Fin k' → Fin N → Bool := fun j =>
          Classical.choose (hcut (shiftV N hN x₀ ((j.val + 1) * B)))
        have hvalid : ∀ j : Fin k', Allowed (qs j) := fun j =>
          (Classical.choose_spec (hcut (shiftV N hN x₀ ((j.val + 1) * B)))).1
        have hthresh : ∀ j : Fin k',
            (∀ t < G, qs j (shiftV N hN x₀ t) = decide ((j.val + 1) * B ≤ t)) ∨
            (∀ t < G, qs j (shiftV N hN x₀ t) = decide (t < (j.val + 1) * B)) := by
          intro j
          rcases (Classical.choose_spec (hcut (shiftV N hN x₀ ((j.val + 1) * B)))).2 with
            ⟨u_j, w_j, hw1, hw2, hfeq, huc⟩
          have ht := cut_test_threshold hN hGw hw hwG x₀ u_j w_j hw1 hw2
            ((j.val + 1) * B) (Nat.mul_pos (by omega) hBpos) (hcut_lt j) huc
          simpa [qs, hfeq] using ht
        have hsub_ex : ∀ b₀ : Fin (k' + 1),
            ∃ S_b : Strategy N Allowed u (u * k),
              ∀ d₁ < min B (G - b₀.val * B), ∀ d₂ < min B (G - b₀.val * B), d₁ ≠ d₂ →
                distinguishes S_b
                  (shiftV N hN (shiftV N hN x₀ (b₀.val * B)) d₁)
                  (shiftV N hN (shiftV N hN x₀ (b₀.val * B)) d₂) := by
          intro b₀
          exact exists_subdivision hw0 hw hwN hcut u k (shiftV N hN x₀ (b₀.val * B))
            (min B (G - b₀.val * B))
            (le_trans (min_le_right _ _) (le_trans (Nat.sub_le _ _) hGw))
            (by have := Nat.sub_le G (b₀.val * B); have := min_le_right B (G - b₀.val * B); omega)
            (min_le_left _ _)
        let S_sub : Fin (k' + 1) → Strategy N Allowed u (u * k) :=
          fun b₀ => Classical.choose (hsub_ex b₀)
        have hS_sub : ∀ b₀ : Fin (k' + 1),
            ∀ d₁ < min B (G - b₀.val * B), ∀ d₂ < min B (G - b₀.val * B), d₁ ≠ d₂ →
              distinguishes (S_sub b₀)
                (shiftV N hN (shiftV N hN x₀ (b₀.val * B)) d₁)
                (shiftV N hN (shiftV N hN x₀ (b₀.val * B)) d₂) :=
          fun b₀ => Classical.choose_spec (hsub_ex b₀)
        have hrem_le : u * k ≤ (u + 1) * k - k' := by
          have : (u + 1) * k = u * k + k := by ring
          omega
        let next : (Fin k' → Bool) → Strategy N Allowed u ((u + 1) * k - k') := fun pat =>
          if h : ∃ b₀ : Fin (k' + 1),
              b₀.val * B < G ∧ (fun j => qs j (shiftV N hN x₀ (b₀.val * B))) = pat then
            (S_sub (Classical.choose h)).weakenBudget hrem_le
          else
            Strategy.done u _
        refine ⟨Strategy.ask k' hk'_le_bud qs hvalid next, ?_⟩
        intro t₁ ht₁ t₂ ht₂ hne
        have hdiv_lt : ∀ {t : ℕ}, t < G → t / B < k' + 1 := by
          intro t ht
          have hle : t / B ≤ (G - 1) / B := Nat.div_le_div_right (by omega)
          omega
        have hsep_diff_blocks : ∀ {a b : ℕ}, a < G → b < G → a / B < b / B →
            ∃ j : Fin k', qs j (shiftV N hN x₀ a) ≠ qs j (shiftV N hN x₀ b) := by
          intro a b ha hb hlt
          have hj_lt : a / B < k' := by have := hdiv_lt hb; omega
          refine ⟨⟨a / B, hj_lt⟩, ?_⟩
          have ha_lt : a < (a / B + 1) * B := by
            have hdiv := Nat.div_add_mod a B; have hmod := Nat.mod_lt a hBpos
            have hmul : (a / B + 1) * B = B * (a / B) + B := by ring
            omega
          have hb_ge : (a / B + 1) * B ≤ b := by
            have hdiv := Nat.div_add_mod b B
            have hmul : (a / B + 1) * B ≤ B * (b / B) := by
              rw [Nat.mul_comm B]; exact Nat.mul_le_mul_right B hlt
            omega
          rcases hthresh ⟨a / B, hj_lt⟩ with h1 | h2
          · rw [h1 a ha, h1 b hb]
            simp [show ¬ ((a / B + 1) * B ≤ a) by omega, hb_ge]
          · rw [h2 a ha, h2 b hb]
            simp [ha_lt, show ¬ (b < (a / B + 1) * B) by omega]
        by_cases hblk : t₁ / B = t₂ / B
        · by_cases hqdiff : ∃ j : Fin k', qs j (shiftV N hN x₀ t₁) ≠ qs j (shiftV N hN x₀ t₂)
          · exact Or.inl hqdiff
          · right
            have hqsame : ∀ j : Fin k', qs j (shiftV N hN x₀ t₁) = qs j (shiftV N hN x₀ t₂) := by
              intro j; by_contra hj; exact hqdiff ⟨j, hj⟩
            refine ⟨hqsame, ?_⟩
            set b₀ : Fin (k' + 1) := ⟨t₁ / B, hdiv_lt ht₁⟩
            have hb₀_le_t1 : b₀.val * B ≤ t₁ := by
              have hdiv := Nat.div_add_mod t₁ B
              dsimp only [b₀]; rw [Nat.mul_comm]; omega
            have hb₀_lt : b₀.val * B < G := by omega
            have hpat_eq : (fun j => qs j (shiftV N hN x₀ (b₀.val * B))) =
                (fun j => qs j (shiftV N hN x₀ t₁)) := by
              funext j
              have hside : (j.val + 1) * B ≤ b₀.val * B ↔ (j.val + 1) * B ≤ t₁ :=
                block_base_le_iff hBpos
              rcases hthresh j with h1 | h2
              · rw [h1 _ hb₀_lt, h1 _ ht₁]; simp [hside]
              · rw [h2 _ hb₀_lt, h2 _ ht₁]
                have hside2 : b₀.val * B < (j.val + 1) * B ↔ t₁ < (j.val + 1) * B := by
                  rw [← not_le, ← not_le]; exact not_congr hside
                simp [hside2]
            have hex_b : ∃ b' : Fin (k' + 1), b'.val * B < G ∧
                (fun j => qs j (shiftV N hN x₀ (b'.val * B))) =
                (fun j => qs j (shiftV N hN x₀ t₁)) :=
              ⟨b₀, hb₀_lt, hpat_eq⟩
            have hchoose_eq : Classical.choose hex_b = b₀ := by
              set b' := Classical.choose hex_b
              have hb'_spec := Classical.choose_spec hex_b
              apply Fin.ext
              by_contra hne_b
              have hdiv_b' : (b'.val * B) / B = b'.val := by
                rw [Nat.mul_comm]
                simpa using mul_add_div_eq (M := B) (t := b'.val) (d := 0) hBpos
              have hdiv_b0 : (b₀.val * B) / B = b₀.val := by
                rw [Nat.mul_comm]
                simpa using mul_add_div_eq (M := B) (t := b₀.val) (d := 0) hBpos
              rcases lt_or_gt_of_ne hne_b with hlt | hgt
              · rcases hsep_diff_blocks hb'_spec.1 hb₀_lt (by rw [hdiv_b', hdiv_b0]; exact hlt) with
                  ⟨j, hj⟩
                exact hj ((congrFun hb'_spec.2 j).trans (congrFun hpat_eq j).symm)
              · rcases hsep_diff_blocks hb₀_lt hb'_spec.1 (by rw [hdiv_b', hdiv_b0]; exact hgt) with
                  ⟨j, hj⟩
                exact hj ((congrFun hpat_eq j).trans (congrFun hb'_spec.2 j).symm)
            dsimp only [next]
            rw [dite_eq_left hex_b, hchoose_eq]
            apply distinguishes_weakenBudget hrem_le
            have hdiv1 : b₀.val * B + t₁ % B = t₁ := by
              dsimp only [b₀]
              rw [Nat.mul_comm]
              exact Nat.div_add_mod t₁ B
            have hdiv2 : b₀.val * B + t₂ % B = t₂ := by
              dsimp only [b₀]
              rw [hblk, Nat.mul_comm]
              exact Nat.div_add_mod t₂ B
            have hd1_eq : shiftV N hN (shiftV N hN x₀ (b₀.val * B)) (t₁ % B) =
                shiftV N hN x₀ t₁ := by
              rw [shiftV_add, hdiv1]
            have hd2_eq : shiftV N hN (shiftV N hN x₀ (b₀.val * B)) (t₂ % B) =
                shiftV N hN x₀ t₂ := by
              rw [shiftV_add, hdiv2]
            rw [← hd1_eq, ← hd2_eq]
            have hd1_lt : t₁ % B < min B (G - b₀.val * B) :=
              lt_min (Nat.mod_lt t₁ hBpos) (by omega)
            have hd2_lt : t₂ % B < min B (G - b₀.val * B) :=
              lt_min (Nat.mod_lt t₂ hBpos) (by omega)
            have hd_ne : t₁ % B ≠ t₂ % B := by
              intro hmod
              apply hne
              omega
            exact hS_sub b₀ (t₁ % B) hd1_lt (t₂ % B) hd2_lt hd_ne
        · left
          rcases lt_or_gt_of_ne hblk with hlt | hgt
          · exact hsep_diff_blocks ht₁ ht₂ hlt
          · rcases hsep_diff_blocks ht₂ ht₁ hgt with ⟨j, hj⟩
            exact ⟨j, hj.symm⟩

/-- General `r`-round upper bound (`r = u + 1`): given a first batch of `b` allowed arcs
    with widths in `[wMin, wMax]` that cover every vertex using arcs of width `≤ covMax`
    (with `covMax - 1 ≤ wMin`, `covMax - 1 ≤ N - wMax`) and leave every endpoint gap `≤ G`
    (with `G ≤ wMin`, `wMax + G ≤ N`, `G ≤ (k + 1)^u`), constructs a separating `(u + 1)`-round
    strategy of total budget `b + u * k`. -/
theorem exists_multiRound_of_cover_and_gap {N wMin wMax covMax b u k G : ℕ}
    {Allowed : (Fin N → Bool) → Prop}
    (hw0 : 0 < wMin) (hw : wMin ≤ wMax) (hwN : wMax < N)
    (hcovMax1 : covMax - 1 ≤ wMin) (hcovMax2 : covMax - 1 ≤ N - wMax)
    (hG1 : 1 ≤ G) (hGw : G ≤ wMin) (hwG : wMax + G ≤ N) (hGpow : G ≤ (k + 1) ^ u)
    (hcut : HasCutTests N wMin wMax Allowed)
    (u₁ : Fin b → Fin N) (w₁ : Fin b → ℕ)
    (hw₁ : ∀ i, wMin ≤ w₁ i ∧ w₁ i ≤ wMax)
    (hvalid₁ : ∀ i, Allowed (inArc N (w₁ i) (u₁ i)))
    (hcov : ∀ x : Fin N, ∃ i : Fin b, w₁ i ≤ covMax ∧ inArc N (w₁ i) (u₁ i) x = true)
    (hgap : ∀ x : Fin N, ∃ i : Fin b, ∃ d : ℕ, 1 ≤ d ∧ d ≤ G ∧
      ((shiftV N (by omega) x d).val = (u₁ i).val ∨
       (shiftV N (by omega) x d).val = ((u₁ i).val + w₁ i) % N)) :
    ∃ S : Strategy N Allowed (u + 1) (b + u * k), Separates S := by
  have hN : 0 < N := by omega
  let qs : Fin b → Fin N → Bool := fun i => inArc N (w₁ i) (u₁ i)
  let firstAns : Fin N → Fin b → Bool := fun x i => qs i x
  -- Inside any yes-interval of width `≤ covMax`, equal first answers imply distance `< G`.
  have hdiff_lt_G : ∀ (i : Fin b) {d₁ d₂ : ℕ},
      w₁ i ≤ covMax → d₁ ≤ d₂ → d₂ < w₁ i →
      firstAns (shiftV N hN (u₁ i) d₁) = firstAns (shiftV N hN (u₁ i) d₂) →
      d₂ - d₁ < G := by
    intro i d₁ d₂ hwi_cov hd12 hd2w hpat
    by_contra hge
    rcases hgap (shiftV N hN (u₁ i) d₁) with ⟨j, d, hd1, hdG, hend⟩
    rw [shiftV_add hN (u₁ i) d₁ d] at hend
    set idx_k := d₁ + d - 1
    have hk1 : idx_k + 1 = d₁ + d := by omega
    have hstep : shiftV N hN (shiftV N hN (u₁ i) idx_k) 1 = shiftV N hN (u₁ i) (idx_k + 1) :=
      shiftV_add hN (u₁ i) idx_k 1
    have hwj1 : 0 < w₁ j := by have := (hw₁ j).1; omega
    have hwjN : w₁ j < N := by have := (hw₁ j).2; omega
    have hflip : inArc N (w₁ j) (u₁ j) (shiftV N hN (u₁ i) idx_k) ≠
                 inArc N (w₁ j) (u₁ j) (shiftV N hN (u₁ i) (idx_k + 1)) := by
      rw [← hstep]
      exact (inArc_flip_iff hwj1 hwjN (u₁ j) (shiftV N hN (u₁ i) idx_k)).mpr
        (by rw [hstep, hk1]; exact hend)
    have hne := flip_at_most_once_diff (M := w₁ i - 1)
      (fun t => inArc N (w₁ j) (u₁ j) (shiftV N hN (u₁ i) t))
      (fun k₁ hk₁ k₂ hk₂ hf₁ hf₂ => by
        have := hw₁ j
        exact inArc_flip_at_most_once (L := w₁ i) hwj1 hwjN (by omega) (by omega)
          (u₁ j) (u₁ i) hk₁ hk₂ hf₁ hf₂)
      (a := d₁) (k := idx_k) (b := d₂) (by omega) (by omega) (by omega) hflip
    exact hne (congrFun hpat j)
  -- For each reachable pattern `pat`, find a starting vertex `x₀` such that every vertex
  -- with `firstAns x = pat` lies in `{shiftV x₀ t | t < G}`.
  have hpat_run : ∀ pat : Fin b → Bool,
      (∃ x : Fin N, firstAns x = pat) →
      ∃ x₀ : Fin N, ∀ x : Fin N, firstAns x = pat → ∃ t < G, shiftV N hN x₀ t = x := by
    intro pat ⟨x_any, hx_any⟩
    rcases hcov x_any with ⟨i, hwi_cov, hix⟩
    have hpat_i : pat i = true := by rw [← hx_any]; exact hix
    have h2 : ∃ d : ℕ, d < w₁ i ∧ firstAns (shiftV N hN (u₁ i) d) = pat := by
      set d_any := (x_any.val + N - (u₁ i).val) % N
      have hd_lt : d_any < w₁ i := by simpa [inArc, d_any] using hix
      exact ⟨d_any, hd_lt, by rw [shiftV_distMod]; exact hx_any⟩
    classical
    set d₀ := Nat.find h2
    have hd₀_spec : d₀ < w₁ i ∧ firstAns (shiftV N hN (u₁ i) d₀) = pat := Nat.find_spec h2
    refine ⟨shiftV N hN (u₁ i) d₀, ?_⟩
    intro x hx
    have hix' : inArc N (w₁ i) (u₁ i) x = true := by
      have : firstAns x i = pat i := congrFun hx i
      rw [← hpat_i]
      exact this
    set dx := (x.val + N - (u₁ i).val) % N
    have hdx_lt : dx < w₁ i := by simpa [inArc, dx] using hix'
    have hshift_x : shiftV N hN (u₁ i) dx = x := shiftV_distMod hN (u₁ i) x
    have hd₀_le : d₀ ≤ dx := Nat.find_min' h2 ⟨hdx_lt, by rw [hshift_x]; exact hx⟩
    have hgap_x : dx - d₀ < G :=
      hdiff_lt_G i hwi_cov hd₀_le hdx_lt (by rw [hd₀_spec.2, hshift_x, hx])
    refine ⟨dx - d₀, hgap_x, ?_⟩
    rw [shiftV_add, ← hshift_x]
    congr 1
    omega
  have hnext_ex : ∀ pat : Fin b → Bool,
      ∃ S_p : Strategy N Allowed u (u * k),
        ∀ x y : Fin N, x ≠ y → firstAns x = pat → firstAns y = pat →
          distinguishes S_p x y := by
    intro pat
    by_cases hreach : ∃ x : Fin N, firstAns x = pat
    · rcases hpat_run pat hreach with ⟨x₀, hx₀⟩
      rcases exists_subdivision hw0 hw hwN hcut u k x₀ G hGw hwG hGpow with ⟨S_p, hSp⟩
      refine ⟨S_p, ?_⟩
      intro x y hne hx hy
      rcases hx₀ x hx with ⟨t₁, ht₁, rfl⟩
      rcases hx₀ y hy with ⟨t₂, ht₂, rfl⟩
      have hne_t : t₁ ≠ t₂ := fun h => hne (by rw [h])
      exact hSp t₁ ht₁ t₂ ht₂ hne_t
    · refine ⟨Strategy.done u (u * k), ?_⟩
      intro x _ _ hx _
      exact False.elim (hreach ⟨x, hx⟩)
  have hsub_le : u * k ≤ b + u * k - b := by omega
  let next : (Fin b → Bool) → Strategy N Allowed u (b + u * k - b) :=
    fun pat => (Classical.choose (hnext_ex pat)).weakenBudget hsub_le
  refine ⟨Strategy.ask b (Nat.le_add_right b (u * k)) qs hvalid₁ next, ?_⟩
  intro x y hne
  by_cases hq : ∀ i, qs i x = qs i y
  · right
    refine ⟨hq, ?_⟩
    apply distinguishes_weakenBudget hsub_le
    exact Classical.choose_spec (hnext_ex (firstAns x)) x y hne rfl (funext hq).symm
  · left
    by_contra hall
    apply hq
    intro i
    by_contra hi
    exact hall ⟨i, hi⟩

/-! ## Exact & Asymptotic `r`-Round Polygon Theorems -/

lemma hasCutTests_arc {N a : ℕ} : HasCutTests N a a (ArcAllowed N a) := by
  intro c
  exact ⟨inArc N a c, ⟨c, rfl⟩, c, a, le_refl a, le_refl a, rfl, Or.inl rfl⟩

lemma boundedArcFamily_arc {N a : ℕ} : BoundedArcFamily N a a (ArcAllowed N a) := by
  intro f ⟨u, hf⟩
  exact ⟨u, a, le_refl a, le_refl a, hf⟩

/-- General `r`-round polygon upper bound (`r ≥ 2`): for `0 < p`, `2 * p ≤ q`, `gcd(p, q) = 1`,
    `0 < L`, `k ≥ 3`, `3 * ⌈L / k⌉ ≤ p * L`, and `⌈L / k⌉ ≤ (K + 1)^(r - 1)`, there is a
    separating `r`-round strategy with budget `⌈q / 2⌉ * k + (r - 1) * K`. -/
theorem polygon_multi_round_upper {p q L k r K : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ q) (hL : 0 < L) (hk : 3 ≤ k) (hr : 2 ≤ r)
    (hcop : Nat.Coprime p q)
    (h3M : 3 * ((L + k - 1) / k) ≤ p * L)
    (hK : (L + k - 1) / k ≤ (K + 1) ^ (r - 1)) :
    ∃ S : Strategy (q * L) (ArcAllowed (q * L) (p * L)) r
            (((q + 1) / 2) * k + (r - 1) * K),
      Separates S := by
  have hq : 0 < q := by omega
  have ha0 : 0 < p * L := Nat.mul_pos hp hL
  have h2a : 2 * (p * L) ≤ q * L := by
    have := Nat.mul_le_mul_right L h2p
    linarith
  have haN : p * L < q * L := by omega
  set M := (L + k - 1) / k with hM_def
  have hM1 : 1 ≤ M := by
    by_contra h0
    have hM0 : (L + k - 1) / k = 0 := by omega
    have hdiv := Nat.div_add_mod (L + k - 1) k
    have hmod : (L + k - 1) % k < k := Nat.mod_lt _ (by omega)
    rw [hM0] at hdiv
    omega
  set u := r - 1
  have hru : u + 1 = r := by omega
  let first := polygonFirst p q L k hq hL (by omega)
  have hex := exists_multiRound_of_cover_and_gap
    (N := q * L) (wMin := p * L) (wMax := p * L) (covMax := p * L)
    (b := ((q + 1) / 2) * k) (u := u) (k := K) (G := M)
    (Allowed := ArcAllowed (q * L) (p * L))
    ha0 (le_refl _) haN (by omega) (by omega) hM1 (by omega) (by omega) hK
    hasCutTests_arc first (fun _ => p * L)
    (fun _ => ⟨le_refl _, le_refl _⟩)
    (fun i => ⟨first i, rfl⟩)
    (fun x => by
      rcases polygonFirst_cover hp hq hL hk hcop h3M x with ⟨idx, hidx⟩
      exact ⟨idx, le_refl _, hidx⟩)
    (fun x => polygonFirst_gap hq hL (by omega) hcop x)
  rw [hru] at hex
  exact hex

/-- Exact `r`-round polygon theorem (paper: "For `k ≥ 3`, `H = m k` and `N = q k H^(r - 1)`,
    the polygon cost is exactly `r * H - r + 1`"): LOWER BOUND with zero assumed gap or
    projected incidence hypotheses. -/
theorem multi_round_exact_polygon_lb {p q k r C : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ q) (hk : 3 ≤ k) (hr : 2 ≤ r)
    (S : Strategy (q * k * (((q + 1) / 2 * k) ^ (r - 1)))
                  (ArcAllowed (q * k * (((q + 1) / 2 * k) ^ (r - 1)))
                              (p * k * (((q + 1) / 2 * k) ^ (r - 1)))) r C)
    (hS : Separates S) :
    r * ((q + 1) / 2 * k) - r + 1 ≤ C := by
  let m : ℕ := (q + 1) / 2
  let H : ℕ := m * k
  let L : ℕ := k * H ^ (r - 1)
  let N : ℕ := q * k * H ^ (r - 1)
  let a : ℕ := p * k * H ^ (r - 1)
  change r * H - r + 1 ≤ C
  have hq : 0 < q := by omega
  have hm : 1 ≤ m := by dsimp only [m]; omega
  have hH : 3 ≤ H := by
    calc
      3 ≤ k := hk
      _ = 1 * k := (Nat.one_mul k).symm
      _ ≤ m * k := Nat.mul_le_mul_right k hm
  have hHpow : 1 ≤ H ^ (r - 1) := Nat.one_le_pow (r - 1) H (by omega)
  have ha0 : 0 < a := by
    dsimp only [a]
    exact Nat.mul_pos (Nat.mul_pos hp (by omega)) (by omega)
  have h2a : 2 * a ≤ N := by
    have hmul : 2 * p * (k * H ^ (r - 1)) ≤ q * (k * H ^ (r - 1)) :=
      Nat.mul_le_mul_right _ h2p
    dsimp only [a, N]
    nlinarith
  have haN : a < N := by omega
  have hqa : q * a = p * N := by dsimp only [a, N]; ring
  rcases multi_round_lb_from_strategy (N := N) (wMin := a) (wMax := a) (q := q) (p := p) (E := 0)
    ha0 (le_refl a) haN hq boundedArcFamily_arc
    (fun w hw1 hw2 => by
      have hwa : w = a := by omega
      rw [hwa, hqa]
      omega) S hS with
    ⟨b, s, hb1, hbs, hlb⟩
  by_contra hlt
  have hC_le : b + s + r - 1 < r * H := by omega
  -- Show `capF (r - 1) s < 3 * H^(r - 1) ≤ L ≤ a`, so the size conditions hold!
  set u := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  have hcap_lt : capF u s < 3 * H ^ u := by
    have h1 : u ^ u * capF u s ≤ (u + s) ^ u := capF_pow_le hu s
    have hus : u + s < r * H := by omega
    have h2 : (u + s) ^ u ≤ (r * H) ^ u := Nat.pow_le_pow_left (le_of_lt hus) u
    have h3 : r ^ u < 3 * u ^ u := by
      rw [← hru]
      exact pow_succ_lt_three_mul_pow hu
    have h4 : (r * H) ^ u < (3 * u ^ u) * H ^ u := by
      rw [Nat.mul_pow]
      exact Nat.mul_lt_mul_of_pos_right h3 hHpow
    have h5 : u ^ u * capF u s < u ^ u * (3 * H ^ u) := by
      calc
        u ^ u * capF u s ≤ (r * H) ^ u := le_trans h1 h2
        _ < (3 * u ^ u) * H ^ u := h4
        _ = u ^ u * (3 * H ^ u) := by ring
    exact Nat.lt_of_mul_lt_mul_left h5
  have hcap_le_L : capF u s ≤ L := by
    have h3k : 3 * H ^ u ≤ k * H ^ u := Nat.mul_le_mul_right _ hk
    have hLu : L = k * H ^ u := rfl
    rw [hLu]
    omega
  have hcap_le_a : capF u s ≤ a := by
    have h1 : L ≤ p * L := Nat.le_mul_of_pos_left L hp
    have haL : a = p * L := by dsimp only [a, L]; ring
    omega
  have hcap_le_Na : capF u s ≤ N - a := by omega
  have hqcap_le_N : q * capF u s ≤ N := by
    have hqL : q * L = N := by dsimp only [L, N]; ring
    have := Nat.mul_le_mul_left q hcap_le_L
    omega
  have hproj := (hlb hcap_le_a hcap_le_Na).2 hqcap_le_N
  simp only [Nat.add_zero] at hproj
  -- `N * m ≤ b * (q * capF u s)` simplifies to `H^r ≤ b * capF u s`.
  have hHr_le : H ^ r ≤ b * capF u s := by
    apply Nat.le_of_mul_le_mul_left _ hq
    have hEq : q * H ^ r = N * m := by
      have : H ^ r = H * H ^ u := by rw [← hru, pow_succ']
      rw [this]
      dsimp only [N, H, u]
      ring
    calc
      q * H ^ r = N * m := hEq
      _ ≤ b * (q * capF u s) := hproj
      _ = q * (b * capF u s) := by ring
  have hamgm := r_round_am_gm_nat hr b s
  have hpow_le : (r * H) ^ r ≤ (b + s + r - 1) ^ r := by
    rw [Nat.mul_pow]
    exact le_trans (Nat.mul_le_mul_left (r ^ r) hHr_le) hamgm
  have hpow_lt : (b + s + r - 1) ^ r < (r * H) ^ r :=
    Nat.pow_lt_pow_left hC_le (by omega)
  omega

/-- Exact `r`-round polygon theorem: MATCHING UPPER BOUND of cost `r * H - r + 1`. -/
theorem multi_round_exact_polygon_ub {p q k r : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ q) (hk : 3 ≤ k) (hr : 2 ≤ r) (hcop : Nat.Coprime p q) :
    ∃ S : Strategy (q * k * (((q + 1) / 2 * k) ^ (r - 1)))
                   (ArcAllowed (q * k * (((q + 1) / 2 * k) ^ (r - 1)))
                               (p * k * (((q + 1) / 2 * k) ^ (r - 1))))
                   r (r * ((q + 1) / 2 * k) - r + 1),
      Separates S := by
  set m := (q + 1) / 2
  set H := m * k
  set L := k * H ^ (r - 1)
  have hq : 0 < q := by omega
  have hm : 1 ≤ m := by dsimp only [m]; omega
  have hH : 3 ≤ H := by dsimp only [H]; nlinarith
  have hHpow : 1 ≤ H ^ (r - 1) := Nat.one_le_pow (r - 1) H (by omega)
  have hL : 0 < L := by dsimp only [L]; exact Nat.mul_pos (by omega) hHpow
  have hM : (L + k - 1) / k = H ^ (r - 1) := by
    have hdiv := Nat.div_add_mod (L + k - 1) k
    have hmod : (L + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have hLk : L + k - 1 + 1 = k * H ^ (r - 1) + k := by dsimp only [L]; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (L + k - 1) / k + 1 ≤ H ^ (r - 1) := hlt
      nlinarith
    · have hmul : k * (H ^ (r - 1) + 1) ≤ k * ((L + k - 1) / k) := Nat.mul_le_mul_left k hgt
      have hexp : k * (H ^ (r - 1) + 1) = k * H ^ (r - 1) + k := by ring
      omega
  have h3M : 3 * ((L + k - 1) / k) ≤ p * L := by
    rw [hM]
    have h1 : 3 * H ^ (r - 1) ≤ k * H ^ (r - 1) := Nat.mul_le_mul_right _ hk
    have h2 : k * H ^ (r - 1) ≤ p * (k * H ^ (r - 1)) := Nat.le_mul_of_pos_left _ hp
    dsimp only [L]
    nlinarith
  have hK : (L + k - 1) / k ≤ ((H - 1) + 1) ^ (r - 1) := by
    rw [hM]
    have : H - 1 + 1 = H := by omega
    rw [this]
  have hup := polygon_multi_round_upper hp h2p hL hk hr hcop h3M hK
  have hN_eq : q * L = q * k * H ^ (r - 1) := by dsimp only [L]; ring
  have ha_eq : p * L = p * k * H ^ (r - 1) := by dsimp only [L]; ring
  have hbud_eq : m * k + (r - 1) * (H - 1) = r * H - r + 1 := by
    have hH1 : 1 ≤ H := by omega
    have h1 : (r - 1) * (H - 1) + (r - 1) = (r - 1) * H := by
      have : (H - 1) + 1 = H := by omega
      calc
        (r - 1) * (H - 1) + (r - 1) = (r - 1) * ((H - 1) + 1) := by ring
        _ = (r - 1) * H := by rw [this]
    have h2 : H + (r - 1) * H = r * H := by
      have : 1 + (r - 1) = r := by omega
      calc
        H + (r - 1) * H = (1 + (r - 1)) * H := by ring
        _ = r * H := by rw [this]
    have h3 : r ≤ r * H := Nat.le_mul_of_pos_right r (by omega)
    dsimp only [H] at h1 h2 h3 ⊢
    omega
  rw [hN_eq, ha_eq, hbud_eq] at hup
  exact hup

/-! ## Optimal Cost Definition & Asymptotic Law `P_r = r * (A * N)^(1/r) + O_{q, r}(1)` -/

/-- Trivial 1-round separating strategy asking all `N` cyclic arcs (when `0 < a < N`),
    ensuring the optimal cost `polyCost` is well-defined. -/
theorem exists_trivial_polygon_strategy {N a r : ℕ} (ha0 : 0 < a) (haN : a < N) (hr : 1 ≤ r) :
    ∃ S : Strategy N (ArcAllowed N a) r N, Separates S := by
  have hN : 0 < N := by omega
  cases r with
  | zero => omega
  | succ u =>
    refine ⟨Strategy.ask N (le_refl N) (fun i => inArc N a i) (fun i => ⟨i, rfl⟩)
      (fun _ => Strategy.done u (N - N)), ?_⟩
    intro x y hne
    left
    set d := (y.val + N - x.val) % N
    have hd_lt : d < N := Nat.mod_lt _ hN
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      apply hne
      have := shiftV_distMod hN x y
      rw [show (y.val + N - x.val) % N = 0 from hd0, shiftV_zero] at this
      exact this
    by_cases hda : d < a
    -- Ask arc starting at `u = (y + N - a) % N`: `y` is just outside (`dist = a`), `x` inside (`a -
    -- d`).
    · let u_q : Fin N := ⟨(y.val + N - a) % N, Nat.mod_lt _ hN⟩
      refine ⟨u_q, ?_⟩
      have hrec : ∀ z : Fin N, (u_q.val + (z.val + N - u_q.val) % N) % N = z.val := by
        intro z
        rw [add_mod_right_eq]
        have : u_q.val + (z.val + N - u_q.val) = z.val + N := by have := u_q.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
      have hy_dist : (y.val + N - u_q.val) % N = a := by
        have h2 : (u_q.val + a) % N = y.val := by
          change ((y.val + N - a) % N + a) % N = y.val
          rw [mod_add_left_eq]
          have : y.val + N - a + a = y.val + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
        exact mod_add_cancel (Nat.mod_lt _ hN) haN ((hrec y).trans h2.symm)
      have hx_dist : (x.val + N - u_q.val) % N = a - d := by
        have h2 : (u_q.val + (a - d)) % N = x.val := by
          have hy_eq : (x.val + d) % N = y.val := congrArg Fin.val (shiftV_distMod hN x y)
          have h3 : (d + (u_q.val + (a - d)) % N) % N = (d + x.val) % N := by
            rw [add_mod_right_eq]
            have heq : d + (u_q.val + (a - d)) = u_q.val + a := by omega
            rw [heq]
            have : (u_q.val + a) % N = y.val := by
              change ((y.val + N - a) % N + a) % N = y.val
              rw [mod_add_left_eq]
              have : y.val + N - a + a = y.val + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
            rw [this, ← hy_eq, Nat.add_comm]
          exact mod_add_cancel (Nat.mod_lt _ hN) x.isLt h3
        exact mod_add_cancel (Nat.mod_lt _ hN) (by omega) ((hrec x).trans h2.symm)
      unfold inArc
      dsimp only
      rw [hx_dist, hy_dist]
      simp [show a - d < a by omega]
    · refine ⟨x, ?_⟩
      unfold inArc
      have hx0 : (x.val + N - x.val) % N = 0 := by
        have : x.val + N - x.val = N := by have := x.isLt; omega
        rw [this, Nat.mod_self]
      dsimp only
      rw [hx0]
      simp [ha0, show ¬ ((y.val + N - x.val) % N < a) from hda]

/-- Optimal worst-case cost `P_r(N, a)` for `r`-round cyclic-arc search on `Fin N`
with width `a`. -/
noncomputable def polyCost (r N a : ℕ) : ℕ :=
  open Classical in
  if h : ∃ C : ℕ, ∃ S : Strategy N (ArcAllowed N a) r C, Separates S then
    Nat.find h
  else
    0

lemma polyCost_spec {r N a : ℕ} (ha0 : 0 < a) (haN : a < N) (hr : 1 ≤ r) :
    ∃ S : Strategy N (ArcAllowed N a) r (polyCost r N a), Separates S := by
  classical
  have hex : ∃ C : ℕ, ∃ S : Strategy N (ArcAllowed N a) r C, Separates S :=
    ⟨N, exists_trivial_polygon_strategy ha0 haN hr⟩
  unfold polyCost
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

lemma polyCost_le {r N a C : ℕ} (S : Strategy N (ArcAllowed N a) r C) (hS : Separates S) :
    polyCost r N a ≤ C := by
  classical
  have hex : ∃ C' : ℕ, ∃ S' : Strategy N (ArcAllowed N a) r C', Separates S' := ⟨C, S, hS⟩
  unfold polyCost
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨S, hS⟩

private lemma pow_add_one_le_add_one_pow {X : ℝ} (hX : 0 ≤ X) :
    ∀ {u : ℕ}, 1 ≤ u → X ^ u + 1 ≤ (X + 1) ^ u
  | 0, hu => by omega
  | 1, _ => by simp
  | u + 2, _ => by
      have ih := pow_add_one_le_add_one_pow hX (u := u + 1) (by omega)
      have hmul : (X ^ (u + 1) + 1) * (X + 1) ≤ (X + 1) ^ (u + 1) * (X + 1) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hXpow : 0 ≤ X ^ (u + 1) := pow_nonneg hX (u + 1)
      calc
        X ^ (u + 2) + 1 = X ^ (u + 1) * X + 1 := by rw [pow_succ]
        _ ≤ X ^ (u + 1) * X + X ^ (u + 1) + X + 1 := by linarith
        _ = (X ^ (u + 1) + 1) * (X + 1) := by ring
        _ ≤ (X + 1) ^ (u + 1) * (X + 1) := hmul
        _ = (X + 1) ^ (u + 2) := (pow_succ (X + 1) (u + 1)).symm

private lemma polygon_asymptotic_ub {p q r L : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ q) (hr : 2 ≤ r) (hcop : Nat.Coprime p q) (hL : 0 < L)
    {X : ℝ} (hX_nn : 0 ≤ X) (hX_pow : X ^ r = (((q + 1) / 2 : ℕ) : ℝ) * (L : ℝ))
    (hX_ge_1 : (1 : ℝ) ≤ X)
    (hX_ge_6m : 6 * (((q + 1) / 2 : ℕ) : ℝ) + 2 * (r : ℝ) + 2 ≤ X) :
    (polyCost r (q * L) (p * L) : ℝ) ≤ (r : ℝ) * X + ((((q + 1) / 2 : ℕ) : ℝ) + (r : ℝ)) := by
  set m : ℕ := (q + 1) / 2
  have hm : 1 ≤ m := by dsimp only [m]; omega
  set u := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  set k : ℕ := Nat.ceil (X / (m : ℝ))
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk_ge_real : X / (m : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt_real : (k : ℝ) < X / (m : ℝ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hX_nn (le_of_lt hmpos))
  have hmk_ge : X ≤ (m : ℝ) * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hk_ge_real (le_of_lt hmpos)
    have heq : (m : ℝ) * (X / (m : ℝ)) = X := by field_simp [ne_of_gt hmpos]
    rwa [heq] at hmul
  have hmk_lt : (m : ℝ) * (k : ℝ) < X + (m : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hk_lt_real hmpos
    have hEq : (m : ℝ) * (X / (m : ℝ) + 1) = X + (m : ℝ) := by field_simp [ne_of_gt hmpos]
    rwa [hEq] at hmul
  have hk3 : 3 ≤ k := by
    have h3m : (m : ℝ) * 3 ≤ (m : ℝ) * (k : ℝ) := by
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [hX_ge_6m, hmk_ge, hmpos, hr_nn]
    exact_mod_cast le_of_mul_le_mul_left h3m hmpos
  set M := (L + k - 1) / k
  have hM_le_real : (M : ℝ) ≤ X ^ u + 1 := by
    have hdiv := Nat.div_add_mod (L + k - 1) k
    have hM_mul : (k : ℝ) * (M : ℝ) ≤ (L : ℝ) + (k : ℝ) := by
      have hnat : k * M ≤ L + k := by dsimp only [M]; omega
      exact_mod_cast hnat
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hL_le : (L : ℝ) ≤ (k : ℝ) * X ^ u := by
      have hmL : (m : ℝ) * (L : ℝ) = X * X ^ u := by rw [← hX_pow, ← hru, pow_succ']
      have hle_m : (m : ℝ) * (L : ℝ) ≤ (m : ℝ) * ((k : ℝ) * X ^ u) := by
        calc
          (m : ℝ) * (L : ℝ) = X * X ^ u := hmL
          _ ≤ ((m : ℝ) * (k : ℝ)) * X ^ u :=
              mul_le_mul_of_nonneg_right hmk_ge (pow_nonneg hX_nn u)
          _ = (m : ℝ) * ((k : ℝ) * X ^ u) := by ring
      exact le_of_mul_le_mul_left hle_m hmpos
    exact le_of_mul_le_mul_left (by rw [mul_add, mul_one]; linarith only [hM_mul, hL_le]) hkpos
  have h3M : 3 * M ≤ p * L := by
    have h3M_R : 3 * (M : ℝ) ≤ (L : ℝ) := by
      have hX_pow_u : (m : ℝ) * (L : ℝ) = X * X ^ u := by rw [← hX_pow, ← hru, pow_succ']
      have hX_u_ge1 : (1 : ℝ) ≤ X ^ u := by
        simpa using pow_le_pow_nn (by norm_num : (0 : ℝ) ≤ 1) hX_ge_1 u
      have h1 : 3 * (M : ℝ) ≤ 6 * X ^ u := by linarith only [hM_le_real, hX_u_ge1]
      have h6m : 6 * (m : ℝ) ≤ X := by
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith only [hX_ge_6m, hr_nn]
      have h2 : 6 * (m : ℝ) * X ^ u ≤ X * X ^ u :=
        mul_le_mul_of_nonneg_right h6m (pow_nonneg hX_nn u)
      have h3 : (m : ℝ) * (3 * (M : ℝ)) ≤ (m : ℝ) * (L : ℝ) := by
        calc
          (m : ℝ) * (3 * (M : ℝ)) ≤ (m : ℝ) * (6 * X ^ u) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hmpos)
          _ = 6 * (m : ℝ) * X ^ u := by ring
          _ ≤ X * X ^ u := h2
          _ = (m : ℝ) * (L : ℝ) := hX_pow_u.symm
      exact le_of_mul_le_mul_left h3 hmpos
    have h3M_L : 3 * M ≤ L := by exact_mod_cast h3M_R
    have hLpL : L ≤ p * L := Nat.le_mul_of_pos_left L hp
    omega
  set K : ℕ := Nat.ceil (X + 1) - 1
  have hceil_pos : 1 ≤ Nat.ceil (X + 1) := by
    have h1 := Nat.le_ceil (X + 1)
    exact_mod_cast (show (1 : ℝ) ≤ (Nat.ceil (X + 1) : ℝ) by linarith only [h1, hX_ge_1])
  have hK1_eq : K + 1 = Nat.ceil (X + 1) := by dsimp only [K]; omega
  have hK1_ge : X + 1 ≤ ((K + 1 : ℕ) : ℝ) := by rw [hK1_eq]; exact Nat.le_ceil _
  have hK_lt : (K : ℝ) < X + 1 := by
    have hceil_lt : (Nat.ceil (X + 1) : ℝ) < (X + 1) + 1 :=
      Nat.ceil_lt_add_one (by linarith only [hX_nn])
    have : ((K : ℕ) : ℝ) + 1 = (Nat.ceil (X + 1) : ℝ) := by exact_mod_cast hK1_eq
    linarith only [hceil_lt, this]
  have hMK : M ≤ (K + 1) ^ u := by
    have hR : (M : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ u := by
      calc
        (M : ℝ) ≤ X ^ u + 1 := hM_le_real
        _ ≤ (X + 1) ^ u := pow_add_one_le_add_one_pow hX_nn hu
        _ ≤ ((K + 1 : ℕ) : ℝ) ^ u := pow_le_pow_nn (by linarith only [hX_nn]) hK1_ge u
    exact_mod_cast hR
  rcases polygon_multi_round_upper hp h2p hL hk3 hr hcop h3M hMK with ⟨S_up, hS_up⟩
  have hR : (polyCost r (q * L) (p * L) : ℝ) ≤ (m : ℝ) * (k : ℝ) + (u : ℝ) * (K : ℝ) := by
    exact_mod_cast polyCost_le S_up hS_up
  have huR : (u : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hru
  have huK : (u : ℝ) * (K : ℝ) ≤ (u : ℝ) * (X + 1) :=
    mul_le_mul_of_nonneg_left (le_of_lt hK_lt) (Nat.cast_nonneg u)
  have hsum : X + (m : ℝ) + (u : ℝ) * (X + 1) = ((u : ℝ) + 1) * X + ((m : ℝ) + (u : ℝ)) := by ring
  rw [huR] at hsum
  linarith only [hR, hmk_lt, huK, hsum, huR]

private lemma polygon_asymptotic_lb {p q r L : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ q) (hr : 2 ≤ r) (hL : 0 < L)
    {A X : ℝ}
    (hAN_eq : A * ((q * L : ℕ) : ℝ) = ((((q + 1) / 2 * L : ℕ) : ℝ)))
    (hAN_nn : 0 ≤ A * ((q * L : ℕ) : ℝ)) (hX_def : X = (A * ((q * L : ℕ) : ℝ)) ^ (1 / (r : ℝ)))
    (hX_nn : 0 ≤ X) (hX_pow : X ^ r = (((q + 1) / 2 : ℕ) : ℝ) * (L : ℝ))
    (hX_ge_6m : 6 * (((q + 1) / 2 : ℕ) : ℝ) + 2 * (r : ℝ) + 2 ≤ X)
    (hX_ge_lb : (((q + 1) / 2 : ℕ) : ℝ) * (2 * (r : ℝ)) ^ (r - 1) ≤ X)
    (hcost_ub : (polyCost r (q * L) (p * L) : ℝ) ≤
      (r : ℝ) * X + ((((q + 1) / 2 : ℕ) : ℝ) + (r : ℝ))) :
    (r : ℝ) * X - ((r - 1 : ℕ) : ℝ) ≤ (polyCost r (q * L) (p * L) : ℝ) := by
  set m : ℕ := (q + 1) / 2
  have hq : 0 < q := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp only [m]; omega)
  set u := r - 1
  have hu : 1 ≤ u := by omega
  have hru : u + 1 = r := by omega
  set N := q * L
  set a := p * L
  have ha0 : 0 < a := Nat.mul_pos hp hL
  have h2a : 2 * a ≤ N := by
    calc
      2 * a = 2 * p * L := by dsimp only [a]; ring
      _ ≤ q * L := Nat.mul_le_mul_right L h2p
  have haN : a < N := by omega
  rcases polyCost_spec ha0 haN (by omega : 1 ≤ r) with ⟨S_opt, hS_opt⟩
  have hqa : q * a = p * N := by dsimp only [a, N]; ring
  rcases multi_round_lb_from_strategy (wMin := a) (wMax := a) (q := q) (p := p) (E := 0)
    ha0 (le_refl a) haN hq boundedArcFamily_arc
    (fun w hw1 hw2 => by
      have hwa : w = a := by omega
      rw [hwa, hqa]
      omega) S_opt hS_opt with
    ⟨b, s, _, hbs, hlb⟩
  have hcap_le_L : capF u s ≤ L := by
    have hcap_pow : (u : ℝ) ^ u * (capF u s : ℝ) ≤ ((u + s : ℕ) : ℝ) ^ u := by
      exact_mod_cast capF_pow_le hu s
    have hus_le : ((u + s : ℕ) : ℝ) ≤ (2 * (r : ℝ)) * X := by
      have hs_le : (s : ℝ) ≤ (polyCost r N a : ℝ) := by
        exact_mod_cast (show s ≤ polyCost r N a by omega)
      have huR : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show u ≤ r by omega)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      have hX_le_rX : X ≤ (r : ℝ) * X := by
        calc
          X = 1 * X := (one_mul X).symm
          _ ≤ (r : ℝ) * X := mul_le_mul_of_nonneg_right hr1 hX_nn
      have h2rX : (2 * (r : ℝ)) * X = (r : ℝ) * X + (r : ℝ) * X := by ring
      push_cast
      linarith only [hs_le, hcost_ub, huR, hX_ge_6m, hmpos, hX_le_rX, h2rX]
    have hpow1 : ((u + s : ℕ) : ℝ) ^ u ≤ ((2 * (r : ℝ)) * X) ^ u :=
      pow_le_pow_nn (Nat.cast_nonneg _) hus_le u
    have h2r_le : ((2 * (r : ℝ)) * X) ^ u ≤ (L : ℝ) := by
      rw [mul_pow]
      have hX_pow_u : (m : ℝ) * (L : ℝ) = X * X ^ u := by rw [← hX_pow, ← hru, pow_succ']
      have hmul := mul_le_mul_of_nonneg_right hX_ge_lb (pow_nonneg hX_nn u)
      have hle_m : (m : ℝ) * ((2 * (r : ℝ)) ^ u * X ^ u) ≤ (m : ℝ) * (L : ℝ) := by
        rw [← mul_assoc]; exact hmul.trans_eq hX_pow_u.symm
      exact le_of_mul_le_mul_left hle_m hmpos
    have hu_pow_ge1 : (1 : ℝ) ≤ (u : ℝ) ^ u := by
      have h1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      simpa using pow_le_pow_nn (by norm_num : (0 : ℝ) ≤ 1) h1 u
    have hcap_R : (capF u s : ℝ) ≤ (L : ℝ) := by
      calc
        (capF u s : ℝ) = 1 * (capF u s : ℝ) := (one_mul _).symm
        _ ≤ (u : ℝ) ^ u * (capF u s : ℝ) :=
          mul_le_mul_of_nonneg_right hu_pow_ge1 (Nat.cast_nonneg _)
        _ ≤ ((u + s : ℕ) : ℝ) ^ u := hcap_pow
        _ ≤ ((2 * (r : ℝ)) * X) ^ u := hpow1
        _ ≤ (L : ℝ) := h2r_le
    exact_mod_cast hcap_R
  have hcap_le_a : capF u s ≤ a := by
    have h1 : L ≤ p * L := Nat.le_mul_of_pos_left L hp
    dsimp only [a]; omega
  have hcap_le_Na : capF u s ≤ N - a := by omega
  have hproj := (hlb hcap_le_a hcap_le_Na).2 (Nat.mul_le_mul_left q hcap_le_L)
  simp only [Nat.add_zero] at hproj
  have hAN_le : A * (N : ℝ) ≤ (b : ℝ) * (capF u s : ℝ) := by
    have hR : (N : ℝ) * (m : ℝ) ≤ (b : ℝ) * ((q : ℝ) * (capF u s : ℝ)) := by exact_mod_cast hproj
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hqAN : (q : ℝ) * (A * (N : ℝ)) = (N : ℝ) * (m : ℝ) := by
      rw [hAN_eq]; dsimp only [N]; push_cast; ring
    have hle_q : (q : ℝ) * (A * (N : ℝ)) ≤ (q : ℝ) * ((b : ℝ) * (capF u s : ℝ)) := by
      rw [hqAN]; linarith only [hR, show (b : ℝ) * ((q : ℝ) * (capF u s : ℝ)) =
        (q : ℝ) * ((b : ℝ) * (capF u s : ℝ)) by ring]
    exact le_of_mul_le_mul_left hle_q hqpos
  have hcost_lb := r_round_am_gm_real hr hAN_nn hAN_le
  have hbs_R : (b + s : ℝ) = (polyCost r N a : ℝ) := by exact_mod_cast hbs
  rw [hbs_R, ← hX_def] at hcost_lb
  exact hcost_lb

/-- Equation `(poly)` from the manuscript: for fixed `r ≥ 2`, `0 < p`, `2 * p ≤ q`,
    `gcd(p, q) = 1`, `m = ⌈q/2⌉`, `A = m / q`,
    `P_r(q * L, p * L) = r * (A * (q * L))^(1/r) + O_{q, r}(1)`. -/
theorem polygon_asymptotic_poly {p q r : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ q) (hr : 2 ≤ r) (hcop : Nat.Coprime p q) :
    let m : ℕ := (q + 1) / 2
    let A : ℝ := (m : ℝ) / (q : ℝ)
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      |(polyCost r (q * L) (p * L) : ℝ) - (r : ℝ) * (A * ((q * L : ℕ) : ℝ)) ^ (1 / (r : ℝ))| ≤ C :=
        by
  intro m A
  have hm : 1 ≤ m := by dsimp only [m]; omega
  set u := r - 1
  set C_const : ℝ := (m : ℝ) + (r : ℝ) + 1
  set X₀ : ℕ := max (6 * m + 2 * r + 2) (m * (2 * r) ^ u + 1)
  refine ⟨C_const, X₀ ^ r + 1, ?_⟩
  intro L hL0
  have hL : 0 < L := by
    have : 1 ≤ X₀ ^ r + 1 := by omega
    omega
  set N := q * L
  have hAN_eq : A * (N : ℝ) = ((m * L : ℕ) : ℝ) := by
    dsimp only [A, N]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    push_cast
    field_simp [hq0]
  set X : ℝ := (A * (N : ℝ)) ^ (1 / (r : ℝ))
  have hAN_nn : 0 ≤ A * (N : ℝ) := by rw [hAN_eq]; exact Nat.cast_nonneg _
  have hX_nn : 0 ≤ X := Real.rpow_nonneg hAN_nn _
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hX_pow : X ^ r = (m : ℝ) * (L : ℝ) := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hAN_nn, one_div_mul_cancel (ne_of_gt hrpos),
        Real.rpow_one, hAN_eq]
    push_cast; ring
  have hX_ge : (X₀ : ℝ) ≤ X := by
    apply le_of_pow_le_pow_nn (by omega : 1 ≤ r) (Nat.cast_nonneg X₀) hX_nn
    rw [hX_pow]
    have hL_ge : ((X₀ ^ r : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show X₀ ^ r ≤ L by omega)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at hL_ge
    calc
      (X₀ : ℝ) ^ r ≤ (L : ℝ) := hL_ge
      _ = 1 * (L : ℝ) := (one_mul _).symm
      _ ≤ (m : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg L)
  have hX_ge_1 : (1 : ℝ) ≤ X :=
    le_trans (by exact_mod_cast (show 1 ≤ X₀ by dsimp only [X₀]; omega)) hX_ge
  have hX_ge_6m : (6 * (m : ℝ) + 2 * (r : ℝ) + 2) ≤ X :=
    le_trans (by exact_mod_cast (le_max_left (6 * m + 2 * r + 2) (m * (2 * r) ^ u + 1))) hX_ge
  have hX_ge_lb : ((m : ℝ) * (2 * (r : ℝ)) ^ u) ≤ X := by
    have : m * (2 * r) ^ u ≤ X₀ := by
      have := le_max_right (6 * m + 2 * r + 2) (m * (2 * r) ^ u + 1); omega
    have hR : ((m * (2 * r) ^ u : ℕ) : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast this
    push_cast at hR
    exact le_trans hR hX_ge
  have hcost_ub := polygon_asymptotic_ub hp h2p hr hcop hL hX_nn hX_pow hX_ge_1 hX_ge_6m
  have hcost_lb := polygon_asymptotic_lb hp h2p hr hL hAN_eq hAN_nn rfl hX_nn hX_pow
    hX_ge_6m hX_ge_lb hcost_ub
  have huR_le : ((r - 1 : ℕ) : ℝ) ≤ C_const := by
    dsimp only [C_const]
    have hr1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show r - 1 ≤ r by omega)
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith only [hr1, hm0]
  change |(polyCost r N (p * L) : ℝ) - (r : ℝ) * X| ≤ C_const
  rw [abs_le]
  constructor
  · linarith only [hcost_lb, huR_le]
  · dsimp only [C_const]
    linarith only [hcost_ub]

end CircleMultiRound


end

end Papers.circle_search
