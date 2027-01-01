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

public import Papers.bell_setting_bound.StrengtheningDimension1

/-!
# StrengtheningDimension

Part of the Lean 4 formalization of `other/bell-setting-bound` (Hexagon `2612.03323v1`).
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-! ### Section 3: Near-Tightness Within Diagonal Mixtures (Proposition 17) -/

private lemma sum_comm_pair_dim {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) :
    (∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, f i j k) = ∑ j : ι₂, ∑ k : ι₃, ∑ i : ι₁, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma evalSubBell_convexComb_det_univ
    {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (S : Finset (Fin K)) (yStar : S) (c : S → ℝ) (u : S → Fin X → Fin A → ℝ)
    (q : Behavior X A K B)
    (μ : (Fin X → Fin A) → (↥(Finset.univ : Finset (Fin K)) → Fin B) → ℝ)
    (hμ_sum : ∑ α, ∑ β, μ α β = 1)
    (hq_eq : ∀ a b x y, q a b x y = ∑ α, ∑ β, μ α β * detBehaviorOn Finset.univ α β a b x y) :
    evalSubBell S yStar 1 (fun _ _ => 0) c u q =
      ∑ α, ∑ β, μ α β *
        evalSubBell S yStar 1 (fun _ _ => 0) c u
          (detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩)) := by
  have hdet_eq : ∀ (α : Fin X → Fin A) (β : ↥(Finset.univ : Finset (Fin K)) → Fin B)
      (a : Fin A) (b : Fin B) (x : Fin X) (y : S),
      detBehaviorOn Finset.univ α β a b x y.val =
        detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩) a b x y.val := by
    intro α β a b x y
    unfold detBehaviorOn
    rw [dite_eq_left (Finset.mem_univ y.val), dite_eq_left y.property]
  have hqS : ∀ a b x (y : S),
      q a b x y.val =
        ∑ α, ∑ β, μ α β *
          detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩) a b x y.val := by
    intro a b x y
    rw [hq_eq]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hdet_eq]
  have h1 : (1 : ℝ) = ∑ α, ∑ β, μ α β * (1 : ℝ) := by
    simp_rw [mul_one, hμ_sum]
  have h2 :
      (∑ y : S, c y * ∑ a : Fin A, ∑ b : PosFin B, q a b.val 0 y.val) =
      ∑ α, ∑ β, μ α β * ∑ y : S, c y * ∑ a : Fin A, ∑ b : PosFin B,
        detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩) a b.val 0 y.val := by
    simp_rw [hqS, Finset.mul_sum]
    calc
      _ = ∑ y : S, ∑ a : Fin A, ∑ α, ∑ β, ∑ b : PosFin B,
            c y * (μ α β *
              detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩) a b.val 0 y.val) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_comm_pair_dim _
      _ = ∑ y : S, ∑ α, ∑ β, ∑ a : Fin A, ∑ b : PosFin B,
            c y * (μ α β *
              detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩) a b.val 0 y.val) :=
          Finset.sum_congr rfl fun _ _ => sum_comm_pair_dim _
      _ = ∑ α, ∑ β, ∑ y : S, ∑ a : Fin A, ∑ b : PosFin B,
            μ α β * (c y *
              detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩) a b.val 0 y.val) := by
          rw [sum_comm_pair_dim]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have h3 :
      (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B, u y x a.val * q a.val b.val x y.val) =
      ∑ α, ∑ β, μ α β * ∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
        u y x a.val *
          detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩) a.val b.val x y.val := by
    simp_rw [hqS, Finset.mul_sum]
    calc
      _ = ∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ α, ∑ β, ∑ b : PosFin B,
            u y x a.val * (μ α β *
              detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩) a.val b.val x y.val) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => sum_comm_pair_dim _
      _ = ∑ x : Fin X, ∑ y : S, ∑ α, ∑ β, ∑ a : PosFin A, ∑ b : PosFin B,
            u y x a.val * (μ α β *
              detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩) a.val b.val x y.val) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_comm_pair_dim _
      _ = ∑ x : Fin X, ∑ α, ∑ β, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
            u y x a.val * (μ α β *
              detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩) a.val b.val x y.val) :=
          Finset.sum_congr rfl fun _ _ => sum_comm_pair_dim _
      _ = ∑ α, ∑ β, ∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B,
            μ α β * (u y x a.val *
              detBehaviorOn S α (fun y : S => β ⟨y.val, Finset.mem_univ _⟩)
                a.val b.val x y.val) := by
          rw [sum_comm_pair_dim]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [evalSubBell, zero_mul, Finset.sum_const_zero, add_zero]
  conv_lhs => rw [h1, h2, h3]
  simp_rw [← Finset.sum_add_distrib, ← mul_add]

/-- **Proposition 17 (the paper):** For `X ≥ 3, A ≥ 2, B ≥ 2`, if any cell
`C_* ∉ {L₁, L₂, C₀}` receives zero weight in a facet behavior `q` (a convex combination of
saturating vertices in `W_{[K]}`), then `(1 - λ) q + λ p_Q` is nonlocal on `S = [K] \ {C_*}`
for every `λ > 0`. -/
theorem prop17_diag_near_tight {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    [NeZero (settingBound X A)] (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (Cstar : SettingMulti X A hX hA)
    (hL1 : Cstar ≠ Sum.inl ⟨1, by omega⟩)
    (hL2 : Cstar ≠ Sum.inl ⟨2, by omega⟩)
    (hC0 : Cstar ≠ Sum.inr (zeroUncovered hX hA))
    {q : Behavior X A (settingBound X A) B}
    (hq : ∃ μ : (Fin X → Fin A) → (↥(Finset.univ : Finset (Fin (settingBound X A))) → Fin B) → ℝ,
      (∀ α β, 0 ≤ μ α β) ∧
      (∑ α, ∑ β, μ α β = 1) ∧
      (∀ α β, (¬ ∀ y : (Finset.univ : Finset (Fin (settingBound X A))),
        β y ∈ minSet (B := B) (facetFamilyMulti X A hX hA) y.val α) → μ α β = 0) ∧
      (∀ α β, memCell hX hA Cstar α → μ α β = 0) ∧
      ∀ a b x y, q a b x y = ∑ α, ∑ β, μ α β * detBehaviorOn Finset.univ α β a b x y)
    {lam : ℝ} (hlam_pos : 0 < lam) :
    ¬ IsLocalOn (Finset.univ.erase (equivMulti hX hA Cstar))
      (mixBehavior q (pQMulti X A B hX hA hB) lam) := by
  intro hloc
  let e := equivMulti hX hA
  let y0 : Fin (settingBound X A) := e Cstar
  set S : Finset (Fin (settingBound X A)) := Finset.univ.erase y0
  let yStar : S := ⟨e (Sum.inr (zeroUncovered hX hA)),
    Finset.mem_erase.mpr ⟨fun h => hC0 (e.injective h).symm, Finset.mem_univ _⟩⟩
  let F := facetFamilyMulti X A hX hA
  -- Truncated Bell functional `Ft_S` on `S`: `h₀ = 1`, `hx = 0`, `c y = F.c y.1`, `u y = F.u y.1`
  have hdet_S : ∀ α : Fin X → Fin A,
      (1 + ∑ x : Fin X, (0 : ℝ)) +
        ∑ y : S, min 0 (F.c y.val + ∑ x : Fin X, F.u y.val x (α x)) =
      if memCell hX hA Cstar α then 1 else 0 := by
    intro α
    simp only [Finset.sum_const_zero, add_zero]
    have hsum_full : (∑ y : Fin (settingBound X A), min 0 (F.ell y α)) = -1 := by
      have hg := F.g_eq α
      have hg1 : F.g₀ + ∑ x : Fin X, F.gx x (α x) = 1 := by simp [F, facetFamilyMulti]
      linarith
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun y : Fin (settingBound X A) => min 0 (F.ell y α)) (Finset.mem_univ y0)
    have hS_eq : (∑ y : S, min 0 (F.c y.val + ∑ x : Fin X, F.u y.val x (α x))) =
        ∑ y ∈ S, min 0 (F.ell y α) := by
      have hrew : (∑ y : S, min 0 (F.c y.val + ∑ x : Fin X, F.u y.val x (α x))) =
          ∑ y : S, min 0 (F.ell y.val α) :=
        Finset.sum_congr rfl fun y _ => by rw [← F.ell_eq y.val α]
      rw [hrew, Finset.sum_coe_sort S (fun y => min 0 (F.ell y α))]
    rw [hS_eq]
    have hy0_min : min 0 (F.ell y0 α) = if memCell hX hA Cstar α then (-1 : ℝ) else 0 := by
      simp only [F, facetFamilyMulti, y0, e, Equiv.symm_apply_apply]
      exact min_ellMultiRaw hX hA Cstar α
    rw [hy0_min] at hsplit
    by_cases hm : memCell hX hA Cstar α <;> simp only [hm, ↓reduceIte] at hsplit ⊢ <;> linarith
  have hnonneg := evalSubBell_nonneg_of_isLocalOn yStar (h₀ := 1) (hx := fun _ _ => 0)
    (fun _ => rfl) (c := fun y => F.c y.val) (u := fun y => F.u y.val) (fun y x => F.u_zero y.val x)
    (fun α => by rw [hdet_S α]; split_ifs <;> norm_num) hloc
  rw [evalSubBell_convexComb] at hnonneg
  -- 1. `evalSubBell ... q = 0`
  have hq_val :
      evalSubBell S yStar 1 (fun _ _ => 0) (fun y => F.c y.val) (fun y => F.u y.val) q = 0 := by
    rcases hq with ⟨μ, _, hμ_sum, hμ_sat, hμ_C, hq_eq⟩
    rw [evalSubBell_convexComb_det_univ S yStar (fun y => F.c y.val) (fun y => F.u y.val) q μ
      hμ_sum hq_eq]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    rcases Classical.em (∀ y : (Finset.univ : Finset (Fin (settingBound X A))),
        β y ∈ minSet (B := B) F y.val α) with hsat | hsat
    · rcases Classical.em (memCell hX hA Cstar α) with hm | hm
      · rw [hμ_C α β hm, zero_mul]
      · rw [evalSubBell_det S yStar 1 (fun _ _ => 0) (fun _ => rfl) (fun y => F.c y.val)
          (fun y => F.u y.val) (fun y x => F.u_zero y.val x)]
        have hmin_eq :
            (∑ y : S, (if β ⟨y.val, Finset.mem_univ _⟩ ≠ 0 then (1 : ℝ) else 0) *
              (F.c y.val + ∑ x : Fin X, F.u y.val x (α x))) =
            ∑ y : S, min 0 (F.c y.val + ∑ x : Fin X, F.u y.val x (α x)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← F.ell_eq y.val α]
          exact (mem_minSet_iff F y.val α _).mp (hsat ⟨y.val, Finset.mem_univ _⟩)
        rw [hmin_eq, hdet_S α, ite_eq_right hm, mul_zero]
    · rw [hμ_sat α β hsat, zero_mul]
  -- 2. `evalSubBell ... pQMulti = evalBell F pQMulti = -1/5` (since `bobMulti y0` outputs `b = 0`
  -- deterministically!)
  have hpQ_val : evalSubBell S yStar 1 (fun _ _ => 0) (fun y => F.c y.val) (fun y => F.u y.val)
      (pQMulti X A B hX hA hB) = -(1 : ℝ) / 5 := by
    have hbob_y0 : ∀ b : PosFin B, bobMulti X A B hX hA hB y0 b.val = 0 := by
      intro b
      have hb0 : bobMulti X A B hX hA hB y0 = padPOVM hB pDet0 := by
        unfold bobMulti
        have hs : (equivMulti hX hA).symm y0 = Cstar := by simp [y0, e]
        rw [hs]
        cases hC : Cstar with
        | inl i =>
          have hi1 : i.val ≠ 1 := fun hv => hL1 (hC.trans (congrArg Sum.inl (Fin.ext hv)))
          have hi2 : i.val ≠ 2 := fun hv => hL2 (hC.trans (congrArg Sum.inl (Fin.ext hv)))
          simp [hi1, hi2]
        | inr u =>
          have hu : u.val ≠ (zeroUncovered hX hA).val := fun hv =>
            hC0 (hC.trans (congrArg Sum.inr (Subtype.ext hv)))
          simp [hu]
      rw [hb0]; unfold padPOVM
      split_ifs with hlt
      · have hb1 : (⟨b.val.val, hlt⟩ : Fin 2) = 1 := by
          have hne0 : b.val.val ≠ 0 := fun hv => b.property (Fin.ext hv)
          exact Fin.ext (show b.val.val = 1 by omega)
        rw [hb1]; rfl
      · rfl
    have h_eq : evalSubBell S yStar 1 (fun _ _ => 0) (fun y => F.c y.val) (fun y => F.u y.val)
        (pQMulti X A B hX hA hB) = evalBell F (pQMulti X A B hX hA hB) := by
      unfold evalSubBell evalBell
      have hgx0 : (∑ x : Fin X, ∑ a : PosFin A, F.gx x a.val *
        ∑ b : Fin B, pQMulti X A B hX hA hB a.val b x 0) = 0 := by
        simp [F, facetFamilyMulti]
      rw [show F.g₀ = 1 from rfl, hgx0, add_zero]
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      have hb_part :
          (∑ y : S, F.c y.val *
            ∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 y.val) =
          ∑ y : Fin (settingBound X A), F.c y *
            ∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 y := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0)]
        have hy0_zero : F.c y0 *
          ∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 y0 = 0 := by
          have h0 : (∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 y0) = 0 :=
            Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
              simp [pQMulti, hbob_y0 b, bornQ_zero_right]
          rw [h0, mul_zero]
        rw [hy0_zero, zero_add]
        exact Finset.sum_coe_sort S
          (fun y => F.c y * ∑ a : Fin A, ∑ b : PosFin B, pQMulti X A B hX hA hB a b.val 0 y)
      have hj_part :
          (∑ x : Fin X, ∑ y : S, ∑ a : PosFin A, ∑ b : PosFin B, F.u y.val x a.val *
            pQMulti X A B hX hA hB a.val b.val x y.val) =
          ∑ x : Fin X, ∑ y : Fin (settingBound X A), ∑ a : PosFin A, ∑ b : PosFin B,
            F.u y x a.val * pQMulti X A B hX hA hB a.val b.val x y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0)]
        have hy0_zero : (∑ a : PosFin A, ∑ b : PosFin B, F.u y0 x a.val *
          pQMulti X A B hX hA hB a.val b.val x y0) = 0 :=
          Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
            simp [pQMulti, hbob_y0 b, bornQ_zero_right]
        rw [hy0_zero, zero_add]
        exact Finset.sum_coe_sort S
          (fun y => ∑ a : PosFin A, ∑ b : PosFin B, F.u y x a.val *
            pQMulti X A B hX hA hB a.val b.val x y)
      rw [hb_part, hj_part]
    rw [h_eq]
    exact evalBell_pQMulti X A B hX hA hB
  rw [hq_val, hpQ_val, mul_zero, zero_add] at hnonneg
  linarith

/-! ### Section 4: General-Field Commutant Scalar Lemmas & Irreducibility Core (Lemmas 20–21 & Thm
  22) -/

/-- Over any field `k`, if `T` commutes with `Matrix.diagonal d` and `d i ≠ d j`, then
`T i j = 0`. -/
lemma comm_diagonal_eq_zero_of_ne {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    {T : Matrix ι ι k} {d : ι → k}
    (hcomm : T * Matrix.diagonal d = Matrix.diagonal d * T)
    {i j : ι} (hne : d i ≠ d j) : T i j = 0 := by
  have hij := congrArg (fun M : Matrix ι ι k => M i j) hcomm
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  have hsub : (d i - d j) * T i j = 0 := by
    rw [sub_mul, ← hij, mul_comm (T i j), sub_self]
  rcases mul_eq_zero.mp hsub with hd | hT
  · exact absurd (sub_eq_zero.mp hd) hne
  · exact hT

/-- Over any field `k`, if `T` commutes with a diagonal matrix having pairwise distinct entries
(`Function.Injective d`), then `T` is diagonal. -/
theorem eq_diagonal_of_comm_diagonal_injective {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    {T : Matrix ι ι k} {d : ι → k} (hd : Function.Injective d)
    (hcomm : T * Matrix.diagonal d = Matrix.diagonal d * T) :
    T = Matrix.diagonal (fun i => T i i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact comm_diagonal_eq_zero_of_ne hcomm (fun h => hij (hd h))

/-- **Commutant Scalar Lemma (Superdiagonal / Lemma 20 `Yᴴ Z` Generator):**
Over any field `k` and `n ≥ 1`, if `T : Matrix (Fin n) (Fin n) k` commutes with a diagonal matrix
having pairwise distinct entries (`Injective d`) AND commutes with a matrix `A` whose entire
first superdiagonal is nonzero (`A i ⟨i + 1, _⟩ ≠ 0`), then `T = T 0 0 • 1`. -/
theorem eq_scalar_of_comm_diagonal_and_superdiag {n : ℕ} [NeZero n] {k : Type*} [Field k]
    {T A : Matrix (Fin n) (Fin n) k} {d : Fin n → k}
    (hd : Function.Injective d)
    (hdiag : T * Matrix.diagonal d = Matrix.diagonal d * T)
    (hA : T * A = A * T)
    (hsup : ∀ (i : Fin n) (hi : i.val + 1 < n), A i ⟨i.val + 1, hi⟩ ≠ 0) :
    T = T 0 0 • (1 : Matrix (Fin n) (Fin n) k) := by
  have hTdiag := eq_diagonal_of_comm_diagonal_injective hd hdiag
  have hstep : ∀ (i : Fin n) (hi : i.val + 1 < n), T ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩ = T i i := by
    intro i hi
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) k => M i ⟨i.val + 1, hi⟩) hA
    conv_lhs at hij => rw [hTdiag]
    conv_rhs at hij => rw [hTdiag]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hsub : (T ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩ - T i i) * A i ⟨i.val + 1, hi⟩ = 0 := by
      rw [sub_mul, mul_comm (T ⟨i.val + 1, hi⟩ _), ← hij, sub_self]
    rcases mul_eq_zero.mp hsub with h0 | hA0
    · exact sub_eq_zero.mp h0
    · exact absurd hA0 (hsup i hi)
  have hconst : ∀ (m : ℕ) (hm : m < n), T ⟨m, hm⟩ ⟨m, hm⟩ = T 0 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkn
      have hkn' : k < n := by omega
      rw [hstep ⟨k, hkn'⟩ hkn, ih hkn']
  ext i j
  rw [hTdiag]
  by_cases hij : i = j
  · subst hij
    have hi : T i i = T 0 0 := hconst i.val i.isLt
    simp [hi]
  · simp [hij]

/-- **Commutant Scalar Lemma (All-Ones `J` / Lemma 21 Generator):**
Over any field `k` and nonempty finite index type `ι`, if `T` commutes with a distinct-entry
diagonal matrix AND commutes with the all-ones matrix `J = Matrix.of (fun _ _ => 1)`, then `T` is
a scalar multiple of `1`. -/
theorem eq_scalar_of_comm_diagonal_and_allOnes {ι k : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Field k] {T : Matrix ι ι k} {d : ι → k}
    (hd : Function.Injective d)
    (hdiag : T * Matrix.diagonal d = Matrix.diagonal d * T)
    (hJ : T * Matrix.of (fun _ _ : ι => (1 : k)) = Matrix.of (fun _ _ : ι => (1 : k)) * T) :
    ∃ c : k, T = c • (1 : Matrix ι ι k) := by
  have hTdiag := eq_diagonal_of_comm_diagonal_injective hd hdiag
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨T i₀ i₀, ?_⟩
  have heq : ∀ i : ι, T i i = T i₀ i₀ := fun i => by
    have hij := congrArg (fun M : Matrix ι ι k => M i i₀) hJ
    conv_lhs at hij => rw [hTdiag]
    conv_rhs at hij => rw [hTdiag]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, mul_one, one_mul] at hij
    exact hij
  ext i j
  rw [hTdiag]
  by_cases hij : i = j
  · subst hij; simp [heq i]
  · simp [hij]

/-- Cyclic shift matrix `C_{i, j} = 1[(i + 1) mod n = j]`. -/
def cyclicShift (n : ℕ) (k : Type*) [Zero k] [One k] : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => if (i.val + 1) % n = j.val then 1 else 0

/-- **Commutant Scalar Lemma (Cyclic Shift Generator):**
Over any field `k` and `n ≥ 1`, if `T` commutes with a distinct-entry diagonal matrix AND
commutes with `cyclicShift n k`, then `T = T 0 0 • 1`. -/
theorem eq_scalar_of_comm_diagonal_and_cyclicShift {n : ℕ} [NeZero n] {k : Type*} [Field k]
    {T : Matrix (Fin n) (Fin n) k} {d : Fin n → k}
    (hd : Function.Injective d)
    (hdiag : T * Matrix.diagonal d = Matrix.diagonal d * T)
    (hC : T * cyclicShift n k = cyclicShift n k * T) :
    T = T 0 0 • (1 : Matrix (Fin n) (Fin n) k) :=
  eq_scalar_of_comm_diagonal_and_superdiag hd hdiag hC fun i hi => by
    simp only [cyclicShift, Matrix.of_apply, Nat.mod_eq_of_lt hi, ↓reduceIte]
    exact one_ne_zero

/-! #### Exact Matrix-Algebraic Core of Lemma 20 (`lem:irred-partition`, the paper) -/

/-- Projection-drop map `Y : ℂ^{m+1} → ℂ^m`, `Y(x₀, ..., x_m) = (x₀, ..., x_{m-1})`. -/
def yMat (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

/-- Weighted shift map `Z : ℂ^{m+1} → ℂ^m`, `Z(x₀, ..., x_m) = (1·x₁, ..., m·x_m)`. -/
def zMat (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j => if i.val + 1 = j.val then ((j.val : ℕ) : ℂ) else 0

lemma Y_mat_mul_conjTranspose (m : ℕ) : yMat m * (yMat m)ᴴ = 1 := by
  ext i j
  simp only [yMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin (m + 1))]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : j.val ≠ i.val := fun hv => hij (Fin.ext hv.symm)
      simp [hij, hne]
  · intro k _ hk
    have hne : i.val ≠ k.val := fun hv => hk (Fin.ext hv.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Z_mat_conjTranspose_mul (m : ℕ) :
    (zMat m)ᴴ * zMat m = Matrix.diagonal (fun j : Fin (m + 1) => (((j.val : ℕ) : ℂ) ^ 2)) := by
  ext i j
  simp only [zMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hi0 : i.val = 0
  · have hzero : (∑ k : Fin m, star (if k.val + 1 = i.val then ((i.val : ℕ) : ℂ) else 0) *
        (if k.val + 1 = j.val then ((j.val : ℕ) : ℂ) else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by have hne : k.val + 1 ≠ i.val := (by omega); simp [hne]
    rw [hzero]
    by_cases hij : i = j
    · subst hij; simp [hi0]
    · simp [hij]
  · let k₀ : Fin m := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hk0_i : k₀.val + 1 = i.val := by dsimp only [k₀]; omega
      by_cases hij : i = j
      · subst hij
        simp only [hk0_i, ↓reduceIte, Complex.star_def, map_natCast, sq]
      · have hij' : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
        simp [hk0_i, hij, hij']
    · intro k _ hk
      have hne : k.val + 1 ≠ i.val := fun hv => hk (Fin.ext (by dsimp only [k₀]; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma Y_mat_conjTranspose_mul_Z_mat (m : ℕ) (i j : Fin (m + 1)) :
    ((yMat m)ᴴ * zMat m) i j = if i.val + 1 = j.val then ((j.val : ℕ) : ℂ) else 0 := by
  simp only [yMat, zMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases him : i.val < m
  · let k₀ : Fin m := ⟨i.val, him⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀]
    · intro k _ hk
      have hne : k.val ≠ i.val := fun hv => hk (Fin.ext hv)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hnot : i.val + 1 ≠ j.val := by have hj := j.isLt; omega
    rw [ite_eq_right hnot]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k.val ≠ i.val := by have hk := k.isLt; omega
    simp [hne]

/-- Exact subspace orthogonality `W₀ ⊥ W₁` of Lemma 20 (the paper). -/
lemma lemma20_subspace_orthogonality (A m : ℕ) :
    -((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
        ((A - 2 : ℕ) : ℂ) • ((yMat m)ᴴ * zMat m))ᴴ * 1 +
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
      ((A - 2 : ℕ) : ℂ) • ((zMat m)ᴴ * yMat m) = 0 := by
  rw [Matrix.mul_one, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hstar : star (((A - 2 : ℕ) : ℂ)) = ((A - 2 : ℕ) : ℂ) := by
    simp
  rw [hstar]
  abel

/-- **Lemma 20 (`lem:irred-partition`, Matrix-Algebraic Commutant Core):**
For `A ≥ 3, m ≥ 1`, any Hermitian block-diagonal operator `T = T₀ ⊕ T₁ ⊕ ⨁_{a ≥ 2} T_a`
leaving `W₀` and `W₁` invariant (equivalently satisfying the exact intertwining relations of
the paper) is a global scalar multiple of the identity (`T = c • 1`). -/
theorem lemma20_commutant_scalar {A m : ℕ} (hA : 3 ≤ A)
    {T₀ T₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {Tₐ : Fin A → Matrix (Fin m) (Fin m) ℂ}
    (hT₀_H : T₀ᴴ = T₀)
    (hTₐ_H : ∀ a : Fin A, 2 ≤ a.val → (Tₐ a)ᴴ = Tₐ a)
    (hT₁_eq : T₁ = T₀)
    (hY : ∀ a : Fin A, 2 ≤ a.val → Tₐ a * yMat m = yMat m * T₀)
    (hZ : ∀ a : Fin A, 2 ≤ a.val → Tₐ a * zMat m = zMat m * T₁)
    (hW₁ : T₀ * (1 + ((A - 2 : ℕ) : ℂ) • ((yMat m)ᴴ * zMat m)) =
           (1 + ((A - 2 : ℕ) : ℂ) • ((yMat m)ᴴ * zMat m)) * T₀) :
    ∃ c : ℂ, T₀ = c • 1 ∧ T₁ = c • 1 ∧ ∀ a : Fin A, 2 ≤ a.val → Tₐ a = c • 1 := by
  let a2 : Fin A := ⟨2, by omega⟩
  have hT2Z : Tₐ a2 * zMat m = zMat m * T₀ := by
    rw [← hT₁_eq]; exact hZ a2 le_rfl
  -- Step 1: `T₀` commutes with `Zᴴ Z = diag(0, 1², ..., m²)`
  have hcomm_ZZ : T₀ * ((zMat m)ᴴ * zMat m) = ((zMat m)ᴴ * zMat m) * T₀ := by
    have hconj := congrArg Matrix.conjTranspose hT2Z
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hTₐ_H a2 le_rfl, hT₀_H] at hconj
    calc
      T₀ * ((zMat m)ᴴ * zMat m) = (T₀ * (zMat m)ᴴ) * zMat m := (Matrix.mul_assoc _ _ _).symm
      _ = ((zMat m)ᴴ * Tₐ a2) * zMat m := by rw [← hconj]
      _ = (zMat m)ᴴ * (Tₐ a2 * zMat m) := Matrix.mul_assoc _ _ _
      _ = (zMat m)ᴴ * (zMat m * T₀) := by rw [hT2Z]
      _ = ((zMat m)ᴴ * zMat m) * T₀ := (Matrix.mul_assoc _ _ _).symm
  rw [Z_mat_conjTranspose_mul] at hcomm_ZZ
  have hinj_sq : Function.Injective (fun j : Fin (m + 1) => (((j.val : ℕ) : ℂ) ^ 2)) := by
    intro i j hij
    have hnat : i.val ^ 2 = j.val ^ 2 := by
      have hcast : (((i.val ^ 2 : ℕ) : ℂ)) = (((j.val ^ 2 : ℕ) : ℂ)) := by push_cast; exact hij
      exact Nat.cast_injective hcast
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (i.val + 1) * (i.val + 1) ≤ j.val * j.val := Nat.mul_le_mul (by omega) (by omega)
      have hexp : (i.val + 1) * (i.val + 1) = i.val * i.val + 2 * i.val + 1 := by ring
      rw [sq, sq] at hnat; omega
    · have hle : (j.val + 1) * (j.val + 1) ≤ i.val * i.val := Nat.mul_le_mul (by omega) (by omega)
      have hexp : (j.val + 1) * (j.val + 1) = j.val * j.val + 2 * j.val + 1 := by ring
      rw [sq, sq] at hnat; omega
  -- Step 2: `T₀` commutes with `Yᴴ Z` (since `A - 2 ≠ 0` in `ℂ`)
  have hcomm_YZ : T₀ * ((yMat m)ᴴ * zMat m) = ((yMat m)ᴴ * zMat m) * T₀ := by
    rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul] at hW₁
    have hsmul : ((A - 2 : ℕ) : ℂ) • (T₀ * ((yMat m)ᴴ * zMat m)) =
        ((A - 2 : ℕ) : ℂ) • (((yMat m)ᴴ * zMat m) * T₀) := add_left_cancel hW₁
    have hA2_ne : ((A - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext i j
    have hij := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => M i j) hsmul
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hA2_ne hij
  -- Step 3: Apply the Superdiagonal Commutant Scalar Lemma (`Yᴴ Z` has superdiagonal `i + 1 ≠ 0`)!
  have hT₀_scalar : T₀ = T₀ 0 0 • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :=
    eq_scalar_of_comm_diagonal_and_superdiag hinj_sq hcomm_ZZ hcomm_YZ fun i hi => by
      rw [Y_mat_conjTranspose_mul_Z_mat]
      simp only [↓reduceIte]
      exact Nat.cast_ne_zero.mpr (by omega)
  refine ⟨T₀ 0 0, hT₀_scalar, ?_, ?_⟩
  · exact hT₁_eq.trans hT₀_scalar
  · intro a ha
    have hYa := hY a ha
    rw [hT₀_scalar, Matrix.mul_smul, Matrix.mul_one] at hYa
    calc
      Tₐ a = Tₐ a * 1 := (Matrix.mul_one _).symm
      _ = Tₐ a * (yMat m * (yMat m)ᴴ) := by rw [Y_mat_mul_conjTranspose]
      _ = (Tₐ a * yMat m) * (yMat m)ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = (T₀ 0 0 • yMat m) * (yMat m)ᴴ := by rw [hYa]
      _ = T₀ 0 0 • (yMat m * (yMat m)ᴴ) := Matrix.smul_mul _ _ _
      _ = T₀ 0 0 • 1 := by rw [Y_mat_mul_conjTranspose]

/-! #### Exact Matrix-Algebraic Core of Lemma 21 (`lem:irred-mproj`, the paper) -/

/-- **Lemma 21 (Step 4 — Rectangular All-Ones Coupling):** If `Λ = diag(lam)` on `ℂ^b` intertwines
with its leading `s₃ × s₃` block (`1 ≤ s₃ ≤ b`) via the `b × s₃` all-ones matrix `E₂`, then
`Λ = lam 0 • 1`. -/
theorem lemma21_rectangular_allOnes_scalar {b s₃ : ℕ} (hs₃ : 1 ≤ s₃) (hle : s₃ ≤ b)
    {lam : Fin b → ℂ}
    (hE₂ : Matrix.diagonal lam * Matrix.of (fun (_ : Fin b) (_ : Fin s₃) => (1 : ℂ)) =
           Matrix.of (fun (_ : Fin b) (_ : Fin s₃) => (1 : ℂ)) *
             Matrix.diagonal (fun j : Fin s₃ => lam ⟨j.val, by omega⟩)) :
    Matrix.diagonal lam = lam ⟨0, by omega⟩ • (1 : Matrix (Fin b) (Fin b) ℂ) := by
  have heq : ∀ i : Fin b, lam i = lam ⟨0, by omega⟩ := fun i => by
    have hi0 := congrArg (fun M : Matrix (Fin b) (Fin s₃) ℂ => M i ⟨0, by omega⟩) hE₂
    simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, mul_one,
      one_mul] using hi0
  ext i j
  by_cases hij : i = j
  · subst hij; simp [heq i]
  · simp [hij]

/-- **Lemma 21 (Step 4 — Joint Surjectivity Block Rigidity):** If `T_blk * Y k = c • Y k` for a
family of linear maps `Y k` whose images jointly span `ℂ^p`, then `T_blk = c • 1`. -/
theorem lemma21_surjective_block_scalar {p m : ℕ} {s : Fin m → ℕ}
    {T_blk : Matrix (Fin p) (Fin p) ℂ} {c : ℂ}
    (Y : ∀ k : Fin m, Matrix (Fin p) (Fin (s k)) ℂ)
    (hY : ∀ k : Fin m, T_blk * Y k = c • Y k)
    (hsurj : ∀ j : Fin p, ∃ z : ∀ k : Fin m, Fin (s k) → ℂ,
      ∑ k : Fin m, Y k *ᵥ z k = Pi.single j (1 : ℂ)) :
    T_blk = c • (1 : Matrix (Fin p) (Fin p) ℂ) := by
  ext i j
  rcases hsurj j with ⟨z, hz⟩
  have hmul : T_blk *ᵥ (Pi.single j (1 : ℂ)) = c • (Pi.single j (1 : ℂ)) := by
    rw [← hz]
    have hdist : T_blk *ᵥ (∑ k : Fin m, Y k *ᵥ z k) = ∑ k : Fin m, T_blk *ᵥ (Y k *ᵥ z k) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hdist]
    have hterm : ∀ k : Fin m, T_blk *ᵥ (Y k *ᵥ z k) = c • (Y k *ᵥ z k) := fun k => by
      rw [Matrix.mulVec_mulVec, hY k, Matrix.smul_mulVec]
    simp_rw [hterm, ← Finset.smul_sum]
  have hij := congrFun hmul i
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply] at hij
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simpa only [↓reduceIte, mul_one] using hij
  · simpa only [h, ↓reduceIte, mul_zero] using hij

/-! #### Theorem 22: Coherent Purification Integrality & All 5 Rank-Sum Inequalities -/

/-- Exact Hilbert-space dimension `D` of Theorem 22's irreducible pure-state projective
realization. -/
def coherentDim (X A B : ℕ) : ℕ :=
  if X = 2 ∧ A = 2 then 2 else A ^ X * (B * (B - 1)) + 2

/-- Integrality of `L · R_y(b | α)` for `L = B(B - 1)` (Theorem 22 Step 2): every diagonal
entry of `L · N^{(0)}_{b|y}` is an exact integer in `{0, 1, B - 1, B, B(B - 1)}`. -/
lemma respR_mul_coherentL_isNat {X A K B : ℕ} [NeZero X] [NeZero A] [NeZero K] [NeZero B]
    (F : FacetFamily X A K) (hB : 2 ≤ B) (y : Fin K) (α : Fin X → Fin A) (b : Fin B) :
    ∃ n : ℕ, ((B * (B - 1) : ℕ) : ℝ) * respR (B := B) F y α b = (n : ℝ) := by
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB1_ne : ((B - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hpos : 0 < F.ell y α
  · have hmin : minSet (B := B) F y α = {0} := by
      ext b'
      simp only [mem_minSet_iff, Finset.mem_singleton, min_eq_left (le_of_lt hpos)]
      by_cases hb' : b' = 0 <;> simp [hb', ne_of_gt hpos]
    unfold respR; rw [hmin]
    by_cases hb0 : b = 0
    · refine ⟨B * (B - 1), ?_⟩; simp [hb0]
    · refine ⟨0, ?_⟩; simp [hb0]
  · by_cases hneg : F.ell y α < 0
    · have hmin : minSet (B := B) F y α = Finset.univ.erase 0 := by
        ext b'
        simp only [mem_minSet_iff, Finset.mem_erase, Finset.mem_univ, and_true,
          min_eq_right (le_of_lt hneg)]
        by_cases hb' : b' = 0 <;> simp [hb', (ne_of_lt hneg).symm]
      unfold respR; rw [hmin, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      by_cases hb0 : b = 0
      · refine ⟨0, ?_⟩; simp [hb0]
      · refine ⟨B, ?_⟩
        simp only [Finset.mem_erase, hb0, ne_eq, not_false_eq_true, Finset.mem_univ, and_self,
          ↓reduceIte, Nat.cast_mul]
        rw [mul_assoc, mul_inv_cancel₀ hB1_ne, mul_one]
    · have hell0 : F.ell y α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      have hmin : minSet (B := B) F y α = Finset.univ := by
        ext b'; simp [mem_minSet_iff, hell0]
      unfold respR; rw [hmin, Finset.card_univ, Fintype.card_fin]
      refine ⟨B - 1, ?_⟩
      simp only [Finset.mem_univ, ↓reduceIte, Nat.cast_mul]
      rw [mul_comm (B : ℝ), mul_assoc, mul_inv_cancel₀ hB_ne, mul_one]

/-- Theorem 22 Step 3 (Alice, `A = 2, X ≥ 3`): `s₀ + s₁ + s₂ = (3/2) D - 1 > D`. -/
theorem theorem22_alice_rank_sum_A2 {X B : ℕ} (hX : 3 ≤ X) (hB : 2 ≤ B) :
    let D := 2 ^ X * (B * (B - 1)) + 2
    D < D / 2 + D / 2 + (D / 2 - 1) := by
  intro D
  have hpow : 8 ≤ 2 ^ X :=
    le_trans (by norm_num : 8 ≤ 2 ^ 3) (pow_le_pow_right (by omega : 1 ≤ 2) hX)
  have hL : 2 ≤ B * (B - 1) := Nat.mul_le_mul hB (show 1 ≤ B - 1 by omega)
  have hD_ge : 18 ≤ D := by
    have hm : 8 * 2 ≤ 2 ^ X * (B * (B - 1)) := Nat.mul_le_mul hpow hL
    omega
  omega

/-- Theorem 22 Step 3 (Bob, `X = 2, A ≥ 3, B = 2`): `4(D/2 - 1) > D`. -/
theorem theorem22_bob_rank_sum_X2_B2 {A : ℕ} (hA : 3 ≤ A) :
    let D := A ^ 2 * (2 * (2 - 1)) + 2
    D < 4 * (D / 2 - 1) := by
  intro D
  have hsq : 9 ≤ A ^ 2 :=
    le_trans (by norm_num : 9 ≤ 3 ^ 2) (pow_le_pow_left hA 2)
  have hD_eq : D = 2 * A ^ 2 + 2 := by dsimp only [D]; ring
  omega

/-- Theorem 22 Step 3 (Bob, `X = 2, A = 3, B ≥ 3`): `∑_{y ∈ [5]} s_y > D`. -/
theorem theorem22_bob_rank_sum_X2_A3_Bge3 {B : ℕ} (hB : 3 ≤ B) :
    3 ^ 2 * (B * (B - 1)) + 2 < 4 * (B - 1) * (2 * B + 5) + (B - 1) * (4 * B - 1) + 1 := by
  have h1 : 1 ≤ B := by omega
  have h4 : 1 ≤ 4 * B := by omega
  zify [h1, h4]
  have hdiff : (4 * ((B : ℤ) - 1) * (2 * (B : ℤ) + 5) + ((B : ℤ) - 1) * (4 * (B : ℤ) - 1) + 1) -
      (9 * ((B : ℤ) * ((B : ℤ) - 1)) + 2) =
      3 * ((B : ℤ) - 3) ^ 2 + 34 * ((B : ℤ) - 3) + 55 := by ring
  have hB3 : (0 : ℤ) ≤ (B : ℤ) - 3 := by omega
  have hsq : (0 : ℤ) ≤ ((B : ℤ) - 3) ^ 2 := sq_nonneg _
  linarith

/-- Theorem 22 Step 3 (Bob, `X = 2, A ≥ 4, B ≥ 3`): `(A - 1)^3 B(B - 1) > A^2 B(B - 1) + 2`. -/
theorem theorem22_bob_rank_sum_X2_Age4_Bge3 {A B : ℕ} (hA : 4 ≤ A) (hB : 3 ≤ B) :
    A ^ 2 * (B * (B - 1)) + 2 < (A - 1) ^ 3 * (B * (B - 1)) := by
  have h1 : 1 ≤ A := by omega
  have hcub : A ^ 2 + 11 ≤ (A - 1) ^ 3 := by
    zify [h1]
    have hdiff : ((A : ℤ) - 1) ^ 3 - ((A : ℤ) ^ 2 + 11) =
        ((A : ℤ) - 4) ^ 3 + 8 * ((A : ℤ) - 4) ^ 2 + 19 * ((A : ℤ) - 4) := by ring
    have hA4 : (0 : ℤ) ≤ (A : ℤ) - 4 := by omega
    have hsq : (0 : ℤ) ≤ ((A : ℤ) - 4) ^ 2 := sq_nonneg _
    have hcu : (0 : ℤ) ≤ ((A : ℤ) - 4) ^ 3 := by
      have : ((A : ℤ) - 4) ^ 3 = ((A : ℤ) - 4) * ((A : ℤ) - 4) ^ 2 := by ring
      rw [this]; exact mul_nonneg hA4 hsq
    linarith
  have hL : 6 ≤ B * (B - 1) := Nat.mul_le_mul hB (show 2 ≤ B - 1 by omega)
  have hmul : (A ^ 2 + 11) * (B * (B - 1)) ≤ (A - 1) ^ 3 * (B * (B - 1)) :=
    Nat.mul_le_mul_right _ hcub
  rw [add_mul] at hmul
  have h66 : 66 ≤ 11 * (B * (B - 1)) := Nat.mul_le_mul_left 11 hL
  omega

/-- Theorem 22 Step 3 (Bob, `X ≥ 3, A ≥ 2, B ≥ 2`): `∑_{C ∈ C} s_C ≥ (D - 2) + 3K > D`. -/
theorem theorem22_bob_rank_sum_Xge3 {X A B : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :
    A ^ X * (B * (B - 1)) + 2 < A ^ X * (B * (B - 1)) + 3 * settingBound X A := by
  have hK5 : 5 ≤ settingBound X A := settingBound_ge_five (by omega) hA (by omega)
  omega

end SharpBell

end

end Papers.bell_setting_bound
