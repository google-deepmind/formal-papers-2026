module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.Spread
import Papers.arxiv_2611_05981.SpreadInvariance
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Block interpolation and coupled walks in Algorithm 2

Block `i` in this file is the paper's block `B_{i+1}`, with zero-based indices
for both the blocks and the variables. We bound the sizes before any random
choices are made, and use the same exploration for all endpoint pairs.
-/

namespace Papers.arxiv_2611_05981.Spread

public section

open Finset

variable {n k m b : ℕ} {σ τ : Assignment n} {ρ C : ℝ}

/-- Variables crossed by moving the interpolation boundary one block to the right. -/
@[expose] def block (n b i : ℕ) : Finset (Fin n) :=
  univ.filter fun v ↦ i * n / b ≤ v.val ∧ v.val < (i + 1) * n / b

/-- The assignment `z_i` after copying the first `i` blocks of `τ` into `σ`. -/
@[expose] def interpolate (σ τ : Assignment n) (b i : ℕ) : Assignment n :=
  fun v ↦ if v.val < i * n / b then τ v else σ v

@[simp] theorem interpolate_zero (σ τ : Assignment n) (b : ℕ) :
    interpolate σ τ b 0 = σ := by
  funext v
  simp [interpolate]

theorem interpolate_last (σ τ : Assignment n) (hb : 0 < b) :
    interpolate σ τ b b = τ := by
  funext v
  simp [interpolate, Nat.mul_div_cancel_left _ hb, v.isLt]

theorem delta_interpolate (σ τ : Assignment n) (b i : ℕ) :
    delta (interpolate σ τ b i) (interpolate σ τ b (i + 1)) ⊆ block n b i := by
  intro v hv
  have hm : i * n / b ≤ (i + 1) * n / b :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [mem_delta] at hv
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · by_contra! h
    exact hv (by simp [interpolate, h, h.trans_le hm])
  · by_contra h
    exact hv (by simp [interpolate, h, mt (fun h' ↦ lt_of_lt_of_le h' hm) h])

theorem block_card_le (n : ℕ) (hb : 0 < b) (i : ℕ) : (block n b i).card ≤ n ⌈/⌉ b := by
  have hw : n ≤ b * (n ⌈/⌉ b) := (ceilDiv_le_iff_le_mul hb).mp le_rfl
  calc
    _ ≤ (Ico (i * n / b) ((i + 1) * n / b)).card :=
      card_le_card_of_injOn Fin.val (fun _ hv ↦ mem_Ico.mpr (mem_filter.mp hv).2)
        Fin.val_injective.injOn
    _ ≤ _ := by
      rw [Nat.card_Ico, Nat.sub_le_iff_le_add', Nat.succ_mul]
      exact (Nat.div_le_div_right (Nat.add_le_add_left hw _)).trans_eq
        (Nat.add_mul_div_left _ _ hb)

theorem interpolate_distance (σ τ : Assignment n) (hb : 0 < b) (i : ℕ) :
    hammingDist (interpolate σ τ b i) (interpolate σ τ b (i + 1)) ≤ n ⌈/⌉ b := by
  rw [← card_delta]
  exact (card_le_card (delta_interpolate _ _ _ _)).trans (block_card_le _ hb _)

theorem block_card_real (hb : 0 < b) (hn : b ≤ n) (i : ℕ) :
    ((block n b i).card : ℝ) ≤ 2 * n / b := by
  have h := Nat.mul_le_mul_right b (block_card_le n hb i)
  rw [Nat.ceilDiv_eq_add_pred_div] at h
  have h' : (block n b i).card * b ≤ 2 * n :=
    (h.trans (Nat.div_mul_le_self _ _)).trans (by omega)
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast h'

/-- The terminal state `x_i` on the portion of the selected formula satisfied by `z_i`. -/
@[expose] def terminal (d : FormulaDraw n k m) (J : Finset (Fin m))
    (σ τ : Assignment n) (b : ℕ) (us : List (Fin n × Bool)) (i : ℕ) : Assignment n :=
  let z := interpolate σ τ b i
  glauberWalk (submask d J z) z us

@[simp] theorem terminal_zero (d : FormulaDraw n k m) (J : Finset (Fin m))
    (σ τ : Assignment n) (b : ℕ) (us : List (Fin n × Bool)) :
    terminal d J σ τ b us 0 = glauberWalk (submask d J σ) σ us := by
  simp [terminal]

theorem terminal_last (d : FormulaDraw n k m) (J : Finset (Fin m))
    (σ τ : Assignment n) (hb : 0 < b) (us : List (Fin n × Bool)) :
    terminal d J σ τ b us b = glauberWalk (submask d J τ) τ us := by
  simp [terminal, interpolate_last _ _ hb]

/-- The same schedule works for every pair of endpoints and every selected formula. -/
theorem terminal_distance {d : FormulaDraw n k m} {us : List (Fin n × Bool)} {r : ℝ}
    {i : ℕ} (hi : (((us.map Prod.fst).foldl (step (drawFormula d) r)
      (block n b i)).card : ℝ) < r) (J : Finset (Fin m)) (σ τ : Assignment n) :
    (hammingDist (terminal d J σ τ b us i) (terminal d J σ τ b us (i + 1)) : ℝ) < r :=
  coupled_distance hi J (delta_interpolate σ τ b i)

noncomputable section

/-- The choice of `b_⋆` in the proof of Theorem 1.1. -/
@[expose] def blockCount (C ρ : ℝ) (T : ℕ) : ℕ :=
  ⌈48 * C * Real.exp (C * T) / ρ ^ 2⌉₊

theorem blockCount_pos (hC : 0 < C) (hρ : 0 < ρ) (T : ℕ) : 0 < blockCount C ρ T :=
  Nat.ceil_pos.mpr (by positivity)

/-- After `T n` updates the per-block bound in Lemma 7.7(i) is at most
`exp (-4n/b)` for the block count of Algorithm 2. -/
theorem block_failure_le (hC : 0 < C) (hρ : 0 < ρ) (T : ℕ)
    (hb : blockCount C ρ T ≤ b) (hn : b ≤ n) (i : ℕ) :
    Real.exp (((block n b i).card : ℝ) - (ρ ^ 2 * n / 8) /
      (C * Real.exp (C * (↑(T * n) : ℝ) / n))) ≤ Real.exp (-4 * n / b) := by
  have hb' := (blockCount_pos hC hρ T).trans_le hb
  have hn' := hb'.trans_le hn
  have hsize : 48 * C * Real.exp (C * T) ≤ b * ρ ^ 2 :=
    (div_le_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hb))
  have hratio : 6 * n / (b : ℝ) ≤ ρ ^ 2 * n / 8 / (C * Real.exp (C * T)) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) n)]
  rw [Real.exp_le_exp, Nat.cast_mul, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  apply (sub_le_sub (block_card_real hb' hn i) hratio).trans_eq
  rw [← sub_div, ← sub_mul]
  norm_num

/-- Event (ii) of the proof of Theorem 1.1, simultaneously for all clause signs,
subformulas, endpoints and proposal bits that use the given schedule. -/
@[expose] def Closeness (k : ℕ) (F : Formula n m) (b : ℕ) (r : ℝ) (vs : List (Fin n)) : Prop :=
  ∀ d : FormulaDraw n k m, (∀ j, (F j).vars = (drawFormula d j).vars) →
    ∀ us : List (Fin n × Bool), us.map Prod.fst = vs →
    ∀ (J : Finset (Fin m)) (σ τ : Assignment n) (i : ℕ), i < b →
    (hammingDist (terminal d J σ τ b us i) (terminal d J σ τ b us (i + 1)) : ℝ) ≤ r

theorem closeness_of_blocks {F : Formula n m} {vs : List (Fin n)} {r : ℝ}
    (h : ∀ i < b, ((vs.foldl (step F r) (block n b i)).card : ℝ) < r) :
    Closeness k F b r vs := by
  intro d hd us hus J σ τ i hi
  have he : vs.foldl (step (drawFormula d) r) (block n b i) =
      vs.foldl (step F r) (block n b i) := foldl_congr rfl fun j ↦ .inl (hd j)
  apply le_of_lt
  apply terminal_distance
  rw [hus, he]
  exact h i hi

open scoped Classical in
/-- A finite union bound transfers the exploration estimate to all the block pairs.
No independence of the block events is needed. -/
theorem closeness_failure_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (k : ℕ) (F : Ω → Formula n m) (vs : Ω → List (Fin n))
    (hC : 0 < C) (hρ : 0 < ρ) (T : ℕ) (hb : blockCount C ρ T ≤ b) (hn : b ≤ n)
    (h : ∀ B : Finset (Fin n),
      (∑ ω with ρ ^ 2 * n / 8 ≤ ((vs ω).foldl (step (F ω) (ρ ^ 2 * n / 8)) B).card,
        w ω) ≤ Real.exp ((B.card : ℝ) - (ρ ^ 2 * n / 8) /
          (C * Real.exp (C * (↑(T * n) : ℝ) / n)))) :
    (∑ ω with ¬ Closeness k (F ω) b (ρ ^ 2 * n / 8) (vs ω), w ω) ≤
      b * Real.exp (-4 * n / (b : ℝ)) := by
  let r := ρ ^ 2 * n / 8
  let hit (ω : Ω) (i : ℕ) := r ≤ ((vs ω).foldl (step (F ω) r) (block n b i)).card
  calc
    _ ≤ ∑ ω, ∑ i ∈ range b, if hit ω i then w ω else 0 := by
      rw [sum_filter]
      apply sum_le_sum
      intro ω _
      have hpos (i : ℕ) (_ : i ∈ range b) : 0 ≤ if hit ω i then w ω else 0 :=
        ite_nonneg (hw ω) le_rfl
      split
      next hbad =>
        have hex : ∃ i < b, hit ω i := by
          by_contra! hmiss
          exact hbad (closeness_of_blocks fun i hi ↦ lt_of_not_ge (hmiss i hi))
        obtain ⟨i, hi, hhit⟩ := hex
        exact (ite_eq_left hhit).symm.le.trans (single_le_sum hpos (mem_range.mpr hi))
      next => exact sum_nonneg hpos
    _ ≤ ∑ _i ∈ range b, Real.exp (-4 * n / (b : ℝ)) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ ↦ ?_
      rw [← sum_filter]
      exact (h _).trans (block_failure_le hC hρ T hb hn i)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

open scoped Classical in
/-- A proposal using only the multiset and the assignment that determined retention. -/
@[expose] def multisetStep (S : Multiset (RandomClause n k)) (z x : Assignment n)
    (u : Fin n × Bool) : Assignment n :=
  if u.2 = true ∧ ∀ c ∈ S, (sat (drawClause c) z).Nonempty →
    (sat (drawClause c) (BooleanFunction.flipCoord u.1 x)).Nonempty
  then BooleanFunction.flipCoord u.1 x else x

/-- The walk on a multiset has exactly the same transitions as the indexed walk.
Repeated clauses do not change the test for a legal update. -/
theorem multisetStep_eq {S : Multiset (RandomClause n k)} {d : FormulaDraw n k m}
    {J : Finset (Fin m)} (hs : ∀ c, c ∈ S ↔ ∃ j ∈ J, d j = c) (z : Assignment n) :
    multisetStep S z = glauberStep (submask d J z) := by
  have he (y : Assignment n) :
      (∀ c ∈ S, (sat (drawClause c) z).Nonempty → (sat (drawClause c) y).Nonempty) ↔
        SolvesMask (submask d J z) y := by
    rw [solves_submask_iff]
    constructor
    · intro h j hj
      obtain ⟨hj, hz⟩ := mem_filter.mp hj
      exact h _ ((hs _).mpr ⟨j, hj, rfl⟩) hz
    · intro h c hc hz
      obtain ⟨j, hj, rfl⟩ := (hs _).mp hc
      exact h j (mem_filter.mpr ⟨hj, hz⟩)
  funext x u
  simp only [multisetStep, glauberStep, he]

/-- Terminal assignment computed from the multiset for the transfer argument. -/
@[expose] def multisetTerminal (S : Multiset (RandomClause n k)) (σ τ : Assignment n)
    (b : ℕ) (us : List (Fin n × Bool)) (i : ℕ) : Assignment n :=
  let z := interpolate σ τ b i
  us.foldl (multisetStep S z) z

theorem multisetTerminal_eq {S : Multiset (RandomClause n k)} {d : FormulaDraw n k m}
    {J : Finset (Fin m)} (hs : ∀ c, c ∈ S ↔ ∃ j ∈ J, d j = c) (σ τ : Assignment n)
    (b : ℕ) (us : List (Fin n × Bool)) :
    multisetTerminal S σ τ b us = terminal d J σ τ b us := by
  funext i
  simp only [multisetTerminal, terminal, glauberWalk, multisetStep_eq hs]

/-- Single-block closeness event, in the multiset form used for `ConnectEvents.close`.
The threshold for Theorem 1.1 is `ρ ^ 2 * n / 8`. -/
@[expose] def blockClose {t : ℕ} (r : ℝ) (i : Fin b) (x : Fin 2 → Assignment n)
    (S : Multiset (RandomClause n k)) : Set (Fin t → Fin n × Bool) :=
  {us | let y := multisetTerminal S (x 0) (x 1) b (List.ofFn us)
        (hammingDist (y i.val) (y (i.val + 1)) : ℝ) ≤ r}

/-- Closeness applies even if both the signs and the selected clauses depend on the
endpoint pair. Only occurrence of each selected clause in the ambient formula matters. -/
theorem blockClose_of_not_hit {t : ℕ} {us : Fin t → Fin n × Bool} {i : Fin b} {r : ℝ}
    {d : FormulaDraw n k m} {S : Multiset (RandomClause n k)}
    (hi : ((((List.ofFn us).map Prod.fst).foldl (step (drawFormula d) r)
      (block n b i.val)).card : ℝ) < r)
    (hs : ∀ c ∈ S, ∃ j, d j = c) (x : Fin 2 → Assignment n) : us ∈ blockClose r i x S := by
  classical
  let J := univ.filter fun j ↦ d j ∈ S
  have he (c) : c ∈ S ↔ ∃ j ∈ J, d j = c := by
    constructor
    · intro hc
      obtain ⟨j, rfl⟩ := hs c hc
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (mem_filter.mp hj).2
  simpa only [blockClose, Set.mem_ofPred_eq, multisetTerminal_eq he] using
    (terminal_distance hi J (x 0) (x 1)).le

end

end

end Papers.arxiv_2611_05981.Spread
