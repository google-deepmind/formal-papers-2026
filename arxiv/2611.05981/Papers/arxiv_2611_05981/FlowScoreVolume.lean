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

public import Papers.arxiv_2611_05981.FlowScoreWeight

/-!
# Expected free size of the weighted planted message
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Finset TreeFlow SoftField

variable {P : Params} {X : MarkedLaw} {A : Type} {p : A → ℝ} {v : A → Message}

private theorem countable_match {B : Type} {a : A → ℝ} {b : B → ℝ}
    {s : A → ℕ} {t : B → ℕ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hs : Summable (fun j ↦ b j * (t j : ℝ)))
    (he : ∀ N : ℕ, HasSum (fun i ↦ a i * (min (s i) N : ℕ))
      (∑' j, b j * (min (t j) N : ℕ))) :
    HasSum (fun i ↦ a i * (s i : ℝ)) (∑' j, b j * (t j : ℝ)) := by
  have hp (N : ℕ) (j : B) : 0 ≤ b j * ((min (t j) N : ℕ) : ℝ) :=
    mul_nonneg (hb j) (Nat.cast_nonneg _)
  have hq (N : ℕ) (j : B) : b j * ((min (t j) N : ℕ) : ℝ) ≤ b j * (t j : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) (hb j)
  have ht (N : ℕ) := Summable.of_nonneg_of_le (hp N) (hq N) hs
  have hu (U : Finset A) : ∑ i ∈ U, a i * (s i : ℝ) ≤ ∑' j, b j * (t j : ℝ) := by
    let N := U.sup s
    calc
      _ = ∑ i ∈ U, a i * (min (s i) N : ℕ) :=
        sum_congr rfl fun _ hi ↦ by rw [min_eq_left (le_sup hi)]
      _ ≤ ∑' j, b j * (min (t j) N : ℕ) :=
        sum_le_hasSum _ (fun i _ ↦ mul_nonneg (ha i) (Nat.cast_nonneg _)) (he N)
      _ ≤ _ := (ht N).tsum_le_tsum (hq N) hs
  have hf := summable_of_sum_le (fun i ↦ mul_nonneg (ha i) (Nat.cast_nonneg _)) hu
  apply hf.hasSum_iff.mpr
  refine le_antisymm (hf.tsum_le_of_sum_le hu) (hs.tsum_le_of_sum_le fun U ↦ ?_)
  let N := U.sup t
  calc
    _ = ∑ j ∈ U, b j * (min (t j) N : ℕ) :=
      sum_congr rfl fun _ hj ↦ by rw [min_eq_left (le_sup hj)]
    _ ≤ ∑' j, b j * (min (t j) N : ℕ) := (ht N).sum_le_tsum U fun j _ ↦ hp N j
    _ ≤ _ := hasSum_le (fun i ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_left _ _)) (ha i)) (he N) hf.hasSum

/-- The unnormalized f-weighted number of unrevealed variables. -/
@[expose] def volume (P : Params) (p : A → ℝ) (v : A → Message) :=
  ∑' i, P.S * p i * eval (fun z ↦ (z.2 : ℝ) / cosh z.1) (v i)

theorem volume_eq (h : Represents P p v X) : volume P p v = X.volume := by
  let a (i : A) := P.S * p i * eval (fun z ↦ 1 / cosh z.1) (v i)
  let s (i : A) := (data (v i)).2
  have hp (i : A) : 0 ≤ a i := mul_nonneg (mul_nonneg P.S_pos.le (h.nonneg _))
    (eval_nonneg (fun z ↦ one_div_nonneg.mpr (cosh_pos _).le) _)
  have hv : volume P p v = ∑' i, a i * (s i : ℝ) := by
    refine tsum_congr fun i ↦ ?_
    unfold a s
    cases v i with
    | none => simp [eval]
    | some z => simp only [eval, data, Option.getD_some]; ring
  rw [hv]
  refine (countable_match (s := s) hp h.measured.valid.reg.nonneg h.measured.finite ?_).tsum_eq
  intro N
  let f (z : Mark) : ℝ := (min z.2 N : ℕ)
  have hf : Probe f := ⟨fun _ ↦ Nat.cast_nonneg _, N,
    fun _ ↦ Nat.cast_le.mpr (min_le_right _ _)⟩
  refine (of_represents h f hf).congr_fun fun i ↦ ?_
  unfold a s
  cases v i with
  | none => simp [eval]
  | some z =>
    simp only [data, Option.getD_some, eval, symScore, f, TreeFlow.flip]
    have ht := cosh_pos z.1
    field_simp
    ring

end

end

end Papers.arxiv_2611_05981.FlowScore
