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

public import Papers.arxiv_2611_05981.GraphOrdering

/-!
# Uniform density comparison for ordered incident clauses
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {n d N : ℕ}

/-- A partner clause sampled with a uniform independent ordering. -/
@[expose] def ordered (h : d ≤ n) : CoreLaw.Dist (Ordered n d) :=
  pair (flat _ (Fintype.card_pos (α := Equiv.Perm (Fin d)))) (pair fair (clauseLaw h))

/-- Flatten the ordered partners to a single tuple for pinning. -/
@[expose] def partners (x : Fin N → Ordered n d) := (rows N d (Fin n)).symm (order ∘ x)

theorem partners_at (x : Fin N → Ordered n d) (j : Fin N) (i : Fin d) :
    partners x (finProdFinEquiv (j, i)) = order (x j) i := by
  rw [← rows_apply (partners x) j i, partners, Equiv.apply_symm_apply]
  rfl

theorem tuple_injective :
    Function.Injective (fun x : Fin N → Ordered n d ↦ (partners x, pattern ∘ x)) := by
  intro x y h
  have hi : order ∘ x = order ∘ y :=
    (rows N d (Fin n)).symm.injective (congrArg Prod.fst h)
  have hs : pattern ∘ x = pattern ∘ y := congrArg Prod.snd h
  exact funext fun j ↦ ordered_inj n d (Prod.ext (congrFun hi j) (congrFun hs j))

theorem fair_wt (b : Bool) : fair.wt b = (2 : ℝ)⁻¹ := by
  cases b <;> norm_num [fair, bern, signed]

theorem ordered_wt (h : d ≤ n) (x : Ordered n d) :
    (ordered h).wt x = (n.descFactorial d : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ d) := by
  simp only [ordered, pair, flat, clauseLaw, fair_wt, Fintype.card_perm,
    Fintype.card_fin, card_randomClause, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv, inv_pow]
  ring

/-- Ratio of the numbers of unrestricted and injective child arrays. -/
@[expose] def ratio (n d N : ℕ) := (((n : ℝ) ^ d) / n.descFactorial d) ^ N

theorem ratio_nonneg (n d N : ℕ) : 0 ≤ ratio n d N := by unfold ratio; positivity

theorem tuple_density (hn : 0 < n) (h : d ≤ n) (x : Fin N → Ordered n d)
    (I : Fin (N * d) → Fin n) (s : Fin N → Signs d) :
    (iid (ordered h) N).wt x = ratio n d N *
      (sites hn (N * d)).wt I * (iid (literals d) N).wt s := by
  have h₁ (b : Signs d) : (literals d).wt b = (2 : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ d := by
    simp [literals, pair, iid, CoreLaw.draw, fair_wt]
  simp only [sites, iid, CoreLaw.draw, ordered_wt, h₁, uniformIdx, prod_const, card_univ,
    Fintype.card_fin, ratio, mul_pow, div_pow, inv_pow]
  rw [Nat.mul_comm N d, pow_mul, div_eq_mul_inv, mul_right_comm _ _ ((_ ^ d) ^ N)⁻¹,
    mul_inv_cancel₀ (by positivity), one_mul]

theorem ordered_le (hn : 0 < n) (h : d ≤ n)
    (f : (Fin N → Ordered n d) → ℝ) (g : (Fin (N * d) → Fin n) → (Fin N → Signs d) → ℝ)
    (hg : ∀ I s, 0 ≤ g I s) (hf : ∀ x, f x ≤ g (partners x) (pattern ∘ x)) :
    E (iid (ordered h) N) f ≤ ratio n d N *
      E (sites hn (N * d)) (fun I ↦ E (iid (literals d) N) (g I)) := by
  classical
  let μ := pair (sites hn (N * d)) (iid (literals d) N)
  let β := fun x : Fin N → Ordered n d ↦ (partners x, pattern ∘ x)
  let T := fun z ↦ μ.wt z * g z.1 z.2
  have he : E μ (fun z ↦ g z.1 z.2) = ∑ z, T z := rfl
  rw [E_pair] at he
  rw [he]
  have ht := sum_le_univ_sum_of_nonneg
    (fun z ↦ mul_nonneg (μ.pos z) (hg z.1 z.2)) (s := univ.image β)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (ratio_nonneg n d N))
  rw [sum_image (show Set.InjOn β _ from tuple_injective.injOn), mul_sum, E]
  refine sum_le_sum fun x _ ↦ ?_
  apply le_trans (mul_le_mul_of_nonneg_left (hf x) ((iid (ordered h) N).pos x))
  rw [tuple_density hn h x (partners x) (pattern ∘ x)]
  simp only [μ, β, pair, mul_assoc]
  exact le_rfl

open Filter
open scoped Topology

theorem descending_limit (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial d : ℝ) / n ^ d) atTop (𝓝 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (d : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at ht
    have hh := ht.mul ih
    rw [one_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop d, eventually_ge_atTop 1] with n h hn
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h, pow_succ]
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp

theorem ratio_limit (d N : ℕ) :
    Tendsto (fun n : ℕ ↦ ratio n d N) atTop (𝓝 1) := by
  simpa only [Function.comp_def, ratio, inv_div, inv_one, one_pow] using
    ((descending_limit d).inv₀ one_ne_zero).pow N

/-- Include independent random orders without changing the restored formula. -/
theorem E_ordered (h : d ≤ n) (f : (Fin N → Spoke n d) → ℝ) :
    E (iid (pair fair (clauseLaw h)) N) f =
      E (iid (ordered h) N) (fun x ↦ f (Prod.snd ∘ x)) := by
  conv_rhs => rw [ordered, E_iid_pair]
  simp only [Function.comp_def, E_const]

end

end

end Papers.arxiv_2611_05981.GraphLaw
