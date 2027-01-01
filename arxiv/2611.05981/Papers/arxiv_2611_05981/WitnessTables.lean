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

public import Papers.arxiv_2611_05981.WitnessSeries

/-!
# Counting a Poisson cloud by its table of multiplicities
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {A B C M : Type} [Fintype A] [Fintype B] [Fintype C]
  [AddCommMonoid M] {p : A → ℝ} {q : B → ℝ} {c : C → ℝ}
  {y : A → M} {z : B → M} {u : C → M} {f : M → ℝ} {t : M}

/-- Factorial weight attached to a table of nonnegative occurrence counts. -/
@[expose] def factorial (p : A → ℝ) (d : A → ℕ) := ∏ i, p i ^ d i / (d i).factorial

theorem factorial_nonneg (hp : ∀ i, 0 ≤ p i) (d : A → ℕ) : 0 ≤ factorial p d :=
  prod_nonneg fun i _ ↦ div_nonneg (pow_nonneg (hp _) _) (by positivity)

/-- Each index contributes one mark per occurrence. -/
@[expose] def read (y : A → M) (d : A → ℕ) := ∑ i, d i • y i

theorem table_option {p : Option A → ℝ} (hp : ∀ i, 0 ≤ p i) (y : Option A → M)
    (hf : Probe f) (t : M)
    (ih : ∀ s, HasSum (fun d ↦ factorial (p ∘ some) d * f (s + read (y ∘ some) d))
      (series (p ∘ some) (y ∘ some) f s)) :
    HasSum (fun d ↦ factorial p d * f (t + read y d)) (series p y f t) := by
  let e := Equiv.piOptionEquivProd (α := A) (β := fun _ ↦ ℕ)
  rw [← e.symm.hasSum_iff]
  refine fibers (fun _ ↦ mul_nonneg (factorial_nonneg hp _) (hf.nonneg _))
    (fun j ↦ ?_) (series_option hp y hf t)
  refine ((ih (t + j • y none)).mul_left (p none ^ j / j.factorial)).congr_fun fun d ↦ ?_
  simp only [Function.comp_apply, factorial, read, Fintype.sum_option, Fintype.prod_option,
    add_assoc, mul_assoc]
  rfl

theorem table_equiv (e : A ≃ B) (hq : ∀ i, 0 ≤ q i) (z : B → M) (hf : Probe f) (t : M)
    (ih : HasSum (fun d ↦ factorial (q ∘ e) d * f (t + read (z ∘ e) d))
      (series (q ∘ e) (z ∘ e) f t)) :
    HasSum (fun d ↦ factorial q d * f (t + read z d)) (series q z f t) := by
  have he := series_reindex (p := q ∘ e) (y := z ∘ e) (z := z) (fun _ ↦ hq _) hq hf
    (fun g _ ↦ e.sum_comp (fun i ↦ q i * g (z i))) t
  rw [← he, ← (e.arrowCongr (Equiv.refl ℕ)).hasSum_iff]
  refine ih.congr_fun fun d ↦ ?_
  rw [Function.comp_apply, factorial, factorial, read, read, ← e.sum_comp
    (fun i ↦ (e.arrowCongr (Equiv.refl ℕ) d) i • z i), ← e.prod_comp
      (fun i ↦ q i ^ (e.arrowCongr (Equiv.refl ℕ) d) i /
        ((e.arrowCongr (Equiv.refl ℕ) d) i).factorial)]
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Equiv.refl_apply]

theorem table_series (hp : ∀ i, 0 ≤ p i) (y : A → M) (hf : Probe f) (t : M) :
    HasSum (fun d ↦ factorial p d * f (t + read y d)) (series p y f t) := by
  refine Fintype.induction_empty_option (P := fun A [Fintype A] ↦
    ∀ p : A → ℝ, (∀ i, 0 ≤ p i) → ∀ (y : A → M) (t : M),
      HasSum (fun d ↦ factorial p d * f (t + read y d)) (series p y f t))
    ?_ ?_ ?_ A p hp y t
  · intro A B _ e ih q hq z t
    let : Fintype A := Fintype.ofEquiv B e.symm
    exact table_equiv e hq z hf t (ih _ (fun _ ↦ hq _) _ _)
  · intro p _ y t
    rw [series_empty p y hf]
    simp [factorial, read]
  · intro A _ ih p hp y t
    exact table_option hp y hf t (fun s ↦ ih _ (fun _ ↦ hp _) _ s)

/-- Product summation for a fixed alphabet size. -/
def Factors (A : Type) [Fintype A] :=
  ∀ (g : A → ℕ → ℝ) (b : A → ℝ), (∀ i j, 0 ≤ g i j) → (∀ i, HasSum (g i) (b i)) →
    HasSum (fun d : A → ℕ ↦ ∏ i, g i (d i)) (∏ i, b i)

theorem factors_equiv (e : A ≃ B) (ih : Factors A) : Factors B := by
  intro g b hg hb
  rw [← e.prod_comp b, ← (e.arrowCongr (Equiv.refl ℕ)).hasSum_iff]
  refine (ih (g ∘ e) (b ∘ e) (fun i ↦ hg (e i)) (fun i ↦ hb (e i))).congr_fun fun d ↦ ?_
  rw [Function.comp_apply, ← e.prod_comp (fun i ↦ g i (e.arrowCongr (Equiv.refl ℕ) d i))]
  simp

theorem factors_option (ih : Factors A) : Factors (Option A) := by
  intro g b hg hb
  let e := Equiv.piOptionEquivProd (α := A) (β := fun _ ↦ ℕ)
  rw [Fintype.prod_option, ← e.symm.hasSum_iff]
  have hp (d : Option A → ℕ) : 0 ≤ ∏ i, g i (d i) := prod_nonneg fun i _ ↦ hg i (d i)
  refine fibers (fun i ↦ hp (e.symm i)) (fun j ↦ ?_)
    ((hb none).mul_right (∏ i, b (some i)))
  refine ((ih (g ∘ some) (b ∘ some) (fun i ↦ hg (some i)) (fun i ↦ hb (some i))).mul_left
    (g none j)).congr_fun fun d ↦ ?_
  rw [Function.comp_apply, Fintype.prod_option]
  rfl

/-- Factorization for independent counts on a finite alphabet. -/
theorem prod_series {g : A → ℕ → ℝ} {b : A → ℝ} (hg : ∀ i j, 0 ≤ g i j)
    (hb : ∀ i, HasSum (g i) (b i)) :
    HasSum (fun d : A → ℕ ↦ ∏ i, g i (d i)) (∏ i, b i) := by
  refine Fintype.induction_empty_option (P := fun A [Fintype A] ↦ Factors A)
    ?_ ?_ (fun _ _ ↦ factors_option) A g b hg hb
  · intro A B _ e ih
    let : Fintype A := Fintype.ofEquiv B e.symm
    exact factors_equiv e ih
  · intro g b _ _
    simp

end

end

end Papers.arxiv_2611_05981.Witness
