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

public import Papers.arxiv_2611_05981.CoreProduct

/-!
# Finite averages and pushforwards for random pinning
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

variable {A B : Type} [Fintype A] [Fintype B]

/-- Mean of a real observation under a finite probability law. -/
@[expose] def E (p : CoreLaw.Dist A) (f : A → ℝ) := ∑ x, p.wt x * f x

theorem E_const (p : CoreLaw.Dist A) (c : ℝ) : E p (fun _ ↦ c) = c := by
  rw [E, ← sum_mul, p.total, one_mul]

theorem E_congr {p : CoreLaw.Dist A} {f g : A → ℝ}
    (h : ∀ x, 0 < p.wt x → f x = g x) : E p f = E p g := by
  refine sum_congr rfl fun x _ ↦ ?_
  rcases (p.pos x).eq_or_lt with he|ht
  · simp [← he]
  · rw [h x ht]

theorem E_mono {p : CoreLaw.Dist A} {f g : A → ℝ}
    (h : ∀ x, 0 < p.wt x → f x ≤ g x) : E p f ≤ E p g := by
  refine sum_le_sum fun x _ ↦ ?_
  rcases (p.pos x).eq_or_lt with he|ht
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h x ht) ht.le

theorem E_le {p : CoreLaw.Dist A} {f : A → ℝ} {c : ℝ}
    (h : ∀ x, 0 < p.wt x → f x ≤ c) : E p f ≤ c :=
  (E_mono (g := fun _ ↦ c) h).trans_eq (E_const _ _)

theorem E_nonneg {p : CoreLaw.Dist A} {f : A → ℝ}
    (h : ∀ x, 0 < p.wt x → 0 ≤ f x) : 0 ≤ E p f :=
  (E_const p 0).symm.le.trans (E_mono h)

theorem E_add (p : CoreLaw.Dist A) (f g : A → ℝ) :
    E p (fun x ↦ f x + g x) = E p f + E p g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_sub (p : CoreLaw.Dist A) (f g : A → ℝ) :
    E p (fun x ↦ f x - g x) = E p f - E p g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_mul (p : CoreLaw.Dist A) (c : ℝ) (f : A → ℝ) :
    E p (fun x ↦ c * f x) = c * E p f := by
  simp only [E, mul_sum, mul_left_comm c]

theorem E_sum {C : Type} (p : CoreLaw.Dist A) (s : Finset C) (f : C → A → ℝ) :
    E p (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, E p (f i) := by
  simp only [E, mul_sum]
  exact sum_comm

theorem E_comm (p : CoreLaw.Dist A) (q : CoreLaw.Dist B) (f : A → B → ℝ) :
    E p (fun x ↦ E q (f x)) = E q (fun y ↦ E p (fun x ↦ f x y)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem E_sq (p : CoreLaw.Dist A) (f : A → ℝ) :
    E p f ^ 2 ≤ E p (fun x ↦ f x ^ 2) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun x ↦ p.wt x * f x)
    (f := p.wt) (g := fun x ↦ p.wt x * f x ^ 2) (fun x _ ↦ p.pos x)
    (fun x _ ↦ mul_nonneg (p.pos x) (sq_nonneg _)) (fun _ _ ↦ by ring_nf; exact le_rfl)
  rwa [p.total, one_mul] at h

/-- Law of the observation `J`. -/
@[expose] def imageLaw (p : CoreLaw.Dist A) (J : A → B) : CoreLaw.Dist B where
  wt b := p.pr (fun x ↦ J x = b)
  pos b := p.nonneg _
  total := by simpa only [true_and, p.all] using (p.partition (fun _ ↦ True) J).symm

theorem E_image (p : CoreLaw.Dist A) (J : A → B) (f : B → ℝ) :
    E (imageLaw p J) f = E p (fun x ↦ f (J x)) := by
  classical
  simp only [E, imageLaw, CoreLaw.Dist.pr, sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem image_pos {p : CoreLaw.Dist A} (J : A → B) {x : A} (hx : 0 < p.wt x) :
    0 < (imageLaw p J).wt (J x) := by
  classical
  exact hx.trans_le (single_le_sum (s := univ.filter fun y ↦ J y = J x)
    (fun i _ ↦ p.pos i) (mem_filter.mpr ⟨mem_univ _, rfl⟩))

end

end

end Papers.arxiv_2611_05981.Pinning
