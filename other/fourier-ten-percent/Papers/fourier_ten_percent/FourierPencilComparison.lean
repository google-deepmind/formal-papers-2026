/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierCenteredWords
import Mathlib.Tactic.GCongr

/-! Compare polynomial tests on two colors of a matched projection algebra
using the same finite word coefficients on both sides. -/

namespace Papers.fourier_ten_percent

public section

namespace FourierPencilComparison

open FourierCenteredWords

variable {S J : Type*}
/-- A finite expansion in real coefficients and words of labels. -/
abbrev Terms (S J : Type*) := List (Term S J)

/-- Multiply two word expansions by concatenating words and multiplying coefficients. -/
def product (p q : Terms S J) : Terms S J :=
  p.flatMap fun u => q.map fun v => (u.1*v.1,u.2++v.2)

/-- The natural power of a word expansion, with the empty word as its unit. -/
def raise (p : Terms S J) : ℕ → Terms S J
  | 0 => [(1,[])]
  | n+1 => product p (raise p n)

/-- The absolute coefficient sum of the word product. -/
theorem product_mass (p q : Terms S J) : mass (product p q)=mass p*mass q := by
  have single (a : Term S J) :
      mass (q.map fun b => (a.1*b.1,a.2++b.2)) = |a.1| * mass q := by
    induction q with
    | nil => simp [mass]
    | cons b q ih =>
      change |a.1 * b.1| + mass (q.map _) = |a.1| * (|b.1| + mass q)
      rw [abs_mul,ih,mul_add]
  induction p with
  | nil => simp [product,mass]
  | cons a p ih =>
    change mass ((q.map fun b => (a.1*b.1,a.2++b.2)) ++ product p q) =
      (|a.1|+mass p)*mass q
    have append (u v : Terms S J) : mass (u ++ v) = mass u + mass v := by
      simp [mass, List.map_append, List.sum_append]
    rw [append, single, ih, add_mul]

theorem raise_mass (p : Terms S J) (n : ℕ) : mass (raise p n)=(mass p)^n := by
  induction n with
  | zero => simp [raise,mass]
  | succ n ih => rw [raise,product_mass,ih,pow_succ']

theorem product_degree (p q : Terms S J) (d e : ℕ)
    (hd : ∀ u ∈ p, u.2.length ≤ d) (he : ∀ u ∈ q, u.2.length ≤ e) :
    ∀ u∈product p q, u.2.length≤d+e := by
  intro u hu
  obtain ⟨a,ha,hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨b,hb,rfl⟩ := List.mem_map.1 hu
  exact List.length_append.trans_le (Nat.add_le_add (hd a ha) (he b hb))

theorem raise_degree (p : Terms S J) (n : ℕ) (affine : ∀ u ∈ p, u.2.length ≤ 1) :
    ∀ u∈raise p n, u.2.length≤n := by
  induction n with
  | zero => simp [raise]
  | succ n ih =>
    intro u hu
    simpa [Nat.add_comm] using product_degree p (raise p n) 1 n affine ih u hu

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Evaluate a word as the ordered product of its labeled factors. -/
@[expose] def word (P : Label S J → A) (w : List (Label S J)) : A :=
  (w.map P).prod

/-- Sum the evaluations of the words with their real coefficients. -/
@[expose] def eval (P : Label S J → A) (p : Terms S J) : A :=
  evaluate (word P) p

/-- Concatenation implements the actual noncommutative product. -/
theorem product_evaluates (P : Label S J → A) (p q : Terms S J) :
    eval P (product p q)=eval P p*eval P q := by
  have one_term (a : Term S J) :
      eval P (q.map fun b => (a.1*b.1,a.2++b.2)) = (a.1 • word P a.2)*eval P q := by
    induction q with
    | nil => simp [eval,evaluate]
    | cons b q ih =>
      change (a.1*b.1) • word P (a.2++b.2) + eval P (q.map _) =
        (a.1 • word P a.2) * (b.1 • word P b.2 + eval P q)
      have hm : word P (a.2++b.2)=word P a.2*word P b.2 := by
        simp [word,List.prod_append]
      rw [ih, hm, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm a.1 b.1]
  induction p with
  | nil => simp [product,eval,evaluate]
  | cons a p ih =>
    have append (u v : Terms S J) : eval P (u++v)=eval P u+eval P v := by
      simp [eval,evaluate,List.map_append,List.sum_append]
    change eval P ((q.map fun b => (a.1*b.1,a.2++b.2)) ++ product p q) =
      (a.1 • word P a.2 + eval P p)*eval P q
    rw [append,one_term,ih,add_mul]

theorem raise_evaluates (P : Label S J → A) (p : Terms S J) (n : ℕ) :
    eval P (raise p n)=(eval P p)^n := by
  induction n with
  | zero => simp [raise,eval,evaluate,word]
  | succ n ih => rw [raise,product_evaluates,ih,pow_succ']

section Compare

variable {B M : Type*} [Ring B] [Algebra ℝ B] [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [DecidableEq S] [DecidableEq J]

/-- A simultaneous centered-word comparison extends to any finite polynomial
test with the absolute coefficient sum and the degree as its only costs. -/
theorem polynomial_error (α : Label S J → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (P : Label S J → A) (Q : Label S J → B)
    (hP : ∀ i j, i.1 = j.1 → P i * P j = (if i = j then 1 else 0 : ℝ) • P i)
    (hQ : ∀ i j, i.1 = j.1 → Q i * Q j = (if i = j then 1 else 0 : ℝ) • Q i)
    (L : A →ₗ[ℝ] M) (R : B →ₗ[ℝ] M) (p : Terms S J) (K : ℕ)
    (degree : ∀ u ∈ p, u.2.length ≤ K) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ v, Reduced v → v.length ≤ K →
      ‖L (word (centered α P) v) - R (word (centered α Q) v)‖ ≤ ε) :
    ‖L (eval P p)-R (eval Q p)‖≤mass p*(2^K*ε) := by
  have step (w : List (Label S J)) (hw : w.length≤K) :
      ‖L (word P w)-R (word Q w)‖≤2^K*ε := by
    have b := reduction_error α hα P Q hP hQ L R w hε
      (fun v hr hv => h v hr (hv.trans hw))
    exact b.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) hε)
  induction p with
  | nil => simp [eval,evaluate,mass]
  | cons t p ih =>
    have d := degree t (List.mem_cons_self)
    have dp : ∀ u∈p, u.2.length≤K := fun u hu => degree u (List.mem_cons_of_mem _ hu)
    change ‖L (t.1 • word P t.2 + eval P p) - R (t.1 • word Q t.2 + eval Q p)‖ ≤
      (|t.1|+mass p)*(2^K*ε)
    rw [map_add,map_add,map_smul,map_smul,add_sub_add_comm,← smul_sub,add_mul]
    apply (norm_add_le _ _).trans
    gcongr
    · simpa [norm_smul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_left (step t.2 d)
          (abs_nonneg t.1)
    · exact ih dp

/-- Powers of an affine pencil need centered-word observations only up to the
power's degree. The coefficient cost is exactly the affine entry mass raised
to that power. -/
theorem affine_power_error (α : Label S J → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (P : Label S J → A) (Q : Label S J → B)
    (hP : ∀ i j, i.1 = j.1 → P i * P j = (if i = j then 1 else 0 : ℝ) • P i)
    (hQ : ∀ i j, i.1 = j.1 → Q i * Q j = (if i = j then 1 else 0 : ℝ) • Q i)
    (L : A →ₗ[ℝ] M) (R : B →ₗ[ℝ] M) (p : Terms S J) (n : ℕ)
    (affine : ∀ u ∈ p, u.2.length ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ v, Reduced v → v.length ≤ n →
      ‖L (word (centered α P) v) - R (word (centered α Q) v)‖ ≤ ε) :
    ‖L ((eval P p)^n)-R ((eval Q p)^n)‖ ≤ (mass p)^n*(2^n*ε) := by
  simpa [raise_evaluates,raise_mass] using polynomial_error α hα P Q hP hQ L R (raise p n)
    n (raise_degree p n affine) hε h

end Compare
end FourierPencilComparison

end

end Papers.fourier_ten_percent
