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

public import Papers.fourier_ten_percent.RandomFrameOpenPath
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite-product color laws and open paths through several independently colored bases.
The distribution may depend on both the basis and the site, and different letters at
the same site may depend on the same sampled color. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace RandomColorOpenPath
open Finset
open scoped ComplexConjugate

/-- A probability distribution on the finite color space at each site. -/
structure Law (S Ω : Type*) [Fintype Ω] where
  /-- Probability mass assigned to each color at a site. -/
  p : S → Ω → ℝ
  nonneg : ∀ s ω, 0 ≤ p s ω
  total : ∀ s, ∑ ω, p s ω = 1

/-- Product probability of a particular assignment of colors to sites. -/
@[expose] def mass {S Ω : Type*} [Fintype S] [Fintype Ω] (P : Law S Ω) (σ : S → Ω) : ℝ :=
  ∏ s, P.p s (σ s)

theorem mass_nonneg {S Ω : Type*} [Fintype S] [Fintype Ω] (P : Law S Ω) (σ : S → Ω) :
    0≤mass P σ := prod_nonneg (fun s _ => P.nonneg s (σ s))

open Classical in
theorem mass_one {S Ω : Type*} [Fintype S] [Fintype Ω] (P : Law S Ω) :
    ∑ σ:S→Ω, mass P σ=1 := by
  classical
  have h := (prod_univ_sum (fun _:S => (univ:Finset Ω)) P.p).symm
  simpa [mass,P.total] using h

/-- A fixed coordinate assignment, with an independently sampled color per site. -/
@[expose] def mono {A S Ω : Type*} [Fintype A]
    (letter : A → Ω → ℝ) (q : A → S) (σ : S → Ω) : ℝ :=
  ∏ a, letter a (σ (q a))

open Classical in
/-- Expected product of letter values for the given assignment of positions to sites. -/
def moment {A S Ω : Type*} [Fintype A] [Fintype S] [Fintype Ω]
    (P : Law S Ω) (letter : A → Ω → ℝ) (q : A → S) : ℝ :=
  ∑ σ:S→Ω, mass P σ*mono letter q σ

open Classical in
theorem factor_moment {A S Ω : Type*} [Fintype A] [Fintype S] [Fintype Ω]
    (P : Law S Ω) (letter : A → Ω → ℝ) (q : A → S) :
    moment P letter q = ∏ s, ∑ ω, P.p s ω * ∏ a∈univ.filter (q · = s),letter a ω := by
  classical
  have fibers (σ : S→Ω) : mono letter q σ =
      ∏ s, ∏ a∈univ.filter (q · = s),letter a (σ s) := by
    rw [mono,← univ.prod_fiberwise q (fun a => letter a (σ (q a)))]
    exact prod_congr rfl (fun s _ => prod_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2]))
  simp_rw [moment,mass,fibers,← prod_mul_distrib]
  simpa using (prod_univ_sum (fun _:S => (univ:Finset Ω))
    (fun s ω => P.p s ω * ∏ a∈univ.filter (q · = s),letter a ω)).symm

open Classical in
theorem singleton_cancel {A S Ω : Type*} [Fintype A] [Fintype S] [Fintype Ω]
    (P : Law S Ω) (letter : A → Ω → ℝ) (q : A → S)
    (center : ∀ a, ∑ ω, P.p (q a) ω * letter a ω = 0)
    (s : S) (single : (univ.filter (q · = s)).card = 1) :
    moment P letter q=0 := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp single
  have qa : q a=s := by
    have h : a∈univ.filter (q · = s) := by rw [ha]; simp
    exact (mem_filter.mp h).2
  rw [factor_moment]
  apply prod_eq_zero (mem_univ s)
  simpa [ha,qa] using center a

theorem moment_abs_le {A S Ω : Type*} [Fintype A] [Fintype S] [Fintype Ω]
    (P : Law S Ω) (letter : A → Ω → ℝ) (q : A → S)
    (cap : ∀ a ω, |letter a ω| ≤ 1) : |moment P letter q| ≤ 1 := by
  classical
  have cap' (σ : S→Ω) : |mono letter q σ|≤1 := by
    rw [mono,abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun a _ => cap a _)
  calc
    _ ≤ ∑ σ:S→Ω, |mass P σ*mono letter q σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ:S→Ω, mass P σ := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul,abs_of_nonneg (mass_nonneg P σ)]
      exact mul_le_of_le_one_right (mass_nonneg P σ) (cap' σ)
    _ = _ := mass_one P

/-- A deterministic coefficient can depend on every interior coordinate. The
random factors use the prescribed basis and site, with no restriction on reuse. -/
@[expose] def pathSum {A B I Ω : Type*} [Fintype A] [DecidableEq A] [Fintype I]
    (basis : A → B) (letter : A → I → Ω → ℝ) (c : (A → I) → ℂ) (σ : B × I → Ω) : ℂ :=
  ∑ g:A→I,c g*(mono (fun a => letter a (g a)) (fun a => (basis a,g a)) σ:ℂ)

open Classical in
private theorem product_expand {T A B I Ω : Type*}
    [Fintype T] [Fintype A] [DecidableEq A] [Fintype I]
    (basis : T → A → B) (letter : T → A → I → Ω → ℝ) (c : T → (A → I) → ℂ) (σ : B × I → Ω) :
    (∏ t,pathSum (basis t) (letter t) (c t) σ) =
      ∑ f:T×A→I,(∏ t,c t (fun a => f (t,a)))*
        (mono (fun x:T×A => letter x.1 x.2 (f x)) (fun x => (basis x.1 x.2,f x)) σ:ℂ) := by
  classical
  calc
    _ = ∑ g:T→A→I,∏ t,c t (g t)*
        (mono (fun a => letter t a (g t a)) (fun a => (basis t a,g t a)) σ:ℂ) := by
      simpa [pathSum] using prod_univ_sum (fun _:T => (univ:Finset (A→I)))
        (fun t g => c t g*(mono (fun a => letter t a (g a)) (fun a => (basis t a,g a)) σ:ℂ))
    _ = _ := by
      refine Fintype.sum_equiv (Equiv.curry T A I).symm _ _ (fun g => ?_)
      rw [prod_mul_distrib]
      simp [mono,Fintype.prod_prod_type,Complex.ofReal_prod]

open Classical in
theorem mixed_expansion {T A B I Ω : Type*}
    [Fintype T] [Fintype A] [DecidableEq A] [Fintype B] [Fintype I] [Fintype Ω]
    (P : Law (B × I) Ω) (basis : T → A → B) (letter : T → A → I → Ω → ℝ) (c : T → (A → I) → ℂ) :
    (∑ σ:B×I→Ω,(mass P σ:ℂ)*∏ t,pathSum (basis t) (letter t) (c t) σ) =
      ∑ f:T×A→I,(∏ t,c t (fun a => f (t,a)))*
        (moment P (fun x:T×A => letter x.1 x.2 (f x)) (fun x => (basis x.1 x.2,f x)):ℂ) := by
  classical
  simp_rw [product_expand,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp only [moment,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  refine Finset.sum_congr (by ext σ; simp) ?_
  intro σ _
  ring

open Classical in
/-- A singleton raw site also gives a singleton basis-site pair. Counting only
raw sites keeps the bound independent of the number of available bases. -/
theorem mixed_moment_bound {T A B I Ω : Type*}
    [Fintype T] [Fintype A] [DecidableEq A] [Fintype B] [Fintype I] [Nonempty I] [Fintype Ω]
    (P : Law (B × I) Ω) (basis : T → A → B) (letter : T → A → I → Ω → ℝ)
    (center : ∀ t a i, ∑ ω, P.p (basis t a, i) ω * letter t a i ω = 0)
    (bounded : ∀ t a i ω, |letter t a i ω| ≤ 1)
    (c : T → (A → I) → ℂ) {M : ℝ} (pos : 0 ≤ M) (cap : ∀ t g, ‖c t g‖ ≤ M)
    (h : ℕ) (size : Fintype.card (T × A) ≤ 2 * h) :
    ‖∑ σ:B×I→Ω,(mass P σ:ℂ)*∏ t,pathSum (basis t) (letter t) (c t) σ‖ ≤
      ((h^(Fintype.card (T×A))*(Fintype.card I)^h:ℕ):ℝ)*M^(Fintype.card T) := by
  classical
  let good := univ.filter (fun f:T×A→I => ∀ i,(univ.filter (f · = i)).card≠1)
  let C (f : T×A→I) := ∏ t,c t (fun a => f (t,a))
  let m (f : T×A→I) := moment P (fun x:T×A => letter x.1 x.2 (f x))
    (fun x => (basis x.1 x.2,f x))
  have red : ∑ f∈good,C f*(m f:ℂ) =∑ f:T×A→I,C f*(m f:ℂ) := by
    apply sum_subset (subset_univ _)
    intro f _ bad
    simp only [good,mem_filter,mem_univ,true_and,not_forall,not_not] at bad
    obtain ⟨i,hit⟩ := bad
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hit
    have fx : f x=i := by
      have hh : x∈univ.filter (f · = i) := by rw [hx]; simp
      exact (mem_filter.mp hh).2
    have single : univ.filter (fun y:T×A => (basis y.1 y.2,f y)=(basis x.1 x.2,i))={x} := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro eq
        have fy := congrArg Prod.snd eq
        have hy : y∈univ.filter (f · = i) := mem_filter.mpr ⟨mem_univ _,fy⟩
        simpa [hx] using hy
      · rintro rfl
        rw [fx]
    have zero : m f=0 := singleton_cancel P _ _ (fun y => center y.1 y.2 (f y))
      (basis x.1 x.2,i) (by
        apply card_eq_one.mpr
        refine ⟨x, ?_⟩
        ext y
        simpa only [mem_filter,mem_univ,true_and,mem_singleton] using Finset.ext_iff.mp single y)
    rw [zero,Complex.ofReal_zero,mul_zero]
  have ccap (f : T×A→I) : ‖C f‖≤M^(Fintype.card T) := by
    unfold C
    rw [norm_prod]
    simpa using prod_le_prod₀ (fun t (_:t∈(univ:Finset T)) => norm_nonneg (c t (fun a => f (t,a))))
      (fun t _ => cap t (fun a => f (t,a)))
  rw [mixed_expansion]
  change ‖∑ f:T×A→I,C f*(m f:ℂ)‖≤_
  rw [← red]
  calc
    _ ≤ ∑ f∈good,‖C f*(m f:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _∈good,M^(Fintype.card T) := by
      apply sum_le_sum
      intro f _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have h₁ : |m f|≤1 := moment_abs_le P _ _ (fun x ω => bounded x.1 x.2 (f x) ω)
      exact (mul_le_of_le_one_right (norm_nonneg _) h₁).trans (ccap f)
    _ = (good.card:ℝ)*M^(Fintype.card T) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg pos _)
      exact_mod_cast RandomFrameOpenPath.repeated_count (A:=T×A) (I:=I) h size

open Classical in
theorem absolute_moment {A B I Ω : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype I] [Nonempty I] [Fintype Ω]
    (P : Law (B × I) Ω) (basis : A → B) (letter : A → I → Ω → ℝ)
    (center : ∀ a i, ∑ ω, P.p (basis a, i) ω * letter a i ω = 0)
    (bounded : ∀ a i ω, |letter a i ω| ≤ 1)
    (c : (A → I) → ℂ) {M : ℝ} (pos : 0 ≤ M) (cap : ∀ g, ‖c g‖ ≤ M) (r : ℕ) :
    (∑ σ:B×I→Ω,mass P σ*‖pathSum basis letter c σ‖^(2*r)) ≤
      (((r*Fintype.card A)^(2*r*Fintype.card A)*(Fintype.card I)^(r*Fintype.card A):ℕ):ℝ)*
        M^(2*r) := by
  classical
  let C : (Fin r⊕Fin r)→(A→I)→ℂ := Sum.elim (fun _ => c) (fun _ f => conj (c f))
  have bounds (t : Fin r⊕Fin r) (g) : ‖C t g‖≤M := by
    cases t <;> simpa [C] using cap g
  have conjugate (σ : B×I→Ω) :
      pathSum basis letter (fun f => conj (c f)) σ=conj (pathSum basis letter c σ) := by
    simp [pathSum,map_sum,map_mul]
  have copies (σ : B×I→Ω) :
      (∏ t,pathSum basis letter (C t) σ)=(‖pathSum basis letter c σ‖^(2*r):ℝ) := by
    rw [Fintype.prod_sum_type]
    simp only [C,Sum.elim_inl,Sum.elim_inr,conjugate,prod_const,card_univ,Fintype.card_fin,
      ← mul_pow,Complex.mul_conj,← Complex.ofReal_pow,Complex.normSq_eq_norm_sq,pow_mul]
  have size : Fintype.card ((Fin r⊕Fin r)×A)=2*r*Fintype.card A := by
    simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,two_mul]
  have estimate := mixed_moment_bound P (fun _ => basis) (fun _ => letter) (fun _ => center)
    (fun _ => bounded) C pos bounds (r*Fintype.card A) (by rw [size,Nat.mul_assoc])
  simp_rw [copies] at estimate
  have nonnegative : 0≤∑ σ:B×I→Ω,mass P σ*‖pathSum basis letter c σ‖^(2*r) :=
    sum_nonneg (fun σ _ => mul_nonneg (mass_nonneg P σ) (pow_nonneg (norm_nonneg _) _))
  simp_rw [← Complex.ofReal_mul] at estimate
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nonnegative] at estimate
  simpa only [size,Fintype.card_sum,Fintype.card_fin,two_mul] using estimate

/-- Product of deterministic transition entries for k interior indices, starting
at edge offset. Each edge may be a different complex matrix. -/
def pathCoeff {I : Type*} (edge : ℕ → Matrix I I ℂ) (offset k : ℕ)
    (i j : I) (f : Fin k → I) : ℂ :=
  match k with
  | 0 => edge offset i j
  | k+1 => edge offset i (f 0)*pathCoeff edge (offset+1) k (f 0) j (fun l => f l.succ)

theorem pathCoeff_bound {I : Type*} (edge : ℕ → Matrix I I ℂ)
    {b : ℝ} (pos : 0 ≤ b) (flat : ∀ q i j, ‖edge q i j‖ ≤ b)
    (offset k : ℕ) (i j : I) (f : Fin k → I) : ‖pathCoeff edge offset k i j f‖≤b^(k+1) := by
  induction k generalizing offset i with
  | zero => simpa [pathCoeff] using flat offset i j
  | succ k ih =>
    rw [pathCoeff,norm_mul,pow_succ' b (k+1)]
    exact mul_le_mul (flat offset i _) (ih _ _ _) (norm_nonneg _) pos

open Classical in
/-- Actual open matrix product with a potentially different basis, site-color
function and transition matrix at each position. -/
@[expose] def openWord {B I Ω : Type*} [Fintype I] (edge : ℕ → Matrix I I ℂ)
    (basis : ℕ → B) (letter : ℕ → I → Ω → ℝ) (σ : B × I → Ω) (offset k : ℕ) : Matrix I I ℂ :=
  match k with
  | 0 => edge offset
  | k+1 => edge offset * Matrix.diagonal (fun i => (letter offset i (σ (basis offset,i)):ℂ)) *
      openWord edge basis letter σ (offset+1) k

private theorem open_succ {B I Ω : Type*} [Fintype I]
    (edge : ℕ → Matrix I I ℂ) (basis : ℕ → B) (letter : ℕ → I → Ω → ℝ) (σ : B × I → Ω)
    (offset k : ℕ) (i j : I) :
    pathSum (fun a:Fin (k+1) => basis (offset+a)) (fun a:Fin (k+1) => letter (offset+a))
      (pathCoeff edge offset (k+1) i j) σ =
      ∑ l,edge offset i l*(letter offset l (σ (basis offset,l)):ℂ)*
        pathSum (fun a:Fin k => basis ((offset+1)+a)) (fun a:Fin k => letter ((offset+1)+a))
          (pathCoeff edge (offset+1) k l j) σ := by
  classical
  unfold pathSum
  rw [← (Fin.consEquiv (fun _:Fin (k+1) => I)).sum_comp
    (fun f => pathCoeff edge offset (k+1) i j f*
      (mono (fun a:Fin (k+1) => letter (offset+a) (f a))
        (fun a:Fin (k+1) => (basis (offset+a),f a)) σ:ℂ))]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro l _
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  simp only [pathCoeff,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,mono,Fin.prod_univ_succ,
    Fin.val_zero,Fin.val_succ,Nat.add_zero,Complex.ofReal_mul]
  ring

theorem open_entry {B I Ω : Type*} [Fintype I] (edge : ℕ → Matrix I I ℂ)
    (basis : ℕ → B) (letter : ℕ → I → Ω → ℝ) (σ : B × I → Ω) (offset k : ℕ) (i j : I) :
    openWord edge basis letter σ offset k i j =
      pathSum (fun a:Fin k => basis (offset+a)) (fun a:Fin k => letter (offset+a))
        (pathCoeff edge offset k i j) σ := by
  classical
  induction k generalizing offset i with
  | zero => simp [openWord,pathSum,pathCoeff,mono]
  | succ k ih =>
    rw [openWord,Matrix.mul_apply,open_succ]
    apply sum_congr rfl
    intro l _
    rw [Matrix.mul_diagonal,ih]

open Classical in
theorem open_word_moment {B I Ω : Type*} [Fintype B] [Fintype I] [Nonempty I] [Fintype Ω]
    (P : Law (B × I) Ω) (edge : ℕ → Matrix I I ℂ) (basis : ℕ → B) (letter : ℕ → I → Ω → ℝ)
    (center : ∀ q i, ∑ ω, P.p (basis q, i) ω * letter q i ω = 0)
    (bounded : ∀ q i ω, |letter q i ω| ≤ 1)
    {b : ℝ} (pos : 0 ≤ b) (flat : ∀ q i j, ‖edge q i j‖ ≤ b)
    (offset k r : ℕ) (i j : I) :
    (∑ σ:B×I→Ω,mass P σ * ‖openWord edge basis letter σ offset k i j‖^(2*r)) ≤
      (((r*k)^(2*r*k)*(Fintype.card I)^(r*k):ℕ):ℝ)*(b^(k+1))^(2*r) := by
  simp_rw [open_entry]
  simpa using absolute_moment P (fun a:Fin k => basis (offset+a))
    (fun a:Fin k => letter (offset+a)) (fun a i => center (offset+a) i)
    (fun a i ω => bounded (offset+a) i ω) (pathCoeff edge offset k i j) (pow_nonneg pos _)
    (pathCoeff_bound edge pos flat offset k i j) r

open Classical in
/-- The finite bound at square-root incoherence is independent of the number of
available bases and of the individual color masses. -/
theorem flat_open_moment {B I Ω : Type*} [Fintype B] [Fintype I] [Nonempty I] [Fintype Ω]
    (P : Law (B × I) Ω) (edge : ℕ → Matrix I I ℂ) (basis : ℕ → B) (letter : ℕ → I → Ω → ℝ)
    (center : ∀ q i, ∑ ω, P.p (basis q, i) ω * letter q i ω = 0)
    (bounded : ∀ q i ω, |letter q i ω| ≤ 1)
    {C : ℝ} (pos : 0 ≤ C) (flat : ∀ q i j, ‖edge q i j‖ ≤ C / Real.sqrt (Fintype.card I))
    (offset k r : ℕ) (i j : I) :
    (∑ σ:B×I→Ω,mass P σ * ‖openWord edge basis letter σ offset k i j‖^(2*r)) ≤
      ((r*k:ℕ):ℝ)^(2*r*k)*C^(2*r*(k+1))/(Fintype.card I:ℝ)^r := by
  let n : ℝ := Fintype.card I
  have hn : 0<n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α:=I))
  have base : n*(C/Real.sqrt n)^2=C^2 := by rw [div_pow,Real.sq_sqrt hn.le]; field_simp
  have step : n^r*n^(r*k)*((C/Real.sqrt n)^(k+1))^(2*r)=C^(2*r*(k+1)) := by
    calc
      _ = (n*(C/Real.sqrt n)^2)^(r*(k+1)) := by ring
      _ = _ := by rw [base]; ring
  have estimate :=
      open_word_moment P edge basis letter center bounded (div_nonneg pos (Real.sqrt_nonneg _))
    flat offset k r i j
  push_cast at estimate ⊢
  change _ ≤ _*n^(r*k)*((C/Real.sqrt n)^(k+1))^(2*r) at estimate
  apply (le_div_iff₀ (pow_pos hn r)).mpr
  calc
    _ ≤ ((r:ℝ)*k)^(2*r*k)*n^(r*k)*((C/Real.sqrt n)^(k+1))^(2*r)*n^r :=
      mul_le_mul_of_nonneg_right estimate (pow_nonneg hn.le _)
    _ = _ := by rw [← step]; ring

open Classical in
/-- Exact all-endpoint tail in the finite product color law. -/
theorem flat_open_tail {B I Ω : Type*} [Fintype B] [Fintype I] [Nonempty I] [Fintype Ω]
    (P : Law (B × I) Ω) (edge : ℕ → Matrix I I ℂ) (basis : ℕ → B) (letter : ℕ → I → Ω → ℝ)
    (center : ∀ q i, ∑ ω, P.p (basis q, i) ω * letter q i ω = 0)
    (bounded : ∀ q i ω, |letter q i ω| ≤ 1)
    {C : ℝ} (pos : 0 ≤ C) (flat : ∀ q i j, ‖edge q i j‖ ≤ C / Real.sqrt (Fintype.card I))
    (offset k r : ℕ) {η : ℝ} (threshold : 0 < η) :
    (∑ σ ∈ univ.filter (fun v:B×I→Ω => ∃ i j, η≤‖openWord edge basis letter v offset k i j‖),
        mass P σ) ≤
      (Fintype.card I:ℝ)^2 * (((r*k:ℕ):ℝ)^(2*r*k)*C^(2*r*(k+1))/(Fintype.card I:ℝ)^r) /
        η^(2*r) := by
  classical
  let bad := univ.filter (fun v:B×I→Ω => ∃ i j, η≤‖openWord edge basis letter v offset k i j‖)
  let power (σ:B×I→Ω) (i j : I) := ‖openWord edge basis letter σ offset k i j‖^(2*r)
  have posP := mass_nonneg P
  have p0 (σ i j) : 0≤power σ i j := pow_nonneg (norm_nonneg _) _
  have pointwise (σ : B×I→Ω) (mem : σ∈bad) : η^(2*r) ≤ ∑ i,∑ j,power σ i j := by
    obtain ⟨i,j,hit⟩ := (mem_filter.mp mem).2
    calc
      _ ≤ power σ i j := pow_le_pow_left₀ threshold.le hit _
      _ ≤ ∑ l,power σ i l := single_le_sum (fun l _ => p0 σ i l) (mem_univ j)
      _ ≤ _ := single_le_sum (fun i _ => sum_nonneg (fun j _ => p0 σ i j)) (mem_univ i)
  apply (le_div_iff₀ (pow_pos threshold _)).mpr
  change (∑ σ∈bad,mass P σ)*η^(2*r)≤_
  rw [sum_mul]
  calc
    _ ≤ ∑ σ∈bad,mass P σ*∑ i,∑ j,power σ i j :=
      sum_le_sum (fun σ h => mul_le_mul_of_nonneg_left (pointwise σ h) (posP σ))
    _ ≤ ∑ σ,mass P σ*∑ i,∑ j,power σ i j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun σ _ _ => mul_nonneg (posP σ)
        (sum_nonneg (fun i _ => sum_nonneg (fun j _ => p0 σ i j))))
    _ = ∑ i,∑ j,∑ σ,mass P σ*power σ i j := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ _:I,∑ _:I,((r*k:ℕ):ℝ)^(2*r*k)*C^(2*r*(k+1))/(Fintype.card I:ℝ)^r :=
      sum_le_sum (fun i _ => sum_le_sum
          (fun j _ => flat_open_moment P edge basis letter center bounded pos flat offset k r i j))
    _ = _ := by simp; ring

end RandomColorOpenPath

end

end Papers.fourier_ten_percent
