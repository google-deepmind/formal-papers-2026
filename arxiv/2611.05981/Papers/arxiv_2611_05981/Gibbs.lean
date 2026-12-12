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

public import Papers.arxiv_2611_05981.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Gibbs weights, separation and posterior variance

Condition throughout on a fixed finite indexed formula and the realized boundary weights.
Swapping the interiors of two assignments with the same boundary preserves their joint mass.
This proves conditional independence and the finite-tree inequality used in (6.3) without
a stationarity or independence assumption on the realized weights.
-/

namespace Papers.arxiv_2611_05981

public section

namespace Gibbs

open Finset

noncomputable section

variable {n m : ℕ} {F : Formula n m} {P B I O : Finset (Fin n)} {o : Fin n}
  {x y : Assignment n} {p : Fin n → ℝ} {μ : Assignment n → ℝ}

/-- The boundary factor is the probability of the observed bit. -/
def factor (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The unnormalized weight in Definition 6.1, for a realized boundary `P` and weights `p`. -/
def weight (F : Formula n m) (P : Finset (Fin n)) (p : Fin n → ℝ) (x : Assignment n) : ℝ :=
  if Satisfies F univ x then ∏ i ∈ P, factor (p i) (x i) else 0

/-- The partition function sums over every assignment. -/
def partition (F : Formula n m) (P : Finset (Fin n)) (p : Fin n → ℝ) : ℝ :=
  ∑ x, weight F P p x

/-- Definition 6.1. The zero convention extends the definition to unsatisfiable formulas. -/
def mass (F : Formula n m) (P : Finset (Fin n)) (p : Fin n → ℝ) (x : Assignment n) : ℝ :=
  if 0 < partition F P p then weight F P p x / partition F P p else 0

theorem weight_pos_iff (hp : ∀ i ∈ P, 0 < p i ∧ p i < 1) :
    0 < weight F P p x ↔ Satisfies F univ x := by
  have hf : 0 < ∏ i ∈ P, factor (p i) (x i) := by
    apply prod_pos
    intro i hi
    unfold factor
    split
    · exact (hp i hi).1
    · exact sub_pos.mpr (hp i hi).2
  by_cases hx : Satisfies F univ x <;> simp [weight, hx, hf]

theorem weight_nonneg (hp : ∀ i ∈ P, 0 < p i ∧ p i < 1) (x : Assignment n) :
    0 ≤ weight F P p x := by
  by_cases hx : Satisfies F univ x
  · exact ((weight_pos_iff hp).mpr hx).le
  simp [weight, hx]

theorem partition_pos_iff (hp : ∀ i ∈ P, 0 < p i ∧ p i < 1) :
    0 < partition F P p ↔ ∃ x, Satisfies F univ x := by
  rw [partition, sum_pos_iff_of_nonneg (fun x _ => weight_nonneg hp x)]
  simp only [mem_univ, true_and, weight_pos_iff hp]

theorem mass_nonneg (hp : ∀ i ∈ P, 0 < p i ∧ p i < 1) (x : Assignment n) :
    0 ≤ mass F P p x := by
  unfold mass
  split
  next h => exact div_nonneg (weight_nonneg hp _) h.le
  exact le_rfl

theorem mass_sum (hp : ∀ i ∈ P, 0 < p i ∧ p i < 1)
    (h : ∃ x, Satisfies F univ x) : ∑ x, mass F P p x = 1 := by
  have hz := (partition_pos_iff hp).mpr h
  simp only [mass, ite_eq_left hz, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hz.ne'

theorem mass_of_unsat (h : ¬ ∃ x, Satisfies F univ x) : mass F P p = 0 := by
  funext x
  have hn : ¬ Satisfies F univ x := fun hx => h ⟨x, hx⟩
  simp [mass, weight, hn]

/-- With no boundary weights the law is uniform on solutions. Positivity of the
denominator on the true branch is certified by the observed solution itself. -/
theorem mass_empty (F : Formula n m) (p : Fin n → ℝ) (x : Assignment n) :
    mass F ∅ p x = if Satisfies F univ x then 1 / ((solutions F univ).card : ℝ) else 0 := by
  have hpart : partition F ∅ p = ((solutions F univ).card : ℝ) := by
    simp [partition, weight, solutions]
  by_cases hx : Satisfies F univ x
  · have hz := (partition_pos_iff (P := ∅) (p := p) (by simp)).mpr ⟨x, hx⟩
    rw [mass, ite_eq_left hz, hpart]
    simp [weight, hx]
  simp [mass, weight, hx]

/-- Observing a set of variables. Unobserved coordinates are masked out. -/
def observe (B : Finset (Fin n)) (x : Assignment n) : Assignment n :=
  fun i => if i ∈ B then x i else false

/-- The assignments giving observation `z`. -/
def fiber (B : Finset (Fin n)) (z : Assignment n) : Finset (Assignment n) :=
  univ.filter fun x => observe B x = z

@[simp] theorem mem_fiber {z : Assignment n} : x ∈ fiber B z ↔ observe B x = z := by
  simp [fiber]

/-- The root spin as a real indicator. -/
def bit (o : Fin n) (x : Assignment n) : ℝ := if x o then 1 else 0

/-- Boundary-conditioned probability of a true root, zero on null observations.
Taking the observed set to be empty gives the unconditional marginal. -/
def posterior (μ : Assignment n → ℝ) (B : Finset (Fin n)) (o : Fin n)
    (x : Assignment n) : ℝ :=
  let A := fiber B (observe B x)
  if 0 < ∑ y ∈ A, μ y then (∑ y ∈ A, μ y * bit o y) / (∑ y ∈ A, μ y) else 0

theorem posterior_of_unsat (h : ¬ ∃ x, Satisfies F univ x) :
    posterior (mass F P p) B o x = 0 := by
  simp [mass_of_unsat h, posterior]

/-- No clause connects the interior `I` directly to the exterior of `I ∪ B`. -/
def Separates (F : Formula n m) (I B : Finset (Fin n)) : Prop :=
  Disjoint I B ∧ ∀ j, (F j).vars ⊆ I ∪ B ∨ Disjoint (F j).vars I

private def swapIn (I : Finset (Fin n)) (x y : Assignment n) : Assignment n :=
  fun i => if i ∈ I then y i else x i

private theorem obs_swap (h : Disjoint I O) :
    observe O (swapIn I x y) = observe O x := by
  funext i
  by_cases hi : i ∈ O
  · simp [observe, hi, swapIn, disjoint_left.mp h.symm hi]
  simp [observe, hi]

private theorem swap_sat (h : Separates F I B) (he : observe B x = observe B y)
    (hx : Satisfies F univ x) (hy : Satisfies F univ y) :
    Satisfies F univ (swapIn I x y) := by
  intro j hj
  rcases h.2 j with hl | hr
  · obtain ⟨i, hi⟩ := hy j hj
    obtain ⟨hm, ht⟩ := mem_sat.mp hi
    refine ⟨i, mem_sat.mpr ⟨hm, ?_⟩⟩
    by_cases hI : i ∈ I
    · simp [swapIn, hI, ht]
    have hB := (mem_union.mp (hl hm)).resolve_left hI
    have hxy : x i = y i := by simpa [observe, hB] using congrFun he i
    simp [swapIn, hI, hxy, ht]
  · obtain ⟨i, hi⟩ := hx j hj
    obtain ⟨hm, ht⟩ := mem_sat.mp hi
    exact ⟨i, mem_sat.mpr ⟨hm, by simp [swapIn, disjoint_left.mp hr hm, ht]⟩⟩

private theorem swap_swap (I : Finset (Fin n)) (x y : Assignment n) :
    swapIn I (swapIn I x y) (swapIn I y x) = x := by
  funext i
  by_cases hi : i ∈ I <;> simp [swapIn, hi]

private theorem swap_mass (h : Separates F I B) (he : observe B x = observe B y) :
    mass F P p (swapIn I x y) * mass F P p (swapIn I y x) = mass F P p x * mass F P p y := by
  have he' : observe B (swapIn I x y) = observe B (swapIn I y x) := by
    rw [obs_swap h.1, obs_swap h.1, he]
  have hs : Satisfies F univ (swapIn I x y) ∧ Satisfies F univ (swapIn I y x) ↔
      Satisfies F univ x ∧ Satisfies F univ y := by
    refine ⟨fun ⟨hx, hy⟩ => ?_, fun ⟨hx, hy⟩ => ⟨swap_sat h he hx hy, swap_sat h he.symm hy hx⟩⟩
    simpa only [swap_swap] using And.intro (swap_sat h he' hx hy) (swap_sat h he'.symm hy hx)
  have hw : weight F P p (swapIn I x y) * weight F P p (swapIn I y x) =
      weight F P p x * weight F P p y := by
    unfold weight
    by_cases hxy : Satisfies F univ x ∧ Satisfies F univ y
    · obtain ⟨hx, hy⟩ := hs.mpr hxy
      simp only [hx, hy, hxy.1, hxy.2, ↓reduceIte, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ I <;> simp [swapIn, hi, mul_comm]
    · have hn := mt hs.mp hxy
      push Not at hn hxy
      by_cases hx : Satisfies F univ x <;> by_cases ha : Satisfies F univ (swapIn I x y) <;>
        simp_all only [↓reduceIte, mul_zero, zero_mul]
  unfold mass
  split
  · rw [div_mul_div_comm, div_mul_div_comm, hw]
  · rfl

/-- A root inside or on a separator and an arbitrary statistic outside it are conditionally
independent. The identity uses unnormalized moments, hence also covers null fibers. -/
private theorem cross (h : Separates F I B) (ho : o ∈ I ∪ B)
    (g : Assignment n → ℝ) (hg : ∀ a b, g (swapIn I a b) = g a)
    (z : Assignment n) :
    (∑ a ∈ fiber B z, mass F P p a * bit o a * g a) * (∑ b ∈ fiber B z, mass F P p b) =
    (∑ a ∈ fiber B z, mass F P p a * g a) * (∑ b ∈ fiber B z, mass F P p b * bit o b) := by
  let s := fiber B z ×ˢ fiber B z
  let e := fun r : Assignment n × Assignment n => (swapIn I r.1 r.2, swapIn I r.2 r.1)
  have hm (r) (hr : r ∈ s) : e r ∈ s := by
    obtain ⟨ha, hb⟩ := mem_product.mp hr
    exact mem_product.mpr
      ⟨mem_fiber.mpr ((obs_swap h.1).trans (mem_fiber.mp ha)),
       mem_fiber.mpr ((obs_swap h.1).trans (mem_fiber.mp hb))⟩
  have hi (r) (_ : r ∈ s) : e (e r) = r := by simp only [e, swap_swap]
  rw [sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product']
  apply sum_bij' (fun r _ => e r) (fun r _ => e r) hm hm hi hi
  rintro ⟨a, b⟩ hr
  obtain ⟨ha, hb⟩ := mem_product.mp hr
  have he := (mem_fiber.mp ha).trans (mem_fiber.mp hb).symm
  have hbit : bit o (swapIn I b a) = bit o a := by
    by_cases hi : o ∈ I
    · simp [bit, swapIn, hi]
    have hb' := (mem_union.mp ho).resolve_left hi
    have hv : a o = b o := by simpa [observe, hb'] using congrFun he o
    simp [bit, swapIn, hi, hv]
  simp only [e, hbit, hg]
  rw [show mass F P p a * bit o a * g a * mass F P p b =
    mass F P p a * mass F P p b * (bit o a * g a) by ring, ← swap_mass h he]
  ring

/-- Grouping assignments according to the observed variables turns a fiberwise product
identity into equality of the corresponding mixed moments. -/
private theorem project (hn : ∀ a, 0 ≤ μ a) (g : Assignment n → ℝ)
    (hc : ∀ z, (∑ a ∈ fiber B z, μ a * bit o a * g a) * (∑ b ∈ fiber B z, μ b) =
      (∑ a ∈ fiber B z, μ a * g a) * (∑ b ∈ fiber B z, μ b * bit o b)) :
    ∑ a, μ a * posterior μ B o a * g a = ∑ a, μ a * bit o a * g a := by
  rw [← sum_fiberwise univ (observe B), ← sum_fiberwise univ (observe B)
    (fun a => μ a * bit o a * g a)]
  apply sum_congr rfl
  intro z _
  change (∑ a ∈ fiber B z, μ a * posterior μ B o a * g a) =
    ∑ a ∈ fiber B z, μ a * bit o a * g a
  by_cases hz : 0 < ∑ a ∈ fiber B z, μ a
  · calc
      _ = (∑ a ∈ fiber B z, μ a * g a) *
          ((∑ b ∈ fiber B z, μ b * bit o b) / (∑ b ∈ fiber B z, μ b)) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro a ha
        simp only [posterior, mem_fiber.mp ha, hz, ↓reduceIte]
        ring
      _ = _ := by rw [← mul_div_assoc, ← hc z, mul_div_cancel_right₀ _ hz.ne']
  · have hzero := le_antisymm (le_of_not_gt hz) (sum_nonneg fun a _ => hn a)
    have h := (sum_eq_zero_iff_of_nonneg (fun a _ => hn a)).mp hzero
    exact sum_congr rfl fun a ha => by simp [h a ha]

private theorem project_observed (hn : ∀ a, 0 ≤ μ a) (g : Assignment n → ℝ)
    (hg : ∀ a b, observe B a = observe B b → g a = g b) :
    ∑ a, μ a * posterior μ B o a * g a = ∑ a, μ a * bit o a * g a := by
  apply project hn
  intro z
  rw [sum_mul_sum, sum_mul_sum, sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [hg b a ((mem_fiber.mp hb).trans (mem_fiber.mp ha).symm)]
  ring

/-- A conditional coupling of `q` to `r` means that, conditional on any value of `r`,
the mean of `q` is that value. The test-function form includes zero-probability fibers. -/
def Coupling (μ q r : Assignment n → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ∑ a, μ a * q a * f (r a) = ∑ a, μ a * r a * f (r a)

/-- The tower property for all test functions of an exterior observation. With a
test function supported on one observation this is the fiberwise conditional mean
identity, including the case of null observations. -/
theorem exterior_test (hp : ∀ i ∈ P, 0 < p i ∧ p i < 1)
    (h : Separates F I B) (ho : o ∈ I ∪ B) (hout : Disjoint I O)
    (g : Assignment n → ℝ) (hg : ∀ a b, observe O a = observe O b → g a = g b) :
    ∑ a, mass F P p a * posterior (mass F P p) B o a * g a =
      ∑ a, mass F P p a * posterior (mass F P p) O o a * g a := by
  have hswap (a b) : g (swapIn I a b) = g a := hg _ _ (obs_swap hout)
  exact (project (mass_nonneg hp) g (cross h ho g hswap)).trans
    (project_observed (mass_nonneg hp) g hg).symm

/-- The finite analogue of the tower property in Section 6, established by separation.
`O` can be any exterior observation, including a more distant boundary. -/
theorem boundary_coupling (hp : ∀ i ∈ P, 0 < p i ∧ p i < 1)
    (h : Separates F I B) (ho : o ∈ I ∪ B) (hout : Disjoint I O) :
    Coupling (mass F P p) (posterior (mass F P p) B o) (posterior (mass F P p) O o) := by
  intro f
  refine exterior_test hp h ho hout (fun a => f (posterior (mass F P p) O o a)) ?_
  intro a b he
  simp only [posterior, he]

/-- Expected conditional variance of a Bernoulli variable, given its posterior. -/
def variance (μ q : Assignment n → ℝ) : ℝ := ∑ a, μ a * (q a * (1 - q a))

variable {q r : Assignment n → ℝ}

/-- Exact finite conditional variance decomposition. -/
theorem Coupling.variance_identity (h : Coupling μ q r) :
    variance μ r = variance μ q + ∑ a, μ a * (q a - r a) ^ 2 := by
  have he : ∑ a, μ a * q a * (1 - 2 * r a) = ∑ a, μ a * r a * (1 - 2 * r a) :=
    h (fun t => 1 - 2 * t)
  unfold variance
  rw [← sum_add_distrib]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib, ← sub_self (∑ a, μ a * q a * (1 - 2 * r a))]
  conv_rhs => lhs; rw [he]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  ring

theorem Coupling.monotone (h : Coupling μ q r) (hn : ∀ a, 0 ≤ μ a) :
    variance μ q ≤ variance μ r := by
  rw [h.variance_identity]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => mul_nonneg (hn a) (sq_nonneg _))

/-- Equation (6.3) at fixed finite formula and fixed boundary weights. Both posteriors
are computed under the same Gibbs law. This does not assert stationarity of a random
tree boundary distribution. -/
theorem posterior_monotonicity (hp : ∀ i ∈ P, 0 < p i ∧ p i < 1)
    (h : Separates F I B) (ho : o ∈ I ∪ B) (hout : Disjoint I O) :
    variance (mass F P p) (posterior (mass F P p) B o) ≤
      variance (mass F P p) (posterior (mass F P p) O o) :=
  (boundary_coupling hp h ho hout).monotone (mass_nonneg hp)

private theorem observe_mono (h : B ⊆ O) (he : observe O x = observe O y) :
    observe B x = observe B y := by
  funext i
  by_cases hi : i ∈ B
  · simpa [observe, hi, h hi] using congrFun he i
  simp [observe, hi]

/-- A larger observation recovers the posterior for the smaller observation by conditioning. -/
theorem nested_coupling (hn : ∀ a, 0 ≤ μ a) (hs : B ⊆ O) (o : Fin n) :
    Coupling μ (posterior μ O o) (posterior μ B o) := by
  intro f
  let g := fun a => f (posterior μ B o a)
  have hg (a b) (he : observe B a = observe B b) : g a = g b := by
    simp only [g, posterior, he]
  exact (project_observed hn g (B := O) (fun a b he => hg a b (observe_mono hs he))).trans
    (project_observed hn g hg).symm

/-- Conditioning on a separator already accounts for every additional exterior coordinate
at every assignment of positive mass. -/
theorem boundary_separation (hp : ∀ i ∈ P, 0 < p i ∧ p i < 1)
    (h : Separates F I B) (ho : o ∈ I ∪ B) (hout : Disjoint I O) (hs : B ⊆ O)
    (hx : Satisfies F univ x) :
    posterior (mass F P p) B o x = posterior (mass F P p) O o x := by
  have hn := mass_nonneg (F := F) hp
  have hq := boundary_coupling hp h ho hout
  have hr := nested_coupling hn hs o
  have he := le_antisymm (hr.monotone hn) (hq.monotone hn)
  have hzero := add_left_cancel (hq.variance_identity.symm.trans (he.trans (add_zero _).symm))
  have hx' : 0 < mass F P p x := by
    have hz := (partition_pos_iff hp).mpr ⟨x, hx⟩
    rw [mass, ite_eq_left hz]
    exact div_pos ((weight_pos_iff hp).mpr hx) hz
  have hterm := (sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_nonneg (hn a) (sq_nonneg _))).mp hzero x (mem_univ x)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hx'.ne'))

/-- A chain of two binary clauses has a nonempty separator and an outer observation
strictly beyond the separator. Both values of the root occur with positive
probability. -/
theorem chain_example :
    ∃ (G : Formula 3 2) (q : Fin 3 → ℝ),
      Separates G {0} {1} ∧ Disjoint ({0} : Finset (Fin 3)) {2} ∧
      (∀ i ∈ ({2} : Finset (Fin 3)), 0 < q i ∧ q i < 1) ∧
      ∀ b : Bool, ∃ a, a 0 = b ∧ 0 < mass G {2} q a := by
  let G : Formula 3 2 := fun j =>
    ⟨if j = 0 then {0, 1} else {1, 2}, fun _ => true⟩
  let q : Fin 3 → ℝ := fun _ => 1 / 2
  have hp : ∀ i ∈ ({2} : Finset (Fin 3)), 0 < q i ∧ q i < 1 := by norm_num [q]
  refine ⟨G, q, ?_, by decide, hp, ?_⟩
  · unfold Separates
    decide
  intro b
  let a : Assignment 3 := fun i => if i = 0 then b else true
  have ha : Satisfies G univ a := by
    intro j _
    refine ⟨1, ?_⟩
    by_cases h : j = 0 <;> simp [G, h, a]
  have hz := (partition_pos_iff hp).mpr ⟨a, ha⟩
  refine ⟨a, by simp [a], ?_⟩
  rw [mass, ite_eq_left hz]
  exact div_pos ((weight_pos_iff hp).mpr ha) hz

end

end Gibbs

end

end Papers.arxiv_2611_05981
