/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.CDF
public import Papers.HeineShephard.Reduction.Support

namespace Papers.HeineShephard

/-!
# Arbitrary probability weights on the integers

Finite truncations give the lower bound after normalization. If the
bound is attained, deleting a single site and keeping one cross term
bounds the distance from that site to a fixed atom. In particular
every minimizer has finite support, with no initial support condition.
-/

@[expose] public section IntegerLaw
noncomputable section
open Finset Filter Real
open scoped Topology

namespace Arithmetic.Shear

/-- Contribution of an ordered pair of integer sites to the quadratic cost. -/
def integerTerm (l : ℝ) (p : ℤ → ℝ) (x : ℤ × ℤ) :=
  p x.1 * p x.2 * ((if x.1 = x.2 then 1 else 0) + l * |(x.1:ℝ) - x.2|) / 2

/-- The sum is over all ordered pairs of integers. A nonsummable
nonnegative series has no finite value in this relation. -/
structure IntegerValue (l : ℝ) (p : ℤ → ℝ) (z : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  mass : HasSum p 1
  value : HasSum (integerTerm l p) z

variable {l z : ℝ} {p : ℤ → ℝ}

theorem tent_int (i j : ℤ) : tent ((i:ℝ)-j) = if i = j then 1 else 0 := by
  by_cases he : i = j
  · simp [he,tent]
  have h : 1 ≤ |(i:ℝ)-j| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr he)
  rw [tent,ite_eq_right he,max_eq_right (by linarith)]

theorem integerTerm_nonneg (hl : 0 ≤ l) (hp : ∀ i, 0 ≤ p i) (x : ℤ × ℤ) :
    0 ≤ integerTerm l p x := by
  unfold integerTerm
  split <;> have := hp x.1 <;> have := hp x.2 <;> positivity

theorem integerTerm_finite (hl : 0 < l) (hp : ∀ i, 0 ≤ p i) (s : Finset ℤ) :
    g l * (∑ i ∈ s, p i)^2 ≤ ∑ x ∈ s ×ˢ s, integerTerm l p x := by
  let b := ∑ i ∈ s, p i
  have hb : 0 ≤ b := sum_nonneg (fun i _ => hp i)
  rcases hb.eq_or_lt with he|h
  · rw [show ∑ i ∈ s, p i = 0 from he.symm]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact sum_nonneg fun i _ => integerTerm_nonneg hl.le hp i
  let w : s → ℝ := fun i => p i / b
  have hw : Law w := by
    refine ⟨fun i => div_nonneg (hp _) hb,?_⟩
    unfold w
    rw [← sum_div,← sum_subtype s (fun _ => Iff.rfl) p]
    exact div_self h.ne'
  obtain ⟨m,u,ho⟩ := exists_optimal hl
  have hv := ho.integer_bound hw (fun i => i.val)
  rw [← ho.value hl] at hv
  let t : s → ℝ := fun i => (i.val:ℝ)
  have ha : g l ≤ (collision w t + l * energy w t) / 2 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact hv
  apply (mul_le_mul_of_nonneg_right ha (sq_nonneg b)).trans
  apply le_of_eq
  rw [sum_product, sum_subtype s (fun _ => Iff.rfl)
    (fun i => ∑ j ∈ s, integerTerm l p (i, j))]
  focus simp only [collision, energy, spacing, mul_sum, ← sum_add_distrib, sum_div, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [sum_subtype s (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro j hj
  simp only [w,t,integerTerm,tent_int]
  field_simp

theorem IntegerValue.partial (h : IntegerValue l p z) (hl : 0 < l) (s : Finset (ℤ × ℤ)) :
    ∑ x ∈ s, integerTerm l p x ≤ z :=
  (h.value.summable.sum_le_tsum s (fun i _ => integerTerm_nonneg hl.le h.nonneg i)).trans_eq
    h.value.tsum_eq

theorem IntegerValue.lower (h : IntegerValue l p z) (hl : 0 < l) : g l ≤ z := by
  have ht : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, p i) atTop (𝓝 1) := h.mass
  have hu := (tendsto_const_nhds (x := g l)).mul (ht.pow 2)
  rw [one_pow,mul_one] at hu
  exact le_of_tendsto hu (Eventually.of_forall fun s =>
    (integerTerm_finite hl h.nonneg s).trans (h.partial hl _))

theorem IntegerValue.delete_atom (h : IntegerValue l p z) (hl : 0 < l) (i j : ℤ) :
    integerTerm l p (i,j) + g l * (1 - p i)^2 ≤ z := by
  have ht : Tendsto (fun s : Finset ℤ => ∑ k ∈ s, p k) atTop (𝓝 1) := h.mass
  apply le_of_tendsto (tendsto_const_nhds.add
    (tendsto_const_nhds.mul ((ht.sub_const (p i)).pow 2)))
  filter_upwards [eventually_ge_atTop ({i} : Finset ℤ)] with s hs
  have hi : i ∈ s := singleton_subset_iff.mp hs
  have hh := h.partial hl (insert (i,j) (s.erase i ×ˢ s.erase i))
  rw [sum_insert (by simp)] at hh
  rw [← sum_erase_add s p hi,add_sub_cancel_right]
  exact (add_le_add_right (integerTerm_finite hl h.nonneg (s.erase i)) _).trans hh

theorem IntegerValue.finite (h : IntegerValue l p (g l)) (hl : 0 < l) :
    (Function.support p).Finite := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
    by_contra! h'
    have he : p = 0 := funext fun i => (h' i).antisymm (h.nonneg i)
    have hv := h.mass
    rw [he] at hv
    exact one_ne_zero (hv.unique hasSum_zero)
  have hg : 0 ≤ g l := by simpa using h.partial hl ∅
  have hpos := mul_pos hl hj
  obtain ⟨N,hN⟩ := exists_nat_gt (4*g l / (l*p j))
  apply (Set.finite_Icc (j - N) (j + N)).subset
  intro i hi
  have hp := (h.nonneg i).lt_of_ne (Ne.symm hi)
  have hdist : |(i:ℝ)-j| ≤ 4*g l / (l*p j) := by
    rw [le_div_iff₀ hpos]
    apply (mul_le_mul_iff_right₀ hp).mp
    have ht := h.delete_atom hl i j
    simp only [integerTerm] at ht
    split at ht <;> linarith [mul_nonneg hg (sq_nonneg (p i)),mul_pos hp hj]
  have hq := abs_le.mp (hdist.trans hN.le)
  constructor
  · exact_mod_cast (show (j:ℝ) - N ≤ i by linarith)
  exact_mod_cast (show (i:ℝ) ≤ j + N by linarith)

/-- Consecutive block of integer sites beginning at a. -/
def intBlock (a : ℤ) (n : ℕ) (i : Fin n) := a + (i.val:ℤ)

theorem intBlock_injective (a : ℤ) (n : ℕ) : Function.Injective (intBlock a n) := by
  intro i j h
  unfold intBlock at h
  omega

variable {a : ℤ} {n : ℕ}

theorem supported_on_intBlock (hp : (Function.support p).Finite) :
    ∃ a : ℤ, ∃ n : ℕ, ∀ j ∉ Set.range (intBlock a n), p j = 0 := by
  obtain ⟨a,b,h⟩ := bddBelow_bddAbove_iff_subset_Icc.mp ⟨hp.bddBelow,hp.bddAbove⟩
  refine ⟨a,(b-a).toNat+1,?_⟩
  intro j hj
  by_contra he
  obtain ⟨h₁,h₂⟩ := h he
  exact hj ⟨⟨(j-a).toNat,by omega⟩,by simp [intBlock,Int.toNat_of_nonneg (sub_nonneg.mpr h₁)]⟩

theorem block_sum (hw : Law (p ∘ intBlock a n)) (l : ℝ) :
    (∑ x : Fin n × Fin n, integerTerm l p (Prod.map (intBlock a n) (intBlock a n) x)) =
      score n l (cumulative (p ∘ intBlock a n) Fin.val) := by
  let w := p ∘ intBlock a n
  let t := fun i : Fin n => (i.val:ℝ)
  have he (i j : Fin n) :
      integerTerm l p (intBlock a n i,intBlock a n j) =
      (w i*w j * tent (t i - t j) + l * (w i*w j * |t i - t j|)) / 2 := by
    have hc : (intBlock a n i:ℝ) - intBlock a n j = t i - t j := by
      simp [intBlock,t]
    rw [← hc,integerTerm]
    simp only [tent_int,w,Function.comp_apply]
    ring
  rw [Fintype.sum_prod_type]
  calc
    _ = (collision w t + l * energy w t) / 2 := by
      simp only [Prod.map_apply,he,collision,energy,spacing,mul_sum,← sum_add_distrib,sum_div]
    _ = _ := by
      rw [collision_nat w (fun i => i.isLt),energy_nat hw (fun i => i.isLt),score]
      unfold w
      ring

theorem integerValue_block (hs : ∀ j ∉ Set.range (intBlock a n), p j = 0) :
    IntegerValue l p z ↔ Law (p ∘ intBlock a n) ∧
      z = score n l (cumulative (p ∘ intBlock a n) Fin.val) := by
  have hi := intBlock_injective a n
  have hp (x : ℤ × ℤ) (hx : x ∉ Set.range (Prod.map (intBlock a n) (intBlock a n))) :
      integerTerm l p x = 0 := by
    by_cases h₁ : x.1 ∈ Set.range (intBlock a n)
    · have h₂ : x.2 ∉ Set.range (intBlock a n) := by
        rintro ⟨j,hj⟩
        obtain ⟨i,hi⟩ := h₁
        exact hx ⟨(i,j),Prod.ext hi hj⟩
      simp [integerTerm,hs _ h₂]
    simp [integerTerm,hs _ h₁]
  have hsum := hasSum_fintype (p ∘ intBlock a n)
  have hvalue := hasSum_fintype (integerTerm l p ∘ Prod.map (intBlock a n) (intBlock a n))
  have hm := (hi.hasSum_iff hs).mp hsum
  have hv := ((hi.prodMap hi).hasSum_iff hp).mp hvalue
  constructor
  · intro h
    have hw : Law (p ∘ intBlock a n) := ⟨fun _ => h.nonneg _,hm.unique h.mass⟩
    exact ⟨hw,(h.value.unique hv).trans (block_sum hw _)⟩
  rintro ⟨hw,rfl⟩
  refine ⟨?_,hw.2 ▸ hm,?_⟩
  · intro i
    by_cases hx : i ∈ Set.range (intBlock a n)
    · obtain ⟨j,rfl⟩ := hx
      exact hw.1 _
    exact (hs i hx).ge
  rw [← block_sum hw]
  exact hv

theorem integer_minimum (hl : 0 < l) :
    IsLeast {z | ∃ p : ℤ → ℝ, IntegerValue l p z} (g l) := by
  obtain ⟨n,u,hu⟩ := exists_optimal hl
  let p := Function.extend (intBlock 0 n) (weights n u) (0 : ℤ → ℝ)
  have hp (j : ℤ) (hj : j ∉ Set.range (intBlock 0 n)) : p j = 0 :=
    Function.extend_apply' _ _ _ hj
  have hw : p ∘ intBlock 0 n = weights n u :=
    funext fun i => (intBlock_injective _ _).extend_apply _ _ i
  refine ⟨⟨p,?_⟩,?_⟩
  · rw [integerValue_block hp,hw,hu.value hl]
    exact ⟨hu.toPath.law,(hu.toPath.padded_score (hu.toPath.law.path (fun i => i.isLt))
      (k := 0) (by omega) (fun j hj => by rw [Nat.zero_add,hu.toPath.cumulative_eq hj]) l)⟩
  rintro z ⟨q,hq⟩
  exact hq.lower hl

theorem IntegerValue.path (h : IntegerValue l p (g l)) (hl : 0 < l) :
    ∃ a : ℤ, ∃ n : ℕ, ∃ u, Optimal n l u ∧
      (∀ i < n, p (a+i) = step u i) ∧
      ∀ j, (j < a ∨ a + (n:ℤ) ≤ j) → p j = 0 := by
  obtain ⟨a,m,hs⟩ := supported_on_intBlock (h.finite hl)
  obtain ⟨hw,he⟩ := (integerValue_block hs).mp h
  obtain ⟨n,u,ho⟩ := exists_optimal hl
  refine ⟨a,m,_,ho.of_same_score (hw.path (fun i => i.isLt)) (he.symm.trans (ho.value hl)),?_,?_⟩
  · intro i hi
    rw [cumulative_step,sum_eq_single (⟨i,hi⟩ : Fin m)]
    · simp [intBlock]
    · intro j _ hj
      exact (ite_eq_right (fun he => hj (Fin.ext he)))
    · simp
  intro j hj
  apply hs
  rintro ⟨i,rfl⟩
  unfold intBlock at hj
  omega

theorem IntegerValue.consecutive (h : IntegerValue l p (g l)) (hl : 0 < l)
    {i j k : ℤ} (hi : 0 < p i) (hk : 0 < p k) (hij : i ≤ j) (hjk : j ≤ k) : 0 < p j := by
  obtain ⟨a,m,u,hu,hp,hs⟩ := h.path hl
  have hi' : ¬(i < a ∨ a + (m:ℤ) ≤ i) := fun he => hi.ne' (hs i he)
  have hk' : ¬(k < a ∨ a + (m:ℤ) ≤ k) := fun he => hk.ne' (hs k he)
  obtain _|m := m
  · omega
  have he (v : ℤ) (hv : i ≤ v) (hv' : v ≤ k) :
      p v = step u (v-a).toNat := by
    rw [← hp _ (by omega),show a + ((v-a).toNat:ℤ) = v by omega]
  rw [he i le_rfl (by omega),step,sub_pos] at hi
  rw [he k (by omega) le_rfl,step,sub_pos] at hk
  rw [he j hij hjk]
  apply (hu.inc _ (by omega)).lt_of_ne
  intro hz
  rcases hu.no_gaps hl (by omega) hz.symm with h₀|h₁
  · have hi'' : i < j := by
      by_contra! h'
      have hi₀ := hij.antisymm h'
      subst j
      rw [step] at hz
      linarith
    linarith [hu.monotone (show (i-a).toNat+1 ≤ (j-a).toNat by omega) (by omega),
      (hu.bounds (show (i-a).toNat ≤ m+1 by omega)).1]
  linarith [hu.monotone (show (j-a).toNat ≤ (k-a).toNat by omega) (by omega),
    (hu.bounds (show (k-a).toNat+1 ≤ m+1 by omega)).2]

/-- Among *all* probability sequences on the integers, including
arbitrary infinite tails, the optimal law in an open phase is unique
up to translation and has the indicated N strictly positive masses. -/
theorem integer_optimal_iff (hn : 2 ≤ n) (h₁ : cut (n + 1) < l) (h₂ : l < cut n) :
    IntegerValue l p (g l) ↔ ∃ a : ℤ,
      (∀ j, 0 < p j ↔ a ≤ j ∧ j < a+n) ∧
      (∀ j, (j < a ∨ a+(n:ℤ) ≤ j) → p j = 0) ∧
      ∀ j < n, p (a+j) = sin (argument l / 2) / sin (n*argument l/2) *
          cos (((j:ℝ)+1-((n:ℝ)+1)/2)*argument l) := by
  have hl := (cut_pos (Nat.succ_pos n)).trans h₁
  constructor
  · intro h
    obtain ⟨a,m,u,hu,hp,hs⟩ := h.path hl
    obtain ⟨b,hb,hb',hw⟩ := hu.open_weights hn h₁ h₂
    have hc (j : ℤ) : 0 < p j ↔ a+b ≤ j ∧ j < a+b+n := by
      by_cases hj : j < a ∨ a+(m:ℤ) ≤ j
      · rw [hs _ hj]
        constructor
        · exact fun h' => (lt_irrefl _ h').elim
        omega
      have he : p j = step u (j-a).toNat := by
        rw [← hp _ (by omega),show a + ((j-a).toNat:ℤ) = j by omega]
      rw [he,hb' _ (by omega)]
      omega
    refine ⟨a+b,hc,?_,?_⟩
    · intro j hj
      exact le_antisymm (le_of_not_gt (fun he => by have := (hc j).mp he; omega)) (h.nonneg _)
    intro j hj
    rw [show a + (b:ℤ) + j = a + ((b+j:ℕ):ℤ) by omega,hp _ (by omega),hw _ hj]
  rintro ⟨a,-,hs,hw⟩
  have hs' (j : ℤ) (hj : j ∉ Set.range (intBlock a n)) : p j = 0 := by
    apply hs
    by_contra! h'
    exact hj ⟨⟨(j-a).toNat,by omega⟩,by simp [intBlock,Int.toNat_of_nonneg (by omega : 0 ≤ j-a)]⟩
  have hw' : p ∘ intBlock a n = weights n (profile n (argument l)) := by
    funext i
    exact (hw _ i.isLt).trans (profile_weights _ _ _).symm
  have ho := phase_optimal hn h₁.le h₂.le
  rw [integerValue_block hs',hw',ho.value hl]
  exact ⟨ho.toPath.law,ho.toPath.padded_score (ho.toPath.law.path (fun i => i.isLt))
    (k := 0) (by omega) (fun j hj => by rw [Nat.zero_add,ho.toPath.cumulative_eq hj]) l⟩

end Arithmetic.Shear

end
end IntegerLaw

/-!
# The real-law variational problem

The law cost is the expectation of the sum of the two kernels for
two independent draws. We identify this expectation explicitly for
arbitrary finitely supported probabilities.
-/

@[expose] public section RealLaw
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Arithmetic.Shear

/-- Pairwise cost combining the tent kernel and weighted absolute spacing. -/
def pairCost (l : ℝ) (x : ℝ × ℝ) := tent (x.1-x.2) + l * |x.1-x.2|

/-- Average pairwise cost under two independent draws from the measure. -/
def lawCost (l : ℝ) (μ : Measure ℝ) := ∫ x, pairCost l x ∂μ.prod μ

variable {l : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem pairCost_integrable (hμ : Integrable (fun x => x) μ) (l : ℝ) :
    Integrable (pairCost l) (μ.prod μ) := by
  have hd : Integrable (fun x : ℝ × ℝ => |x.1-x.2|) (μ.prod μ) :=
    ((hμ.comp_fst μ).sub (hμ.comp_snd μ)).abs
  exact (((integrable_const (1:ℝ)).sub hd).sup (integrable_const 0)).add (hd.const_mul l)

theorem lawCost_formula (hμ : Integrable (fun x => x) μ) (l : ℝ) :
    lawCost l μ = (∫ x, tent (x.1-x.2) ∂μ.prod μ) + l * ∫ x, |x.1-x.2| ∂μ.prod μ := by
  have hd : Integrable (fun x : ℝ × ℝ => |x.1-x.2|) (μ.prod μ) :=
    ((hμ.comp_fst μ).sub (hμ.comp_snd μ)).abs
  rw [lawCost,← integral_const_mul,← integral_add _ (hd.const_mul l)]
  · rfl
  exact ((integrable_const (1:ℝ)).sub hd).sup (integrable_const 0)

variable {ι : Type} [Fintype ι] {w t : ι → ℝ}

/-- Atomic measure with the prescribed weights at the given positions. -/
def atomic (w t : ι → ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (t i)

theorem Law.atomic_probability (h : Law w) (t : ι → ℝ) :
    IsProbabilityMeasure (atomic w t) := by
  constructor
  simp only [atomic,sum_apply,smul_apply,Measure.dirac_apply_of_mem
    (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h.1 i),h.2,ENNReal.ofReal_one]

theorem atomic_integrable (f : ℝ → ℝ) : Integrable f (atomic w t) :=
  integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top

theorem Law.atomic_integral (h : Law w) (t : ι → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂atomic w t = ∑ i, w i * f (t i) := by
  rw [atomic,integral_finsetSum_measure (integrable_finsetSum_measure.mp (atomic_integrable _))]
  apply sum_congr rfl
  intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h.1 i),smul_eq_mul]

theorem Law.atomic_price (h : Law w) (t : ι → ℝ) (l : ℝ) :
    lawCost l (atomic w t) = collision w t + l * energy w t := by
  let := h.atomic_probability t
  have hp : Integrable (pairCost l) ((atomic w t).prod (atomic w t)) :=
    pairCost_integrable (atomic_integrable _) _
  rw [lawCost,integral_prod _ hp,h.atomic_integral]
  simp only [h.atomic_integral,collision,energy,spacing,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold pairCost
  ring

end Arithmetic.Shear

end
end RealLaw

/-! The distribution-function identities for the shear optimization.
The half-open intervals here are chosen to include laws with atoms. -/

@[expose] public section Distribution
noncomputable section
open MeasureTheory ProbabilityTheory _root_.Set Filter

namespace Arithmetic.Shear

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem integrate_length (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (s : ℝ → Set ℝ) (hs : ∀ t, MeasurableSet (s t))
    (r : ℝ → Set ℝ) (hr : ∀ t, MeasurableSet (r t))
    (he : ∀ x : ℝ × ℝ, ∀ t, t ∈ Ico (a x) (b x) ↔ x ∈ s t ×ˢ r t)
    (hi : Integrable (fun x => max (b x - a x) 0) (μ.prod μ)) :
    (∫ x, max (b x - a x) 0 ∂μ.prod μ) = ∫ t, μ.real (s t) * μ.real (r t) := by
  let f := fun x : ℝ × ℝ => (Ico (a x) (b x)).indicator (1 : ℝ → ℝ)
  have hm : Measurable (Function.uncurry f) := by
    let E := {p : (ℝ × ℝ) × ℝ | a p.1 ≤ p.2} ∩ {p | p.2 < b p.1}
    have hE : MeasurableSet E :=
      (measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (hb.comp measurable_fst))
    exact measurable_one.indicator hE
  have hp (x : ℝ × ℝ) (t : ℝ) : ‖f x t‖ = f x t := by
    by_cases h : t ∈ Ico (a x) (b x) <;> simp [f,h]
  have hv (x : ℝ × ℝ) : (∫ t, f x t) = max (b x - a x) 0 := by
    rw [show f x = _ from rfl,integral_indicator_one measurableSet_Ico,Real.volume_real_Ico]
  have hm' : Integrable (Function.uncurry f) ((μ.prod μ).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · apply Eventually.of_forall
      intro x
      change Integrable ((Ico (a x) (b x)).indicator (1 : ℝ → ℝ)) volume
      rw [integrable_indicator_iff measurableSet_Ico]
      exact integrableOn_const (C := (1 : ℝ)) (μ := volume) (s :=
        Ico (a x) (b x)) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    simp only [Function.uncurry_apply_pair,hp,hv]
    exact hi
  have he' (t : ℝ) : (fun x => f x t) = (s t ×ˢ r t).indicator (1 : ℝ × ℝ → ℝ) := by
    funext x
    by_cases h : t ∈ Ico (a x) (b x)
    · simp [f,h,(he x t).mp h]
    simp [f,h,mt (he x t).mpr h]
  have hu := integral_integral_swap hm'
  have hv' (t : ℝ) : (∫ x, f x t ∂μ.prod μ) = μ.real (s t) * μ.real (r t) := by
    rw [he' t,integral_indicator_one ((hs t).prod (hr t)),measureReal_prod_prod]
  simp_rw [hv,hv'] at hu
  exact hu

theorem tent_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ x, tent (x.1-x.2) ∂μ.prod μ) = ∫ t, (cdf μ (t+1) - cdf μ t)^2 := by
  let a := fun x : ℝ × ℝ => max x.1 x.2 - 1
  let b := fun x : ℝ × ℝ => min x.1 x.2
  let s := fun t : ℝ => Ioc t (t+1)
  have hs (t : ℝ) : MeasurableSet (s t) := measurableSet_Ioc
  have he (x : ℝ × ℝ) (t : ℝ) : t ∈ Ico (a x) (b x) ↔ x ∈ s t ×ˢ s t := by
    simp only [a,b,s,mem_Ico,sub_le_iff_le_add,max_le_iff,lt_min_iff,mem_prod,mem_Ioc]
    tauto
  have ht (x : ℝ × ℝ) : tent (x.1-x.2) = max (b x - a x) 0 := by
    unfold tent a b
    rcases le_total x.1 x.2 with h|h
    · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring_nf
    rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring_nf
  have hm (t : ℝ) : μ.real (s t) = cdf μ (t+1) - cdf μ t := by
    rw [cdf_eq_real,cdf_eq_real,← measureReal_sdiff (Iic_subset_Iic.mpr (show t ≤ t+1 by linarith))
      measurableSet_Iic]
    congr 1
    ext x
    simp [s]
  have hi : Integrable (fun x => max (b x - a x) 0) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono' (by unfold a b; fun_prop)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),← ht]
      exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
  simp_rw [ht]
  rw [integrate_length a b (by unfold a; fun_prop) (by unfold b; fun_prop) s hs s hs he hi]
  simp_rw [hm,sq]

theorem distance_cdf (hμ : Integrable (fun x => x) μ) :
    (∫ x, |x.1-x.2| ∂μ.prod μ) = 2 * ∫ t, cdf μ t * (1 - cdf μ t) := by
  let f := fun x : ℝ × ℝ => max (x.2-x.1) 0
  have hv : Integrable f (μ.prod μ) :=
    ((hμ.comp_snd μ).sub (hμ.comp_fst μ)).sup (integrable_const 0)
  have he : (∫ x, f x ∂μ.prod μ) = ∫ t, cdf μ t * (1-cdf μ t) := by
    rw [integrate_length Prod.fst Prod.snd measurable_fst measurable_snd Iic (fun _ =>
      measurableSet_Iic)
      (fun t => (Iic t)ᶜ) (fun _ => measurableSet_Iic.compl) (by intro x t; simp) hv]
    simp_rw [probReal_compl_eq_one_sub measurableSet_Iic,cdf_eq_real]
  have h' (x : ℝ × ℝ) : |x.1-x.2| = f x + f x.swap := by
    simp only [f,Prod.fst_swap,Prod.snd_swap,abs_eq_max_neg]
    grind
  simp_rw [h']
  have hv' : Integrable (fun x => f x.swap) (μ.prod μ) := hv.swap
  rw [integral_add hv hv',integral_prod_swap,he,two_mul]

end Arithmetic.Shear

end
end Distribution

/-! # Finite-valued approximations of a real probability law

All approximation steps retain the first-moment information needed
to pass to the limit in the support function and both energies. -/

@[expose] public section SimpleLaw
noncomputable section
open MeasureTheory Filter Finset VolumePolynomials VolumePolynomials.BodySupport
open scoped Topology

namespace Arithmetic.Shear

/-- Finite-valued approximation of the identity on the real line. -/
def quant (n : ℕ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.approxOn id measurable_id Set.univ 0 (Set.mem_univ _) n

theorem quant_limit (x : ℝ) : Tendsto (fun n => quant n x) atTop (𝓝 x) :=
  SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ (0:ℝ))
    (x := x) (by simp)

theorem quant_bound (x : ℝ) (n : ℕ) : |quant n x| ≤ |x| + |x| :=
  SimpleFunc.norm_approxOn_zero_le measurable_id (Set.mem_univ (0:ℝ)) x n

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Value of a simple function viewed as a member of its finite range. -/
def index (s : SimpleFunc ℝ ℝ) (x : ℝ) : s.range := ⟨s x,s.mem_range_self x⟩

theorem measurable_index (s : SimpleFunc ℝ ℝ) : Measurable (index s) :=
  s.measurable.subtype_mk

/-- Mass assigned to one value of the simple function by the pushed-forward measure. -/
def freq (μ : Measure ℝ) (s : SimpleFunc ℝ ℝ) (i : s.range) := (μ.map (index s)).real {i}

theorem freq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ)
    (f : ℝ → ℝ) : (∫ x, f (s x) ∂μ) = ∑ i, freq μ s i * f i := by
  let F := fun i : s.range => f i
  let ν := μ.map (index s)
  have hi : Integrable F ν := Integrable.of_finite
  have hv := integral_map (measurable_index s).aemeasurable hi.aestronglyMeasurable
  rw [integral_fintype hi] at hv
  exact hv.symm

theorem freq_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ) :
    Law (freq μ s) := by
  refine ⟨fun _ => measureReal_nonneg,?_⟩
  simpa using (freq_integral μ s (fun _ => 1)).symm

theorem freq_pair (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ)
    (f : ℝ × ℝ → ℝ) :
    (∫ x, f (s x.1,s x.2) ∂μ.prod μ) = ∑ i, ∑ j, freq μ s i * freq μ s j * f (i,j) := by
  let F := fun i : s.range × s.range => f (i.1,i.2)
  let ν := μ.map (index s)
  have hi : Integrable F (ν.prod ν) := Integrable.of_finite
  have hv := integral_fintype hi
  rw [Fintype.sum_prod_type] at hv
  have hm := measurable_index s
  have he : ν.prod ν = (μ.prod μ).map (Prod.map (index s) (index s)) :=
    Measure.map_prod_map μ μ hm hm
  rw [he] at hi
  conv_lhs at hv => rw [he,integral_map (hm.prodMap hm).aemeasurable hi.aestronglyMeasurable]
  apply hv.trans
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← Set.singleton_prod_singleton,measureReal_prod_prod]
  rfl

/-- Zonogon built from the simple-function values and their frequencies. -/
def simpleBody (μ : Measure ℝ) (s : SimpleFunc ℝ ℝ) := zonogon (freq μ s) Subtype.val

theorem simpleBody_support (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ) (l : L2) :
    support (simpleBody μ s) l = ∫ x, |l (s x,1)|/2 ∂μ := by
  rw [freq_integral μ s (fun t => |l (t,1)|/2),simpleBody,zonogon,
    MixedVolume.SeriesSupport.support_sum]
  apply sum_congr rfl
  intro i _
  rw [MixedVolume.SeriesSupport.support_smul _ _ ((freq_law μ s).1 i),support_bar]

theorem simpleBody_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ) :
    0 ∈ simpleBody μ s := by
  rw [mem_iff_le_support]
  intro l
  rw [map_zero,simpleBody_support]
  exact integral_nonneg (fun _ => by positivity)

theorem simpleBody_area (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ) :
    2 * area (simpleBody μ s) = ∫ x, |s x.1 - s x.2| ∂μ.prod μ := by
  rw [freq_pair μ s (fun x => |x.1 - x.2|),simpleBody,(freq_law μ s).area_zonogon]
  rfl

theorem simpleBody_mixed (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : SimpleFunc ℝ ℝ) :
    2 * (mixed (simpleBody μ s) - area (simpleBody μ s)) =
      ∫ x, tent (s x.1 - s x.2) ∂μ.prod μ := by
  rw [freq_pair μ s (fun x => tent (x.1-x.2)),simpleBody,mul_sub,(freq_law μ s).mixed_zonogon,
    (freq_law μ s).area_zonogon,add_sub_cancel_left]
  rfl

theorem simpleBody_bound (hμ : Integrable (fun x => x) μ) (n : ℕ) :
    (simpleBody μ (quant n) : Set P2) ⊆ Metric.closedBall 0 ((∫ x, |x| ∂μ)+1) := by
  intro x hx
  have hf : Integrable (fun x => |quant n x|/2) μ := by
    have he : Integrable (fun i : (quant n).range => |(i.val:ℝ)|/2) (μ.map (index (quant n))) :=
      Integrable.of_finite
    exact he.comp_measurable (measurable_index _)
  have hbound : (∫ x, |quant n x|/2 ∂μ) ≤ ∫ x, |x| ∂μ :=
    integral_mono hf hμ.abs (fun x => by linarith [quant_bound x n])
  have hx₁ := le_support _ xAxis hx
  have hx₂ := le_support _ (-xAxis) hx
  have hy₁ := le_support _ yAxis hx
  have hy₂ := le_support _ (-yAxis) hx
  simp only [simpleBody_support,neg_apply,xAxis_apply,yAxis_apply,abs_neg,
    abs_one,integral_const,probReal_univ,one_smul] at hx₁ hx₂ hy₁ hy₂
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    max_le_iff,abs_le,abs_le]
  have hp : 0 ≤ ∫ x, |x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  constructor <;> constructor <;> linarith

end Arithmetic.Shear

end
end SimpleLaw

/-! # The Minkowski integral of the centered generators

The support functions of the simple zonogons converge in every
direction. The same approximations recover the two real-law energies
from the area and the mixed area with the unit shear. -/

@[expose] public section Zonoid
noncomputable section
open MeasureTheory Filter VolumePolynomials VolumePolynomials.BodySupport
open scoped Topology

namespace Arithmetic.Shear

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem quant_support (hμ : Integrable (fun x => x) μ) (l : L2) :
    Tendsto (fun n => support (simpleBody μ (quant n)) l)
      atTop (𝓝 (∫ x, |l (x,1)|/2 ∂μ)) := by
  simp_rw [simpleBody_support]
  apply tendsto_integral_of_dominated_convergence
    (fun x => ‖l‖ * (|x|+|x|+1))
  · intro n
    have := (quant n).measurable
    fun_prop
  · exact ((hμ.abs.add hμ.abs).add (integrable_const _)).const_mul _
  · intro n
    apply Eventually.of_forall
    intro x
    have h : ‖(quant n x,(1:ℝ))‖ ≤ |x|+|x|+1 := by
      rw [Prod.norm_def,norm_one,Real.norm_eq_abs,max_le_iff]
      constructor <;> linarith [quant_bound x n,abs_nonneg x]
    have hp := (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg l))
    rw [Real.norm_eq_abs] at hp
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith [abs_nonneg (l (quant n x,1))]
  apply Eventually.of_forall
  intro x
  exact (show Continuous (fun x : ℝ => |l (x,1)|/2) by fun_prop).continuousAt.tendsto.comp
    (quant_limit x)

theorem quant_area (hμ : Integrable (fun x => x) μ) :
    Tendsto (fun n => 2 * area (simpleBody μ (quant n)))
      atTop (𝓝 (∫ x, |x.1-x.2| ∂μ.prod μ)) := by
  simp_rw [simpleBody_area]
  apply tendsto_integral_of_dominated_convergence
    (fun x : ℝ × ℝ => 2 * (|x.1|+|x.2|))
  · intro n
    have := (quant n).measurable
    fun_prop
  · exact ((hμ.abs.comp_fst μ).add (hμ.abs.comp_snd μ)).const_mul _
  · intro n
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_abs]
    linarith [abs_sub (quant n x.1) (quant n x.2),quant_bound x.1 n,quant_bound x.2 n]
  exact Eventually.of_forall fun x => ((quant_limit x.1).sub (quant_limit x.2)).abs

theorem quant_mixed (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun n => 2 * (mixed (simpleBody μ (quant n)) - area (simpleBody μ (quant n))))
      atTop (𝓝 (∫ x, tent (x.1-x.2) ∂μ.prod μ)) := by
  simp_rw [simpleBody_mixed]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    have := (quant n).measurable
    unfold tent
    fun_prop
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,tent,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
  apply Eventually.of_forall
  intro x
  exact (show Continuous tent by unfold tent; fun_prop).continuousAt.tendsto.comp
    ((quant_limit x.1).sub (quant_limit x.2))

theorem support_continuous (l : L2) : Continuous (fun K : K2 => support K l) := by
  apply (LipschitzWith.of_dist_le_mul (K := ‖l‖₊) _).continuous
  intro K L
  rw [Real.dist_eq,abs_le,coe_nnNorm]
  constructor <;> linarith [support_le_add_norm_mul_dist K L l,support_le_add_norm_mul_dist L K l,
    show ‖l‖*dist L K = ‖l‖*dist K L by rw [dist_comm]]

/-- For every Borel law with finite first moment, one compact convex
body simultaneously realizes the centered integral of the segments
in all directions and the energy and collision formulas. -/
theorem centered_integral (hμ : Integrable (fun x => x) μ) :
    ∃ K : K2, ht K = 1 ∧ (∀ l : L2, support K l = ∫ x, |l (x,1)|/2 ∂μ) ∧
      2 * area K = (∫ x, |x.1-x.2| ∂μ.prod μ) ∧
      2 * (mixed K - area K) = ∫ x, tent (x.1-x.2) ∂μ.prod μ := by
  let A := (∫ x, |x| ∂μ)+1
  have hc := isCompact_bodies_in_compact (isCompact_closedBall (0 : P2) A)
  obtain ⟨K,-,φ,hφ,hK⟩ := hc.tendsto_subseq (x := fun n => simpleBody μ (quant n))
    (fun n => ⟨simpleBody_zero _ _,simpleBody_bound hμ n⟩)
  have hs (l : L2) : support K l = ∫ x, |l (x,1)|/2 ∂μ :=
    tendsto_nhds_unique ((support_continuous l).continuousAt.tendsto.comp hK)
      ((quant_support hμ l).comp hφ.tendsto_atTop)
  have ha := area_continuous.continuousAt.tendsto.comp hK
  have hm := mixed_continuous.continuousAt.tendsto.comp hK
  refine ⟨K,?_,hs,tendsto_nhds_unique (ha.const_mul 2) ((quant_area hμ).comp hφ.tendsto_atTop),
    tendsto_nhds_unique ((hm.sub ha).const_mul 2) ((quant_mixed μ).comp hφ.tendsto_atTop)⟩
  rw [ht,breadth,hs,hs]
  norm_num

variable {l : ℝ}

theorem lawCost_lower (hl : 0 < l) (hμ : Integrable (fun x => x) μ) : 2*g l ≤ lawCost l μ := by
  obtain ⟨K,hK,-,ha,hm⟩ := centered_integral hμ
  have he := g_le_cost hl hK
  rw [lawCost_formula hμ,← ha,← hm]
  unfold cost at he
  linarith

/-- Equality of the geometric problem and the problem over all
Borel probability laws on the line with finite first moment. -/
theorem real_law_minimum (hl : 0 < l) :
    IsLeast {z | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      Integrable (fun x => x) μ ∧ z = lawCost l μ} (2*g l) := by
  obtain ⟨n,u,hu⟩ := exists_optimal hl
  let t : Fin n → ℝ := fun i => i.val
  let w := weights n u
  have hw : Law w := hu.toPath.law
  refine ⟨⟨atomic w t,hw.atomic_probability t,atomic_integrable _,?_⟩,?_⟩
  · have he := hu.toPath.padded_score (hw.path (fun i => i.isLt))
      (k := 0) (by omega) (fun j hj => by rw [Nat.zero_add,hu.toPath.cumulative_eq hj]) l
    rw [hu.value hl,he,hw.atomic_price,collision_nat w (fun i => i.isLt),
      energy_nat hw (fun i => i.isLt),score]
    ring
  rintro _ ⟨μ,hμ,hi,rfl⟩
  exact lawCost_lower hl hi

end Arithmetic.Shear

end
end Zonoid

end Papers.HeineShephard
