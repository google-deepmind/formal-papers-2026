module

/-
Formalization of Lemmas 4.5 and 4.25 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.InterpolationOrder
public import Papers.arxiv_2610_40510.SpinModels

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Configuration-model endpoints of the interpolation

Any fixed pairing admits an ordering with consecutive partners. Averaging a relabeling
of the half-edges preserves the uniform pairing measure. At the other endpoint the
partition sum and the fractional moment both factor into independent vertex terms.
-/

public section
namespace Papers.arxiv_2610_40510.Interpolation
open Finset MeasureTheory
open scoped BigOperators

variable {M d n : ℕ}

private lemma order_of_pairs {J : Type*} {g : Equiv.Perm J} (hg : SimpleGraph.IsPairing g)
    (f : ℕ → J) (hi : ∀ i < M, ∀ j < M, s(f i, g (f i)) = s(f j, g (f j)) → i = j)
    (hs : ∀ y, ∃ i < M, s(f i, g (f i)) = s(y, g y)) :
    ∃ o : Order J M, ∀ i, o.atPos (2 * i) = f i ∧ o.atPos (2 * i + 1) = g (f i) := by
  let x := fun i : ℕ => if i % 2 = 0 then f (i / 2) else g (f (i / 2))
  have hx (i : ℕ) : s(x i, g (x i)) = s(f (i / 2), g (f (i / 2))) := by
    unfold x
    split
    · rfl
    · rw [hg.apply_apply, Sym2.eq_swap]
  have hl (i : ℕ) : x (2 * i) = f i := by simp [x]
  have hr (i : ℕ) : x (2 * i + 1) = g (f i) := by
    rw [show x (2 * i + 1) = g (f ((2 * i + 1) / 2)) from
      ite_eq_right (by omega : (2 * i + 1) % 2 ≠ 0), show (2 * i + 1) / 2 = i by omega]
  refine ⟨⟨x, ?_, ?_⟩, fun i => ⟨hl i, hr i⟩⟩
  · intro i j hii hjj he
    have hq := hi (i / 2) (by omega) (j / 2) (by omega)
      (by rw [← hx, ← hx, he])
    unfold x at he
    rw [hq] at he
    split at he <;> split at he <;> first | omega | exact ((hg.apply_ne _ ) he).elim |
      exact ((hg.apply_ne _) he.symm).elim
  · intro y
    obtain ⟨i, hi', he⟩ := hs y
    rcases Sym2.eq_iff.mp he with h | h
    · exact ⟨2 * i, by omega, (hl i).trans h.1⟩
    · exact ⟨2 * i + 1, by omega, (hr i).trans h.2⟩

private lemma ordered_pairing (hM : d * n = 2 * M) (hpos : 0 < M)
    {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) :
    ∃ o : Order (RegHalfEdge d n) M, ∀ (σ : RegPairing d n) (w : Sym2 (RegHalfEdge d n) → ℝ),
      (∏ i ∈ range M, w s(σ (o.atPos (2 * i)), σ (o.atPos (2 * i + 1)))) =
        ∏ e ∈ pairingEdges (σ.permCongr g), w e := by
  have hcard : Fintype.card ↥(pairingEdges g) = M := by
    have hc := two_mul_card_pairingEdges hg
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hc
    rw [Fintype.card_coe]
    rw [mul_comm n d] at hc
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  have hex (i : Fin M) : ∃ x, s(x, g x) = (e i).1 := mem_pairingEdges_iff.mp (e i).2
  choose f' hf' using hex
  let f : ℕ → RegHalfEdge d n := fun i => f' ⟨i % M, Nat.mod_lt i hpos⟩
  have hf (i : ℕ) (hi : i < M) : s(f i, g (f i)) = (e ⟨i, hi⟩).1 := by
    unfold f
    rw [hf', show (⟨i % M, Nat.mod_lt i hpos⟩ : Fin M) = ⟨i, hi⟩ by
      exact Fin.ext (Nat.mod_eq_of_lt hi)]
  have hinj (i : ℕ) (hi : i < M) (j : ℕ) (hj : j < M)
      (he : s(f i, g (f i)) = s(f j, g (f j))) : i = j := by
    rw [hf i hi, hf j hj] at he
    exact congrArg Fin.val (e.injective (Subtype.ext he))
  have hsurj (y) : ∃ i < M, s(f i, g (f i)) = s(y, g y) := by
    obtain ⟨i, he⟩ := e.surjective ⟨s(y, g y), mem_pairingEdges_iff.mpr ⟨_, rfl⟩⟩
    exact ⟨i, i.isLt, (hf i i.isLt).trans (congrArg Subtype.val he)⟩
  obtain ⟨o, ho⟩ := order_of_pairs hg f hinj hsurj
  refine ⟨o, fun σ w => ?_⟩
  have hmap (i : ℕ) : s(σ (o.atPos (2 * i)), σ (o.atPos (2 * i + 1))) =
      Sym2.map σ s(f i, g (f i)) := by rw [(ho i).1, (ho i).2]; rfl
  simp only [hmap]
  refine prod_bij (fun i _ => Sym2.map σ s(f i, g (f i))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact mem_pairingEdges_iff.mpr ⟨σ (f i), by simp⟩
  · intro i hi j hj he
    exact hinj i (mem_range.mp hi) j (mem_range.mp hj) (Sym2.map.injective σ.injective he)
  · intro a ha
    obtain ⟨x, rfl⟩ := mem_pairingEdges_iff.mp ha
    obtain ⟨i, hi, he⟩ := hsurj (σ.symm x)
    exact ⟨i, mem_range.mpr hi, by rw [he]; simp⟩

lemma average_relabel (f : RegPairing d n → ℝ) :
    (∫ g, (𝔼 σ : RegPairing d n, f (σ.permCongr g)) ∂cmMeasure d n) =
      ∫ g, f g ∂cmMeasure d n := by
  let s := SimpleGraph.pairingFinset (RegHalfEdge d n)
  have he (σ : RegPairing d n) : ∑ g ∈ s, f (σ.permCongr g) = ∑ g ∈ s, f g := by
    exact sum_equiv σ.permCongr (fun g => by
      simp only [s, SimpleGraph.mem_pairingFinset, SimpleGraph.isPairing_permCongr_iff])
      fun _ _ => rfl
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, integral_uniformOn_finset,
    integral_uniformOn_finset, ← expect_sum_comm]
  simp only [s] at he
  simp only [he, expect_const univ_nonempty]

namespace Model
variable {S Θ : Type*} [Fintype S] (A : Model S Θ)

/-- Product of activities on the vertices with spins read at the incident half-edges. -/
@[expose] noncomputable def ensemble (d n : ℕ) : Ensemble (Fin n → S) (RegHalfEdge d n) S where
  prior u := ∏ v, A.a (u v)
  positive _ := prod_pos fun _ _ => A.active _
  spin u j := u j.1

/-- Interaction on an unordered pair of stubs. -/
@[expose] noncomputable def factor (d : ℕ) (u : Fin n → S) : Sym2 (RegHalfEdge d n) → ℝ :=
  Sym2.lift ⟨fun x y => A.bond (.inl (u x.1)) (.inl (u y.1)), fun _ _ => A.bond_comm _ _⟩

/-- Partition function on the multigraph of a pairing. -/
@[expose] noncomputable def partition (g : RegPairing d n) : ℝ :=
  ∑ u : Fin n → S, (∏ v, A.a (u v)) * ∏ e ∈ pairingEdges g, A.factor d u e

/-- Partition function of a single vertex with independent fields on the incident stubs. -/
@[expose] noncomputable def vertex (d : ℕ) (t : Fin d → Θ) : ℝ :=
  ∑ s, A.a s * ∏ i, A.bond (.inl s) (.inr (t i))

lemma factor_pos (u : Fin n → S) (e : Sym2 (RegHalfEdge d n)) :
    0 < A.factor d u e := by
  induction e using Sym2.ind with
  | _ x y => exact A.bond_pos _ _

lemma partition_pos [Nonempty S] (g : RegPairing d n) : 0 < A.partition g :=
  sum_pos (fun _ _ => mul_pos (prod_pos fun _ _ => A.active _)
    (prod_pos fun _ _ => A.factor_pos _ _)) univ_nonempty

lemma vertex_pos [Nonempty S] (d : ℕ) (t : Fin d → Θ) : 0 < A.vertex d t :=
  sum_pos (fun _ _ => mul_pos (A.active _) (prod_pos fun _ _ => A.bond_pos _ _)) univ_nonempty

private lemma reverse_prod (o : Order (RegHalfEdge d n) M) (σ : RegPairing d n)
    (f : RegHalfEdge d n → ℝ) :
    ∏ i ∈ range (2 * M), f (σ (o.atPos (2 * M - (i + 1)))) = ∏ j, f j := by
  refine prod_bij (fun i _ => σ (o.atPos (2 * M - (i + 1)))) (fun _ _ => mem_univ _)
    ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have h := o.inj (by omega : 2 * M - (i + 1) < 2 * M)
      (by omega : 2 * M - (j + 1) < 2 * M) (σ.injective he)
    omega
  · intro j _
    obtain ⟨i, hi, he⟩ := o.covers (σ.symm j)
    refine ⟨2 * M - (i + 1), mem_range.mpr (by omega), ?_⟩
    rw [show 2 * M - (2 * M - (i + 1) + 1) = i by omega, he, σ.apply_symm_apply]

lemma sum_fields (o : Order (RegHalfEdge d n) M) (σ : RegPairing d n)
    (t : RegHalfEdge d n → Θ) :
    ∑ u, o.weight A (A.ensemble d n) σ 0 (2 * M) t u =
      ∏ v : Fin n, A.vertex d (fun i => t ⟨v, i⟩) := by
  unfold vertex
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [Order.weight, ensemble, range_zero, prod_empty, mul_one]
  rw [reverse_prod o σ (fun j => A.bond (.inl (u j.1)) (.inr (t j))),
    Fintype.prod_sigma, prod_mul_distrib]

private lemma prod_pow {X : Type*} (s : Finset X) (f : X → ℝ) (h : ∀ x, 0 < f x) (m : ℝ) :
    (∏ i ∈ s, f i) ^ m = ∏ i ∈ s, f i ^ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi,
      Real.mul_rpow (h i).le (prod_nonneg fun j _ => (h j).le), ih]

variable [Fintype Θ] (p : Law Θ) (m : ℝ)

/-- Single-vertex fractional moment of independent fields. -/
@[expose] noncomputable def vertexMoment (d : ℕ) : ℝ :=
  ∑ t, (p.iid (Fin d)).p t * A.vertex d t ^ m

lemma path_fields [Nonempty S] (o : Order (RegHalfEdge d n) M) :
    o.path A (A.ensemble d n) p m 0 (2 * M) = (n : ℝ) * Real.log (A.vertexMoment p m d) := by
  have he (σ : RegPairing d n) :
      (∑ t, (p.iid (RegHalfEdge d n)).p t *
        (∑ u, o.weight A (A.ensemble d n) σ 0 (2 * M) t u) ^ m) =
        (A.vertexMoment p m d) ^ n := by
    rw [show (A.vertexMoment p m d) ^ n = ∏ _ : Fin n, A.vertexMoment p m d by simp]
    unfold vertexMoment
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv
      (Equiv.piCurry (β := fun _ : Fin n => Fin d) (fun _ _ => Θ)) _ _ fun t => ?_
    rw [A.sum_fields o σ t, prod_pow _ _ (fun _ => A.vertex_pos _ _) m, prod_mul_distrib]
    simp only [Law.iid, Fintype.prod_sigma, Equiv.piCurry_apply, Sigma.curry]
    rfl
  unfold Order.path logMoment
  simp only [he, expect_const univ_nonempty, Real.log_pow]

lemma path_pairs [Nonempty S] (hM : d * n = 2 * M) (hpos : 0 < M)
    {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) :
    ∃ o : Order (RegHalfEdge d n) M, o.path A (A.ensemble d n) p m M 0 =
      m * 𝔼 σ : RegPairing d n, Real.log (A.partition (σ.permCongr g)) := by
  obtain ⟨o, ho⟩ := ordered_pairing hM hpos hg
  refine ⟨o, ?_⟩
  have he (σ : RegPairing d n) (t : RegHalfEdge d n → Θ) :
      ∑ u, o.weight A (A.ensemble d n) σ M 0 t u = A.partition (σ.permCongr g) := by
    unfold partition
    refine sum_congr rfl fun u _ => ?_
    rw [← ho σ (A.factor d u)]
    simp only [Order.weight, range_zero, prod_empty, mul_one]
    rfl
  unfold Order.path logMoment
  rw [mul_expect]
  refine expect_congr rfl fun σ _ => ?_
  simp only [he, ← sum_mul, Law.total, one_mul, Real.log_rpow (A.partition_pos _)]

/-- Finite configuration-model interpolation with explicit errors.
Here `M = dn/2` is the number of pairs and `H` controls the reserve of free sites. -/
theorem finite_bound [Nonempty S] (ha : AdmissibleN d n) (hM : d * n = 2 * M)
    {H : ℕ} (hH : 0 < H) (hHM : H ≤ M) {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    m * (∫ g, Real.log (A.partition g) ∂cmMeasure d n) + M * A.correction p m ≤
      n * Real.log (A.vertexMoment p m d) + 3 * H * A.cost m + 2 * M * A.cost m / H := by
  let f : RegPairing d n → ℝ := fun g => Real.log (A.partition g)
  let R := n * Real.log (A.vertexMoment p m d) + 3 * H * A.cost m + 2 * M * A.cost m / H
  have hp (g : RegPairing d n) (hg : SimpleGraph.IsPairing g) :
      m * (𝔼 σ : RegPairing d n, f (σ.permCongr g)) + M * A.correction p m ≤ R := by
    obtain ⟨o, ho⟩ := A.path_pairs p m hM (hH.trans_le hHM) hg
    have he := (o.path_bounds A (A.ensemble d n) p hm hm1).compare hH hHM
    rw [ho, A.path_fields] at he
    exact he
  have hprob : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure ha
  have hs : (∫ g, m * (𝔼 σ : RegPairing d n, f (σ.permCongr g)) +
      M * A.correction p m ∂cmMeasure d n) ≤ ∫ _ : RegPairing d n, R ∂cmMeasure d n := by
    rw [cmMeasure, SimpleGraph.configPairingMeasure_def, integral_uniformOn_finset,
      integral_uniformOn_finset, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun g hg => hp g (SimpleGraph.mem_pairingFinset.mp hg)) (by positivity)
  rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
    average_relabel f, integral_const, integral_const, probReal_univ, one_smul, one_smul] at hs
  exact hs

end Model
end Papers.arxiv_2610_40510.Interpolation
