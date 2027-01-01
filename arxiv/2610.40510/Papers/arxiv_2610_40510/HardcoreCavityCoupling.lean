module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.RSMeasureProperties
public import Papers.arxiv_2610_40510.HardcoreFiniteGraph
public import Papers.arxiv_2610_40510.HardcoreCavitySurgery

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Root Cavity Coupling for the Hardcore Model (Lemma 4.7 and Eq. 14)

Formalizes the pushforward identities, root-pair comparisons, uniform Radon–Nikodym comparison
(**Lemma 4.7**, `lem:cavity-increment-comparison`), change-of-measure corollaries, and the
free-energy increment coupling identity (**Eq. 14**) of Chen–Wang–Zhang, *Zero-freeness for Random
Regular Graphs up to the Replica Symmetry Breaking Threshold* (arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

section CavityCoupling

/-- Pushforward identity: expectation of a function of `(G', e)` under the cavity coupling equals
the expectation under `cavityCoupledPMF`. -/
theorem cavity_expect_pushforward {d n : ℕ} (hn : 2 ≤ n)
    (Ψ : SimpleGraph (Fin (n - 2)) → (Fin d → Fin (n - 2) × Fin (n - 2)) → ℝ) :
    cavityCoupledExpect hn
      (fun G τ B C => Ψ (cavityGraph G τ B C) (fun i => (B i, C i))) =
      ∑ H : SimpleGraph (Fin (n - 2)), ∑ e : Fin d → Fin (n - 2) × Fin (n - 2),
        cavityCoupledPMF hn H e * Ψ H e := by
  classical
  rw [cavityCoupledExpect]
  simp only [cavityCoupledPMF, cavityCoupledExpect, Finset.mul_sum, Finset.sum_mul]
  let F := fun (G : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n))
      (p : (Fin d → Fin (n - 2)) × (Fin d → Fin (n - 2)))
      (H : SimpleGraph (Fin (n - 2))) (e : Fin d → Fin (n - 2) × Fin (n - 2)) =>
    (1 / (#(regGraphs d n) : ℝ)) * ((1 / (#(validPerms hn G) : ℝ)) *
      ((1 / ((d.factorial : ℝ) ^ 2)) *
        (if cavityGraph G τ p.1 p.2 = H ∧ (fun i => (p.1 i, p.2 i)) = e then 1 else 0))) * Ψ H e
  have hinner : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC hn G τ,
      (1 / (#(regGraphs d n) : ℝ)) * ((1 / (#(validPerms hn G) : ℝ)) *
        ((1 / ((d.factorial : ℝ) ^ 2)) *
          Ψ (cavityGraph G τ p.1 p.2) (fun i => (p.1 i, p.2 i)))) =
      ∑ H : SimpleGraph (Fin (n - 2)), ∑ e : Fin d → Fin (n - 2) × Fin (n - 2), F G τ p H e := by
    intro G _ τ _ p _
    symm
    have h1 : ∀ H : SimpleGraph (Fin (n - 2)),
        (∑ e : Fin d → Fin (n - 2) × Fin (n - 2), F G τ p H e) =
        if cavityGraph G τ p.1 p.2 = H then
          (1 / (#(regGraphs d n) : ℝ)) * ((1 / (#(validPerms hn G) : ℝ)) *
            ((1 / ((d.factorial : ℝ) ^ 2)) * Ψ H (fun i => (p.1 i, p.2 i))))
        else 0 := fun H => by
      dsimp only [F]
      rw [Finset.sum_eq_single (fun i => (p.1 i, p.2 i))]
      · by_cases hH : cavityGraph G τ p.1 p.2 = H <;> simp [hH, mul_assoc]
      · intro e _ he; simp [Ne.symm he]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [h1]
    rw [Finset.sum_eq_single (cavityGraph G τ p.1 p.2)]
    · simp
    · intro H _ hH; simp [Ne.symm hH]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  calc ∑ G ∈ regGraphs d n, ∑ τ ∈ validPerms hn G, ∑ p ∈ validBC hn G τ,
          (1 / (#(regGraphs d n) : ℝ)) * ((1 / (#(validPerms hn G) : ℝ)) *
            ((1 / ((d.factorial : ℝ) ^ 2)) *
              Ψ (cavityGraph G τ p.1 p.2) (fun i => (p.1 i, p.2 i))))
      = ∑ G ∈ regGraphs d n, ∑ τ ∈ validPerms hn G, ∑ p ∈ validBC hn G τ,
          ∑ H : SimpleGraph (Fin (n - 2)), ∑ e : Fin d → Fin (n - 2) × Fin (n - 2),
            F G τ p H e :=
        Finset.sum_congr rfl fun G hG => Finset.sum_congr rfl fun τ hτ =>
          Finset.sum_congr rfl fun p hp => hinner G hG τ hτ p hp
    _ = ∑ G ∈ regGraphs d n, ∑ τ ∈ validPerms hn G,
          ∑ H : SimpleGraph (Fin (n - 2)), ∑ p ∈ validBC hn G τ,
            ∑ e : Fin d → Fin (n - 2) × Fin (n - 2), F G τ p H e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ G ∈ regGraphs d n, ∑ H : SimpleGraph (Fin (n - 2)), ∑ τ ∈ validPerms hn G,
          ∑ p ∈ validBC hn G τ, ∑ e : Fin d → Fin (n - 2) × Fin (n - 2), F G τ p H e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ H : SimpleGraph (Fin (n - 2)), ∑ G ∈ regGraphs d n, ∑ τ ∈ validPerms hn G,
          ∑ p ∈ validBC hn G τ, ∑ e : Fin d → Fin (n - 2) × Fin (n - 2), F G τ p H e :=
        Finset.sum_comm
    _ = ∑ H : SimpleGraph (Fin (n - 2)), ∑ G ∈ regGraphs d n, ∑ τ ∈ validPerms hn G,
          ∑ e : Fin d → Fin (n - 2) × Fin (n - 2), ∑ p ∈ validBC hn G τ, F G τ p H e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ H : SimpleGraph (Fin (n - 2)), ∑ G ∈ regGraphs d n,
          ∑ e : Fin d → Fin (n - 2) × Fin (n - 2), ∑ τ ∈ validPerms hn G,
            ∑ p ∈ validBC hn G τ, F G τ p H e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ H : SimpleGraph (Fin (n - 2)), ∑ e : Fin d → Fin (n - 2) × Fin (n - 2),
          ∑ G ∈ regGraphs d n, ∑ τ ∈ validPerms hn G, ∑ p ∈ validBC hn G τ, F G τ p H e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Additivity of `cavityCoupledExpect`. -/
theorem cavityCoupledExpect_add {d n : ℕ} (hn : 2 ≤ n) (Φ₁ Φ₂ : SimpleGraph (Fin n) →
    Equiv.Perm (Fin n) → (Fin d → Fin (n - 2)) → (Fin d → Fin (n - 2)) → ℝ) :
    cavityCoupledExpect hn (fun G τ B C => Φ₁ G τ B C + Φ₂ G τ B C) =
      cavityCoupledExpect hn Φ₁ + cavityCoupledExpect hn Φ₂ := by
  simp only [cavityCoupledExpect, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `cavityCoupledExpect`. -/
theorem cavityCoupledExpect_sub {d n : ℕ} (hn : 2 ≤ n) (Φ₁ Φ₂ : SimpleGraph (Fin n) →
    Equiv.Perm (Fin n) → (Fin d → Fin (n - 2)) → (Fin d → Fin (n - 2)) → ℝ) :
    cavityCoupledExpect hn (fun G τ B C => Φ₁ G τ B C - Φ₂ G τ B C) =
      cavityCoupledExpect hn Φ₁ - cavityCoupledExpect hn Φ₂ := by
  simp only [cavityCoupledExpect, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `cavityCoupledExpect`. -/
theorem cavityCoupledExpect_const_mul {d n : ℕ} (hn : 2 ≤ n) (c : ℝ)
    (Φ : SimpleGraph (Fin n) → Equiv.Perm (Fin n) → (Fin d → Fin (n - 2)) →
      (Fin d → Fin (n - 2)) → ℝ) :
    cavityCoupledExpect hn (fun G τ B C => c * Φ G τ B C) = c * cavityCoupledExpect hn Φ := by
  simp only [cavityCoupledExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- Nonnegativity of `cavityCoupledExpect` for pointwise nonnegative functions on valid tuples. -/
theorem cavityCoupledExpect_nonneg {d n : ℕ} (hn : 2 ≤ n)
    {Φ : SimpleGraph (Fin n) → Equiv.Perm (Fin n) → (Fin d → Fin (n - 2)) →
      (Fin d → Fin (n - 2)) → ℝ}
    (hΦ : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC hn G τ, 0 ≤ Φ G τ p.1 p.2) :
    0 ≤ cavityCoupledExpect hn Φ := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun G hG =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun τ hτ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp => hΦ G hG τ hτ p hp)))

/-- Monotonicity of `cavityCoupledExpect` on valid tuples. -/
theorem cavityCoupledExpect_mono {d n : ℕ} (hn : 2 ≤ n)
    {Φ₁ Φ₂ : SimpleGraph (Fin n) → Equiv.Perm (Fin n) → (Fin d → Fin (n - 2)) →
      (Fin d → Fin (n - 2)) → ℝ}
    (hle : ∀ G ∈ regGraphs d n, ∀ τ ∈ validPerms hn G, ∀ p ∈ validBC hn G τ,
      Φ₁ G τ p.1 p.2 ≤ Φ₂ G τ p.1 p.2) :
    cavityCoupledExpect hn Φ₁ ≤ cavityCoupledExpect hn Φ₂ := by
  have h := cavityCoupledExpect_nonneg hn (Φ := fun G τ B C => Φ₂ G τ B C - Φ₁ G τ B C)
    fun G hG τ hτ p hp => sub_nonneg.mpr (hle G hG τ hτ p hp)
  rw [cavityCoupledExpect_sub] at h; linarith

/-- Triangle inequality for `cavityCoupledExpect`. -/
theorem abs_cavityCoupledExpect_le {d n : ℕ} (hn : 2 ≤ n)
    (Φ : SimpleGraph (Fin n) → Equiv.Perm (Fin n) → (Fin d → Fin (n - 2)) →
      (Fin d → Fin (n - 2)) → ℝ) :
    |cavityCoupledExpect hn Φ| ≤ cavityCoupledExpect hn (fun G τ B C => |Φ G τ B C|) := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have h := cavityCoupledExpect_mono hn (Φ₁ := fun G τ B C => -|Φ G τ B C|) (Φ₂ := Φ)
      fun _ _ _ _ _ _ => neg_abs_le _
    rw [show (fun G τ B C => -|Φ G τ B C|) = fun G τ B C => (-1 : ℝ) * |Φ G τ B C| by
      ext; ring, cavityCoupledExpect_const_mul] at h; linarith
  · exact cavityCoupledExpect_mono hn fun _ _ _ _ _ _ => le_abs_self _

/-- For functions depending only on `G`, `cavityCoupledExpect` equals the `rrgMeasure d n`
expectation whenever `validPerms hn G` is nonempty on `regGraphs d n`. -/
theorem cavityCoupledExpect_graph_only {d n : ℕ} (hn : 2 ≤ n) (hne : (regGraphs d n).Nonempty)
    (hvp : ∀ G ∈ regGraphs d n, (validPerms hn G).Nonempty) (f : SimpleGraph (Fin n) → ℝ) :
    cavityCoupledExpect (d := d) hn (fun G _ _ _ => f G) = ∫ G, f G ∂rrgMeasure d n := by
  rw [cavityCoupledExpect, integral_rrgMeasure_eq_avg hne]
  congr 1; refine Finset.sum_congr rfl fun G hG => ?_
  have hvp0 : (#(validPerms hn G) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hvp G hG)).ne'
  have hdf : ((d.factorial : ℝ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hinner : ∀ τ ∈ validPerms hn G,
      (1 / ((d.factorial : ℝ) ^ 2)) * ∑ _p ∈ validBC hn G τ, f G = f G := fun τ hτ => by
    rw [Finset.sum_const, card_validBC_eq hn hG hτ, nsmul_eq_mul, Nat.cast_pow]
    field_simp [hdf]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  field_simp [hvp0]

/-- Nonnegativity of `cavityCoupledPMF`. -/
theorem cavityCoupledPMF_nonneg {d n : ℕ} (hn : 2 ≤ n) (H : SimpleGraph (Fin (n - 2)))
    (e : Fin d → Fin (n - 2) × Fin (n - 2)) : 0 ≤ cavityCoupledPMF hn H e :=
  cavityCoupledExpect_nonneg hn fun _ _ _ _ _ _ => by split_ifs <;> norm_num

/-- `cavityCoupledPMF` vanishes outside `IsCavityMarked`. -/
theorem cavityCoupledPMF_eq_zero_of_not_marked {d n : ℕ} (hn : 2 ≤ n)
    {H : SimpleGraph (Fin (n - 2))} {e : Fin d → Fin (n - 2) × Fin (n - 2)}
    (hnot : ¬ IsCavityMarked H e) : cavityCoupledPMF hn H e = 0 := by
  classical
  simp only [cavityCoupledPMF, cavityCoupledExpect]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun G hG =>
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ hτ =>
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => ?_)))
  split_ifs with h
  · exact False.elim (hnot (h.1 ▸ h.2 ▸ isCavityMarked_of_valid hn hG hτ hp))
  · rfl

/-- Total probability mass of `cavityCoupledPMF` equals `1`. -/
theorem sum_cavityCoupledPMF {d n : ℕ} (hn : 2 ≤ n) (hne : (regGraphs d n).Nonempty)
    (hvp : ∀ G ∈ regGraphs d n, (validPerms hn G).Nonempty) :
    ∑ H : SimpleGraph (Fin (n - 2)), ∑ e : Fin d → Fin (n - 2) × Fin (n - 2),
      cavityCoupledPMF hn H e = 1 := by
  have hpush := cavity_expect_pushforward hn (d := d) (fun _ _ => (1 : ℝ))
  simp only [mul_one] at hpush
  rw [← hpush, cavityCoupledExpect_graph_only hn hne hvp (fun _ => (1 : ℝ)),
    integral_rrgMeasure_eq_avg hne, Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_cancel]
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'

/-- Nonnegativity of `cavityRefPMF`. -/
theorem cavityRefPMF_nonneg (d m : ℕ) (H : SimpleGraph (Fin m)) (e : Fin d → Fin m × Fin m) :
    0 ≤ cavityRefPMF d m H e := by
  classical simp only [cavityRefPMF]; split_ifs <;> positivity

/-- For functions depending only on `H`, `cavityRefExpect` equals the `rrgMeasure d m`
expectation. -/
theorem cavityRefExpect_graph_only {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hne : (regGraphs d m).Nonempty) (f : SimpleGraph (Fin m) → ℝ) :
    cavityRefExpect d m (fun H _ => f H) = ∫ H, f H ∂rrgMeasure d m := by
  classical
  rw [cavityRefExpect, integral_rrgMeasure_eq_avg hne, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (regGraphs d m))]
  · refine Finset.sum_congr rfl fun H hH => ?_
    let E : Finset (Fin d → Fin m × Fin m) :=
      Finset.univ.filter fun e => ∀ i : Fin d, H.Adj (e i).1 (e i).2
    have hEcard : #E = (d * m) ^ d := (card_cavityMarkedTuples_bounds hd hH).1
    have hsum : ∑ e : Fin d → Fin m × Fin m, cavityRefPMF d m H e * f H =
        ∑ _e ∈ E, (1 / ((#(regGraphs d m) : ℝ) * ((d * m : ℝ) ^ d))) * f H := by
      dsimp only [E]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ => ?_
      simp only [cavityRefPMF, hH, true_and]; split_ifs <;> simp
    rw [hsum, Finset.sum_const, hEcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul]
    have hdm0 : ((d : ℝ) * (m : ℝ)) ^ d ≠ 0 := by positivity
    have hG0 : (#(regGraphs d m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    field_simp [hdm0, hG0]
  · intro H _ hH
    exact Finset.sum_eq_zero fun e _ => by simp [cavityRefPMF, hH]

/-- Under `cavityRefExpect`, each coordinate `e i` is a uniform directed edge of `H`. -/
theorem cavityRefExpect_single_edge {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hne : (regGraphs d m).Nonempty) (i : Fin d) (f : SimpleGraph (Fin m) → Fin m → Fin m → ℝ) :
    cavityRefExpect d m (fun H e => f H (e i).1 (e i).2) =
      ∫ H, (1 / ((d : ℝ) * (m : ℝ))) * ∑ p ∈ dirEdges H, f H p.1 p.2 ∂rrgMeasure d m := by
  classical
  rw [cavityRefExpect, integral_rrgMeasure_eq_avg hne, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (regGraphs d m))]
  · refine Finset.sum_congr rfl fun H hH => ?_
    let E : Finset (Fin d → Fin m × Fin m) :=
      Finset.univ.filter fun e => ∀ k : Fin d, H.Adj (e k).1 (e k).2
    have hsum : ∑ e : Fin d → Fin m × Fin m, cavityRefPMF d m H e * f H (e i).1 (e i).2 =
        (1 / ((#(regGraphs d m) : ℝ) * ((d * m : ℝ) ^ d))) *
          ∑ e ∈ E, f H (e i).1 (e i).2 := by
      dsimp only [E]; rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [cavityRefPMF, hH, true_and]; split_ifs <;> simp
    have hfib : ∑ e ∈ E, f H (e i).1 (e i).2 =
        ((d * m : ℝ) ^ (d - 1)) * ∑ p ∈ dirEdges H, f H p.1 p.2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin d → Fin m × Fin m => e i)
        (t := dirEdges H) fun e he => by
          have he' : ∀ k : Fin d, H.Adj (e k).1 (e k).2 := (Finset.mem_filter.mp he).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he' i⟩]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hcard_fib : #(E.filter fun e => e i = p) = (d * m) ^ (d - 1) := by
        let rest := Fintype.piFinset fun _ : {k : Fin d // k ≠ i} => dirEdges H
        have hbij : #(E.filter fun e => e i = p) = #rest :=
          Finset.card_nbij (fun e => fun k : {k : Fin d // k ≠ i} => e k.1)
            (fun e he => Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun k =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1).2 k.1⟩))
            (fun e₁ he₁ e₂ he₂ heq => funext fun k => by
              by_cases hk : k = i
              · exact hk ▸ ((Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2.trans
                  (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2.symm)
              · exact congrFun heq ⟨k, hk⟩)
            (fun r hr => ⟨fun k => if h : k = i then p else r ⟨k, h⟩,
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun k => by
                  by_cases hk : k = i
                  · simp only [hk, ↓reduceDIte]; exact (Finset.mem_filter.mp hp).2
                  · simp only [hk, ↓reduceDIte]
                    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hr)
                      ⟨k, hk⟩)).2⟩, by simp⟩),
              funext fun ⟨k, hk⟩ => by simp [hk]⟩)
        rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_dirEdges_eq hH,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2],
        Finset.sum_const, hcard_fib, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul]
    rw [hsum, hfib]
    have hpow : ((d : ℝ) * (m : ℝ)) ^ d = ((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ)) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    have hdm0 : (d : ℝ) * (m : ℝ) ≠ 0 := by positivity
    have hdm1 : ((d : ℝ) * (m : ℝ)) ^ (d - 1) ≠ 0 := pow_ne_zero _ hdm0
    have hG0 : (#(regGraphs d m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    rw [hpow]; field_simp [hdm0, hdm1, hG0]
  · intro H _ hH
    exact Finset.sum_eq_zero fun e _ => by simp [cavityRefPMF, hH]

/-- Comparing root-pair expectations under `cavityCoupledExpect` with uniform pair averages on
`Fin n × Fin n` (nonnegative upper bound). -/
theorem cavityCoupledExpect_root_pair_le {d n : ℕ} (hn : 2 ≤ n) (hne : (regGraphs d n).Nonempty)
    (hlarge : 2 * (1 + d + d ^ 2 + d ^ 3) ≤ n)
    {g : SimpleGraph (Fin n) → Fin n → Fin n → ℝ} (hg : ∀ G u v, 0 ≤ g G u v) :
    cavityCoupledExpect (d := d) hn (fun G τ _ _ => g G (τ (cavRoot1 hn)) (τ (cavRoot2 hn))) ≤
      2 * ∫ G, (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ v : Fin n, g G u v ∂rrgMeasure d n := by
  classical
  rw [cavityCoupledExpect, integral_rrgMeasure_eq_avg hne, mul_left_comm]
  conv_rhs => rw [Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun G hG => ?_)
    (show (0 : ℝ) ≤ 1 / (#(regGraphs d n) : ℝ) by positivity)
  have hdf : ((d.factorial : ℝ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hinner : ∀ τ ∈ validPerms hn G,
      (1 / ((d.factorial : ℝ) ^ 2)) * ∑ _p ∈ validBC (d := d) hn G τ,
        g G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) = g G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) :=
    fun τ hτ => by
      rw [Finset.sum_const, card_validBC_eq hn hG hτ, nsmul_eq_mul, Nat.cast_pow]; field_simp [hdf]
  rw [Finset.sum_congr rfl hinner]
  let goodPairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => DistGeFour G p.1 p.2
  have hsum_gp : ∑ τ ∈ validPerms hn G, g G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) =
      ((n - 2).factorial : ℝ) * ∑ p ∈ goodPairs, g G p.1 p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := validPerms hn G) (t := goodPairs)
      (g := fun τ : Equiv.Perm (Fin n) => (τ (cavRoot1 hn), τ (cavRoot2 hn))) fun τ hτ => by
        rw [validPerms, Finset.mem_filter] at hτ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ.2⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hfib : ((validPerms hn G).filter fun τ => (τ (cavRoot1 hn), τ (cavRoot2 hn)) = p) =
        Finset.univ.filter fun τ => τ (cavRoot1 hn) = p.1 ∧ τ (cavRoot2 hn) = p.2 := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, validPerms, Prod.ext_iff]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨by rw [h1, h2]; exact (Finset.mem_filter.mp hp).2, h1, h2⟩⟩
    rw [Finset.sum_congr rfl fun τ hτ => by
        have h := (Finset.mem_filter.mp hτ).2
        rw [show τ (cavRoot1 hn) = p.1 from congrArg Prod.fst h,
          show τ (cavRoot2 hn) = p.2 from congrArg Prod.snd h],
      Finset.sum_const, hfib, card_perms_root_pair hn (Finset.mem_filter.mp hp).2.1, nsmul_eq_mul]
  have hgp_lb : n * n ≤ 2 * goodPairs.card := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p => DistGeFour G p.1 p.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    have hbad := card_not_distGeFour_pairs_le hG
    have h1 : 2 * (n * (1 + d + d ^ 2 + d ^ 3)) ≤ n * n := by nlinarith
    dsimp only [goodPairs] at *; omega
  have hgp_pos : (0 : ℝ) < (goodPairs.card : ℝ) := by
    have : 0 < goodPairs.card := by nlinarith
    exact Nat.cast_pos.mpr this
  have hfact_ne : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hsum_gp, card_validPerms_eq_goodPairs hn G, Nat.cast_mul,
    show 1 / ((goodPairs.card : ℝ) * ((n - 2).factorial : ℝ)) *
      (((n - 2).factorial : ℝ) * ∑ p ∈ goodPairs, g G p.1 p.2) =
      (1 / (goodPairs.card : ℝ)) * ∑ p ∈ goodPairs, g G p.1 p.2 by
      field_simp [hgp_pos.ne', hfact_ne]]
  have hsum_le : ∑ p ∈ goodPairs, g G p.1 p.2 ≤ ∑ u : Fin n, ∑ v : Fin n, g G u v := by
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hg G p.1 p.2
  have hinv_le : 1 / (goodPairs.card : ℝ) ≤ 2 * (1 / ((n : ℝ) ^ 2)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_one_div, div_le_div_iff₀ hgp_pos (pow_pos hn_pos 2), one_mul]
    have : ((n * n : ℕ) : ℝ) ≤ ((2 * goodPairs.card : ℕ) : ℝ) := Nat.cast_le.mpr hgp_lb
    push_cast at this; linarith [show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
  calc (1 / (goodPairs.card : ℝ)) * ∑ p ∈ goodPairs, g G p.1 p.2
      ≤ (1 / (goodPairs.card : ℝ)) * ∑ u : Fin n, ∑ v : Fin n, g G u v :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (2 * (1 / ((n : ℝ) ^ 2))) * ∑ u : Fin n, ∑ v : Fin n, g G u v :=
        mul_le_mul_of_nonneg_right hinv_le
          (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hg G u v)
    _ = 2 * ((1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ v : Fin n, g G u v) := by ring

/-- Comparing bounded root-pair expectations under `cavityCoupledExpect` with uniform pair averages
on `Fin n × Fin n`. -/
theorem cavityCoupledExpect_root_pair_diff {d n : ℕ} (hn : 2 ≤ n) (hne : (regGraphs d n).Nonempty)
    (hlarge : 2 * (1 + d + d ^ 2 + d ^ 3) ≤ n) {M : ℝ} (hM : 0 ≤ M)
    {g : SimpleGraph (Fin n) → Fin n → Fin n → ℝ} (hg : ∀ G u v, |g G u v| ≤ M) :
    |cavityCoupledExpect (d := d) hn (fun G τ _ _ => g G (τ (cavRoot1 hn)) (τ (cavRoot2 hn))) -
        ∫ G, (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ v : Fin n, g G u v ∂rrgMeasure d n| ≤
      2 * ((1 + d + d ^ 2 + d ^ 3 : ℕ) : ℝ) * M / (n : ℝ) := by
  classical
  rw [cavityCoupledExpect, integral_rrgMeasure_eq_avg hne, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (by positivity)]
  have hterm : ∀ G ∈ regGraphs d n,
      |(1 / (#(validPerms hn G) : ℝ)) * ∑ τ ∈ validPerms hn G,
          (1 / ((d.factorial : ℝ) ^ 2)) * ∑ _p ∈ validBC (d := d) hn G τ,
            g G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) -
        (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ v : Fin n, g G u v| ≤
      2 * ((1 + d + d ^ 2 + d ^ 3 : ℕ) : ℝ) * M / (n : ℝ) := by
    intro G hG
    have hdf : ((d.factorial : ℝ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
    have hinner : ∀ τ ∈ validPerms hn G,
        (1 / ((d.factorial : ℝ) ^ 2)) * ∑ _p ∈ validBC (d := d) hn G τ,
          g G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) = g G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) :=
      fun τ hτ => by
        rw [Finset.sum_const, card_validBC_eq hn hG hτ, nsmul_eq_mul, Nat.cast_pow]
        field_simp [hdf]
    rw [Finset.sum_congr rfl hinner]
    let goodPairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => DistGeFour G p.1 p.2
    let badPairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => ¬ DistGeFour G p.1 p.2
    have hsum_gp : ∑ τ ∈ validPerms hn G, g G (τ (cavRoot1 hn)) (τ (cavRoot2 hn)) =
        ((n - 2).factorial : ℝ) * ∑ p ∈ goodPairs, g G p.1 p.2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := validPerms hn G) (t := goodPairs)
        (g := fun τ : Equiv.Perm (Fin n) => (τ (cavRoot1 hn), τ (cavRoot2 hn))) fun τ hτ => by
          rw [validPerms, Finset.mem_filter] at hτ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ.2⟩, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hfib : ((validPerms hn G).filter fun τ => (τ (cavRoot1 hn), τ (cavRoot2 hn)) = p) =
          Finset.univ.filter fun τ => τ (cavRoot1 hn) = p.1 ∧ τ (cavRoot2 hn) = p.2 := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, validPerms, Prod.ext_iff]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨by rw [h1, h2]; exact (Finset.mem_filter.mp hp).2, h1, h2⟩⟩
      rw [Finset.sum_congr rfl fun τ hτ => by
          have h := (Finset.mem_filter.mp hτ).2
          rw [show τ (cavRoot1 hn) = p.1 from congrArg Prod.fst h,
            show τ (cavRoot2 hn) = p.2 from congrArg Prod.snd h],
        Finset.sum_const, hfib, card_perms_root_pair hn (Finset.mem_filter.mp hp).2.1, nsmul_eq_mul]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p => DistGeFour G p.1 p.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    have hbad := card_not_distGeFour_pairs_le hG
    have hgp_pos : (0 : ℝ) < (goodPairs.card : ℝ) := by
      have : 0 < goodPairs.card := by dsimp only [goodPairs]; nlinarith
      exact Nat.cast_pos.mpr this
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfact_ne : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hsum_gp, card_validPerms_eq_goodPairs hn G, Nat.cast_mul,
      show 1 / ((goodPairs.card : ℝ) * ((n - 2).factorial : ℝ)) *
        (((n - 2).factorial : ℝ) * ∑ p ∈ goodPairs, g G p.1 p.2) =
        (1 / (goodPairs.card : ℝ)) * ∑ p ∈ goodPairs, g G p.1 p.2 by
        field_simp [hgp_pos.ne', hfact_ne]]
    have hsplit : ∑ u : Fin n, ∑ v : Fin n, g G u v =
        (∑ p ∈ goodPairs, g G p.1 p.2) + ∑ p ∈ badPairs, g G p.1 p.2 := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin n × Fin n => DistGeFour G p.1 p.2)]
    rw [hsplit]
    have hdiff_eq : (1 / (goodPairs.card : ℝ)) * ∑ p ∈ goodPairs, g G p.1 p.2 -
        (1 / ((n : ℝ) ^ 2)) * ((∑ p ∈ goodPairs, g G p.1 p.2) + ∑ p ∈ badPairs, g G p.1 p.2) =
        (1 / (goodPairs.card : ℝ) - 1 / ((n : ℝ) ^ 2)) * ∑ p ∈ goodPairs, g G p.1 p.2 -
          (1 / ((n : ℝ) ^ 2)) * ∑ p ∈ badPairs, g G p.1 p.2 := by ring
    rw [hdiff_eq]
    have hcoeff_nn : 0 ≤ 1 / (goodPairs.card : ℝ) - 1 / ((n : ℝ) ^ 2) := by
      rw [sub_nonneg]
      refine div_le_div_of_nonneg_left zero_le_one hgp_pos ?_
      have : ((goodPairs.card : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by dsimp only [goodPairs]; omega)
      push_cast at this; linarith [show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
    have hgp_abs : |∑ p ∈ goodPairs, g G p.1 p.2| ≤ (goodPairs.card : ℝ) * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => hg G p.1 p.2).trans_eq
        (by simp))
    have hbp_abs : |∑ p ∈ badPairs, g G p.1 p.2| ≤ (badPairs.card : ℝ) * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => hg G p.1 p.2).trans_eq
        (by simp))
    have htotR : (goodPairs.card : ℝ) + (badPairs.card : ℝ) = (n : ℝ) ^ 2 := by
      have : ((goodPairs.card + badPairs.card : ℕ) : ℝ) = ((n * n : ℕ) : ℝ) :=
        congrArg Nat.cast htot
      push_cast at this; linarith [show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
    have hbadR : (badPairs.card : ℝ) ≤ (n : ℝ) * ((1 + d + d ^ 2 + d ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hbad
    calc |(1 / (goodPairs.card : ℝ) - 1 / ((n : ℝ) ^ 2)) * ∑ p ∈ goodPairs, g G p.1 p.2 -
            (1 / ((n : ℝ) ^ 2)) * ∑ p ∈ badPairs, g G p.1 p.2|
        ≤ |(1 / (goodPairs.card : ℝ) - 1 / ((n : ℝ) ^ 2)) * ∑ p ∈ goodPairs, g G p.1 p.2| +
            |(1 / ((n : ℝ) ^ 2)) * ∑ p ∈ badPairs, g G p.1 p.2| := abs_sub _ _
      _ ≤ (1 / (goodPairs.card : ℝ) - 1 / ((n : ℝ) ^ 2)) * ((goodPairs.card : ℝ) * M) +
            (1 / ((n : ℝ) ^ 2)) * ((badPairs.card : ℝ) * M) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hcoeff_nn,
            abs_of_nonneg (show (0 : ℝ) ≤ 1 / ((n : ℝ) ^ 2) by positivity)]
          exact add_le_add (mul_le_mul_of_nonneg_left hgp_abs hcoeff_nn)
            (mul_le_mul_of_nonneg_left hbp_abs (by positivity))
      _ = 2 * (badPairs.card : ℝ) * M / ((n : ℝ) ^ 2) := by
          have hsub_eq : (n : ℝ) ^ 2 - (goodPairs.card : ℝ) = (badPairs.card : ℝ) := by linarith
          field_simp [hgp_pos.ne', hn_pos.ne']; rw [hsub_eq]; ring
      _ ≤ 2 * ((n : ℝ) * ((1 + d + d ^ 2 + d ^ 3 : ℕ) : ℝ)) * M / ((n : ℝ) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          have : 0 ≤ 2 * M := by positivity
          nlinarith
      _ = 2 * ((1 + d + d ^ 2 + d ^ 3 : ℕ) : ℝ) * M / (n : ℝ) := by
          field_simp [hn_pos.ne']
  calc (1 / (#(regGraphs d n) : ℝ)) * |∑ G ∈ regGraphs d n, _|
      ≤ (1 / (#(regGraphs d n) : ℝ)) * ∑ G ∈ regGraphs d n,
          (2 * ((1 + d + d ^ 2 + d ^ 3 : ℕ) : ℝ) * M / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hterm)) (by positivity)
    _ = 2 * ((1 + d + d ^ 2 + d ^ 3 : ℕ) : ℝ) * M / (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel
          (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'), one_mul]

private lemma cavityCoupledPMF_eq_sum_perms {d n : ℕ} (hn : 2 ≤ n)
    {H : SimpleGraph (Fin (n - 2))} {e : Fin d → Fin (n - 2) × Fin (n - 2)}
    (hM : IsCavityMarked H e) :
    cavityCoupledPMF hn H e =
      (1 / (#(regGraphs d n) : ℝ)) * (1 / ((d.factorial : ℝ) ^ 2)) *
        ∑ τ : Equiv.Perm (Fin n),
          1 / (#(validPerms hn ((cavityInverse hn H e).comap τ.symm)) : ℝ) := by
  classical
  simp only [cavityCoupledPMF, cavityCoupledExpect]
  have h1 : ∀ G ∈ regGraphs d n,
      (1 / (#(validPerms hn G) : ℝ)) * ∑ τ ∈ validPerms hn G,
        (1 / ((d.factorial : ℝ) ^ 2)) * ∑ p ∈ validBC hn G τ,
          (if cavityGraph G τ p.1 p.2 = H ∧ (fun i => (p.1 i, p.2 i)) = e then (1 : ℝ) else 0) =
      (1 / ((d.factorial : ℝ) ^ 2)) * ∑ τ : Equiv.Perm (Fin n),
        if τ ∈ validPerms hn G then
          (1 / (#(validPerms hn G) : ℝ)) * ∑ p ∈ validBC hn G τ,
            (if cavityGraph G τ p.1 p.2 = H ∧ (fun i => (p.1 i, p.2 i)) = e then (1 : ℝ) else 0)
        else 0 := fun G _ => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum,
      ← Finset.mul_sum]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm, ← mul_assoc]
  congr 1; refine Finset.sum_congr rfl fun τ _ => ?_
  have hval := cavityInverse_valid hn hM τ
  set Gτ := (cavityInverse hn H e).comap τ.symm
  rw [Finset.sum_eq_single Gτ]
  · simp only [hval.2.1, ↓reduceIte]
    let pe : (Fin d → Fin (n - 2)) × (Fin d → Fin (n - 2)) := (fun i => (e i).1, fun i => (e i).2)
    rw [Finset.sum_eq_single pe]
    · simp [pe, hval.2.2.2]
    · intro p _ hp
      split_ifs with hcond
      · exfalso; apply hp; apply Prod.ext <;> funext i
        · exact congrArg Prod.fst (congrFun hcond.2 i)
        · exact congrArg Prod.snd (congrFun hcond.2 i)
      · rfl
    · intro h; exact False.elim (h hval.2.2.1)
  · intro G hG hne
    split_ifs with hτG
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => ?_)
      split_ifs with hcond
      · exfalso; apply hne
        have hrec := cavityInverse_recover hn hτG hp
        rw [hcond.1, hcond.2] at hrec; exact hrec
      · rfl
    · rfl
  · intro h; exact False.elim (h hval.1)

/-- **Lemma 4.7 (`lem:cavity-increment-comparison`)**: the pushforward law `𝕄_n` of `(G', e)` is
supported on `A_{n-2}`, the reference measure satisfies `ℝ_{n-2}(A_{n-2}) ≥ 1 - K / n`, and
uniformly on `A_{n-2}`, `|𝕄_n(H, e) / ℝ_{n-2}(H, e) - 1| ≤ K / n`. -/
theorem cavity_increment_comparison {d : ℕ} (hd : 3 ≤ d) :
    ∃ K > 0, ∀ᶠ n in admissibleFilter d,
      ∀ (hn : 2 ≤ n),
        (∀ H (e : Fin d → Fin (n - 2) × Fin (n - 2)),
          ¬ IsCavityMarked H e → cavityCoupledPMF hn H e = 0) ∧
        (1 - K / (n : ℝ) ≤ ∑ H : SimpleGraph (Fin (n - 2)),
          ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e) ∧
        (∀ H e, IsCavityMarked H e →
          0 < cavityRefPMF d (n - 2) H e ∧
          |cavityCoupledPMF hn H e / cavityRefPMF d (n - 2) H e - 1| ≤ K / (n : ℝ)) := by
  classical
  let D : ℕ := 1 + d + d ^ 2 + d ^ 3
  let C1 : ℕ := d * (4 * d + d ^ 2)
  let K : ℝ := (8 * D + 4 * C1 : ℕ)
  have hK_pos : 0 < K := by dsimp [K, D, C1]; positivity
  refine ⟨K, hK_pos, ?_⟩
  have hne_sub : ∀ᶠ n in admissibleFilter d, (regGraphs d (n - 2)).Nonempty :=
    (tendsto_sub_two_admissibleFilter hd).eventually (eventually_regGraphs_nonempty hd)
  have hbig : ∀ᶠ n : ℕ in admissibleFilter d, max 4 (2 * (D + C1) + 4) ≤ n :=
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨max 4 (2 * (D + C1) + 4), fun _ h => h⟩)
  filter_upwards [eventually_regGraphs_nonempty hd, hne_sub, hbig] with n hne hne2 hn_big hn
  have hvp : ∀ G ∈ regGraphs d n, (validPerms hn G).Nonempty := fun G hG => by
    have hlb := (card_validPerms_bounds hn hG).1
    have hfact : n.factorial = n * (n - 1) * (n - 2).factorial := by
      have hn1 : n = (n - 1) + 1 := by omega
      have hn2 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [hn1, Nat.factorial_succ, hn2, Nat.factorial_succ]
      rw [← hn2, ← hn1]; ring
    have hpos : 0 < #(validPerms hn G) := by
      have h1 : n * D < n * (n - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have h2 : n * D * (n - 2).factorial < n.factorial := by
        rw [hfact]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.factorial_pos _)
      dsimp only [D] at h2; omega
    exact Finset.card_pos.mp hpos
  set δ1 : ℝ := (D : ℝ) / ((n - 1 : ℕ) : ℝ)
  set δ2 : ℝ := (C1 : ℝ) / ((n - 2 : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ1_le : δ1 ≤ 1 / 2 := by
    rw [div_le_iff₀ hn1_pos]; have : 2 * D ≤ n - 1 := by omega
    have hR : (2 : ℝ) * (D : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hδ2_le : δ2 ≤ 1 / 2 := by
    rw [div_le_iff₀ hn2_pos]; have : 2 * C1 ≤ n - 2 := by omega
    have hR : (2 : ℝ) * (C1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h1δ1_pos : 0 < 1 - δ1 := by linarith
  have h1δ2_pos : 0 < 1 - δ2 := by linarith
  have hδ1_bd : δ1 ≤ 2 * (D : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ hn1_pos hn_pos]
    have : n ≤ 2 * (n - 1) := by omega
    have hR : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    nlinarith
  have hδ2_bd : δ2 ≤ 2 * (C1 : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ hn2_pos hn_pos]
    have : n ≤ 2 * (n - 2) := by omega
    have hR : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast this
    nlinarith
  -- Step 1: Uniform bounds on `𝕄_n(H, e)` for `IsCavityMarked H e`.
  set cn : ℝ := 1 / ((#(regGraphs d n) : ℝ) * ((d.factorial : ℝ) ^ 2))
  have hcn_pos : 0 < cn := by
    have : 0 < #(regGraphs d n) := Finset.card_pos.mpr hne
    have : 0 < d.factorial := Nat.factorial_pos d
    positivity
  have hM_bounds : ∀ H (e : Fin d → Fin (n - 2) × Fin (n - 2)), IsCavityMarked H e →
      cn ≤ cavityCoupledPMF hn H e ∧ cavityCoupledPMF hn H e ≤ (1 - δ1)⁻¹ * cn := by
    intro H e hM
    rw [cavityCoupledPMF_eq_sum_perms hn hM]
    have hterm : ∀ τ : Equiv.Perm (Fin n),
        1 / (n.factorial : ℝ) ≤
          1 / (#(validPerms hn ((cavityInverse hn H e).comap τ.symm)) : ℝ) ∧
        1 / (#(validPerms hn ((cavityInverse hn H e).comap τ.symm)) : ℝ) ≤
          (1 - δ1)⁻¹ * (1 / (n.factorial : ℝ)) := by
      intro τ
      have hG := (cavityInverse_valid hn hM τ).1
      have hbd := card_validPerms_bounds hn hG
      have hvp_pos : (0 : ℝ) < (#(validPerms hn ((cavityInverse hn H e).comap τ.symm)) : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (hvp _ hG))
      have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      refine ⟨div_le_div_of_nonneg_left zero_le_one hvp_pos (Nat.cast_le.mpr hbd.2), ?_⟩
      have hfact : (n.factorial : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
        have hn1 : n = (n - 1) + 1 := by omega
        have hn2 : n - 1 = (n - 2) + 1 := by omega
        have hnat : n.factorial = n * (n - 1) * (n - 2).factorial := by
          conv_lhs => rw [hn1, Nat.factorial_succ, hn2, Nat.factorial_succ]
          rw [← hn2, ← hn1]; ring
        exact_mod_cast hnat
      have hlbR : (1 - δ1) * (n.factorial : ℝ) ≤
          (#(validPerms hn ((cavityInverse hn H e).comap τ.symm)) : ℝ) := by
        have hnat_le : n * D * (n - 2).factorial ≤ n.factorial := by
          have : n * D ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
          have hnat : n.factorial = n * (n - 1) * (n - 2).factorial := by
            have hn1 : n = (n - 1) + 1 := by omega
            have hn2 : n - 1 = (n - 2) + 1 := by omega
            conv_lhs => rw [hn1, Nat.factorial_succ, hn2, Nat.factorial_succ]
            rw [← hn2, ← hn1]; ring
          rw [hnat]; exact Nat.mul_le_mul_right _ this
        have hcast : (n.factorial : ℝ) - (n : ℝ) * (D : ℝ) * ((n - 2).factorial : ℝ) ≤
            (#(validPerms hn ((cavityInverse hn H e).comap τ.symm)) : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr hbd.1
          rwa [Nat.cast_sub hnat_le, Nat.cast_mul, Nat.cast_mul] at this
        have heq : (1 - δ1) * (n.factorial : ℝ) =
            (n.factorial : ℝ) - (n : ℝ) * (D : ℝ) * ((n - 2).factorial : ℝ) := by
          rw [hfact]; dsimp only [δ1]; field_simp [hn1_pos.ne']
        linarith
      rw [one_div, one_div, inv_le_iff_one_le_mul₀ hvp_pos]
      calc (1 : ℝ) = (1 - δ1)⁻¹ * (n.factorial : ℝ)⁻¹ * ((1 - δ1) * (n.factorial : ℝ)) := by
            field_simp [h1δ1_pos.ne', hnf_pos.ne']
        _ ≤ (1 - δ1)⁻¹ * (n.factorial : ℝ)⁻¹ *
              (#(validPerms hn ((cavityInverse hn H e).comap τ.symm)) : ℝ) :=
            mul_le_mul_of_nonneg_left hlbR (by positivity)
    have hsum_lo : (1 : ℝ) ≤ ∑ τ : Equiv.Perm (Fin n),
        1 / (#(validPerms hn ((cavityInverse hn H e).comap τ.symm)) : ℝ) := by
      calc (1 : ℝ) = ∑ _τ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
        _ ≤ _ := Finset.sum_le_sum fun τ _ => (hterm τ).1
    have hsum_hi : ∑ τ : Equiv.Perm (Fin n),
        1 / (#(validPerms hn ((cavityInverse hn H e).comap τ.symm)) : ℝ) ≤ (1 - δ1)⁻¹ := by
      calc _ ≤ ∑ _τ : Equiv.Perm (Fin n), (1 - δ1)⁻¹ * (1 / (n.factorial : ℝ)) :=
            Finset.sum_le_sum fun τ _ => (hterm τ).2
        _ = (1 - δ1)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, ← mul_assoc, mul_comm (n.factorial : ℝ), mul_assoc,
              mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_one]
    have hcn_eq : (1 / (#(regGraphs d n) : ℝ)) * (1 / ((d.factorial : ℝ) ^ 2)) = cn := by
      dsimp only [cn]; rw [one_div_mul_one_div]
    rw [hcn_eq]
    exact ⟨le_mul_of_one_le_right hcn_pos.le hsum_lo,
      (mul_le_mul_of_nonneg_left hsum_hi hcn_pos.le).trans_eq (mul_comm _ _)⟩
  -- Step 2: Mass of `A_{n-2}` under `ℝ_{n-2}`.
  have hRef_mass : 1 - δ2 ≤ ∑ H : SimpleGraph (Fin (n - 2)),
      ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e := by
    have hH_ge : ∀ H ∈ regGraphs d (n - 2),
        (1 - δ2) / (#(regGraphs d (n - 2)) : ℝ) ≤
          ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e := by
      intro H hH
      have hbd := card_cavityMarkedTuples_bounds (by omega : 1 ≤ d) hH
      have hsum_eq : ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e =
          (#(cavityMarkedTuples d H) : ℝ) /
            ((#(regGraphs d (n - 2)) : ℝ) * (((d * (n - 2) : ℕ) : ℝ) ^ d)) := by
        have hR : ∀ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e =
            1 / ((#(regGraphs d (n - 2)) : ℝ) * (((d : ℝ) * ((n - 2 : ℕ) : ℝ)) ^ d)) :=
          fun e he => by
            have hM : IsCavityMarked H e := (Finset.mem_filter.mp he).2
            rw [cavityRefPMF]; split_ifs with hcond
            · rfl
            · exact False.elim (hcond ⟨hH, hM.2.1⟩)
        rw [Finset.sum_congr rfl hR, Finset.sum_const, nsmul_eq_mul, mul_one_div, Nat.cast_mul]
      rw [hsum_eq]
      have hcard_ge : ((d * (n - 2) : ℕ) : ℝ) ^ d -
          (d ^ 2 * (4 * d + d ^ 2) : ℕ) * ((d * (n - 2) : ℕ) : ℝ) ^ (d - 1) ≤
          (#(cavityMarkedTuples d H) : ℝ) := by
        have hsd := Finset.card_sdiff_add_card_eq_card hbd.2.1
        have hle := hbd.2.2
        have hE : (d * (n - 2)) ^ d ≤ #(cavityMarkedTuples d H) +
            d ^ 2 * (4 * d + d ^ 2) * (d * (n - 2)) ^ (d - 1) := by
          rw [← hbd.1]; omega
        have hR : (((d * (n - 2)) ^ d : ℕ) : ℝ) ≤
            ((#(cavityMarkedTuples d H) +
              d ^ 2 * (4 * d + d ^ 2) * (d * (n - 2)) ^ (d - 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hE
        push_cast at hR ⊢; linarith
      have hdm_pos : (0 : ℝ) < ((d * (n - 2) : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; positivity
      have hG2_pos : (0 : ℝ) < (#(regGraphs d (n - 2)) : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hne2)
      rw [div_le_div_iff₀ hG2_pos (mul_pos hG2_pos (pow_pos hdm_pos d))]
      have hpow : ((d * (n - 2) : ℕ) : ℝ) ^ d =
          ((d * (n - 2) : ℕ) : ℝ) * ((d * (n - 2) : ℕ) : ℝ) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      have hsub_eq : (1 - δ2) * ((d * (n - 2) : ℕ) : ℝ) ^ d =
          ((d * (n - 2) : ℕ) : ℝ) ^ d -
            (d ^ 2 * (4 * d + d ^ 2) : ℕ) * ((d * (n - 2) : ℕ) : ℝ) ^ (d - 1) := by
        rw [hpow]; dsimp only [δ2, C1]; push_cast
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        field_simp [hn2_pos.ne', hd0]
      nlinarith
    calc 1 - δ2 = ∑ _H ∈ regGraphs d (n - 2), (1 - δ2) / (#(regGraphs d (n - 2)) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _
            (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne2).ne')]
      _ ≤ ∑ H ∈ regGraphs d (n - 2),
            ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e := Finset.sum_le_sum hH_ge
      _ ≤ ∑ H : SimpleGraph (Fin (n - 2)),
            ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun H _ _ =>
            Finset.sum_nonneg fun e _ => cavityRefPMF_nonneg _ _ H e
  -- Step 3: Deduce `|A_{n-2}| * cn ∈ [1 - δ1, 1]` and uniform RN ratio on `A_{n-2}`.
  set A_card : ℝ := ∑ H : SimpleGraph (Fin (n - 2)), (#(cavityMarkedTuples d H) : ℝ)
  have hsum_M : ∑ H : SimpleGraph (Fin (n - 2)),
      ∑ e ∈ cavityMarkedTuples d H, cavityCoupledPMF hn H e = 1 := by
    rw [← sum_cavityCoupledPMF hn hne hvp]
    refine Finset.sum_congr rfl fun H _ => ?_
    exact Finset.sum_subset (Finset.subset_univ _) fun e _ he =>
      cavityCoupledPMF_eq_zero_of_not_marked hn fun hM =>
        he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)
  have hAcn_hi : A_card * cn ≤ 1 := by
    rw [← hsum_M, Finset.sum_mul]
    refine Finset.sum_le_sum fun H _ => ?_
    calc (#(cavityMarkedTuples d H) : ℝ) * cn = ∑ _e ∈ cavityMarkedTuples d H, cn := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ cavityMarkedTuples d H, cavityCoupledPMF hn H e :=
          Finset.sum_le_sum fun e he => (hM_bounds H e (Finset.mem_filter.mp he).2).1
  have hAcn_lo : 1 - δ1 ≤ A_card * cn := by
    have h1 : 1 ≤ (1 - δ1)⁻¹ * (A_card * cn) := by
      conv_lhs => rw [← hsum_M]
      rw [← mul_assoc, mul_comm _ A_card, mul_assoc, Finset.sum_mul]
      refine Finset.sum_le_sum fun H _ => ?_
      calc ∑ e ∈ cavityMarkedTuples d H, cavityCoupledPMF hn H e
          ≤ ∑ _e ∈ cavityMarkedTuples d H, (1 - δ1)⁻¹ * cn :=
            Finset.sum_le_sum fun e he => (hM_bounds H e (Finset.mem_filter.mp he).2).2
        _ = (#(cavityMarkedTuples d H) : ℝ) * ((1 - δ1)⁻¹ * cn) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left h1 h1δ1_pos.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ h1δ1_pos.ne', one_mul] at this
  set rn : ℝ := 1 / ((#(regGraphs d (n - 2)) : ℝ) * (((d : ℝ) * ((n - 2 : ℕ) : ℝ)) ^ d))
  have hrn_pos : 0 < rn := by
    have : 0 < #(regGraphs d (n - 2)) := Finset.card_pos.mpr hne2
    positivity
  have hRef_eq : ∑ H : SimpleGraph (Fin (n - 2)),
      ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e = A_card * rn := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun H _ => ?_
    have hR : ∀ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e = rn := fun e he => by
      have hM : IsCavityMarked H e := (Finset.mem_filter.mp he).2
      rw [cavityRefPMF]; split_ifs with hcond
      · rfl
      · exact False.elim (hcond ⟨mem_regGraphs.mpr hM.1, hM.2.1⟩)
    rw [Finset.sum_congr rfl hR, Finset.sum_const, nsmul_eq_mul]
  have hRef_le_one : A_card * rn ≤ 1 := by
    rw [← hRef_eq]
    have htot := cavityRefExpect_graph_only (by omega : 1 ≤ d) (by omega : 1 ≤ n - 2) hne2
      (fun _ => (1 : ℝ))
    simp only [cavityRefExpect, mul_one, integral_rrgMeasure_eq_avg hne2, Finset.sum_const,
      nsmul_eq_mul] at htot
    rw [one_div_mul_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne2).ne')] at htot
    rw [← htot]
    exact Finset.sum_le_sum fun H _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun e _ _ => cavityRefPMF_nonneg _ _ H e
  have hA_pos : 0 < A_card := by
    by_contra hle; push Not at hle; nlinarith [hAcn_lo, hcn_pos]
  refine ⟨fun H e hnot => cavityCoupledPMF_eq_zero_of_not_marked hn hnot,
    (by have : δ2 ≤ K / (n : ℝ) := by
          refine hδ2_bd.trans (div_le_div_of_nonneg_right ?_ hn_pos.le)
          dsimp [K]; push_cast; linarith
        linarith : 1 - K / (n : ℝ) ≤ 1 - δ2).trans hRef_mass,
    fun H e hM => ?_⟩
  have hR_eq : cavityRefPMF d (n - 2) H e = rn := by
    rw [cavityRefPMF]; split_ifs with hcond
    · rfl
    · exact False.elim (hcond ⟨mem_regGraphs.mpr hM.1, hM.2.1⟩)
  refine ⟨hR_eq.symm ▸ hrn_pos, ?_⟩
  rw [hR_eq, abs_le]
  have hMb := hM_bounds H e hM
  have hcn_rn_lo : 1 - δ1 ≤ cn / rn := by
    rw [le_div_iff₀ hrn_pos]
    have h1 := mul_le_mul_of_nonneg_left hRef_le_one h1δ1_pos.le
    have h2 : (1 - δ1) * (A_card * rn) ≤ A_card * cn := by linarith
    have h3 : A_card * ((1 - δ1) * rn) ≤ A_card * cn := by linarith
    exact le_of_mul_le_mul_left h3 hA_pos
  have hcn_rn_hi : cn / rn ≤ (1 - δ2)⁻¹ := by
    rw [div_le_iff₀ hrn_pos]
    have h1 : A_card * cn ≤ (1 - δ2)⁻¹ * (A_card * rn) := by
      have := mul_le_mul_of_nonneg_left (hRef_eq ▸ hRef_mass) (inv_nonneg.mpr h1δ2_pos.le)
      rw [inv_mul_cancel₀ h1δ2_pos.ne'] at this; linarith
    have h2 : A_card * cn ≤ A_card * ((1 - δ2)⁻¹ * rn) := by linarith
    exact le_of_mul_le_mul_left h2 hA_pos
  constructor
  · have hlo : 1 - δ1 ≤ cavityCoupledPMF hn H e / rn :=
      hcn_rn_lo.trans (div_le_div_of_nonneg_right hMb.1 hrn_pos.le)
    have hδK : δ1 ≤ K / (n : ℝ) := hδ1_bd.trans (div_le_div_of_nonneg_right
      (by dsimp [K]; push_cast; linarith) hn_pos.le)
    linarith
  · have hhi : cavityCoupledPMF hn H e / rn ≤ (1 - δ1)⁻¹ * (1 - δ2)⁻¹ := by
      calc cavityCoupledPMF hn H e / rn
          ≤ ((1 - δ1)⁻¹ * cn) / rn := div_le_div_of_nonneg_right hMb.2 hrn_pos.le
        _ = (1 - δ1)⁻¹ * (cn / rn) := mul_div_assoc _ _ _
        _ ≤ (1 - δ1)⁻¹ * (1 - δ2)⁻¹ := mul_le_mul_of_nonneg_left hcn_rn_hi (by positivity)
    have hinv1 : (1 - δ1)⁻¹ ≤ 1 + 2 * δ1 := by
      rw [inv_le_iff_one_le_mul₀' h1δ1_pos]; nlinarith
    have hinv2 : (1 - δ2)⁻¹ ≤ 1 + 2 * δ2 := by
      rw [inv_le_iff_one_le_mul₀' h1δ2_pos]; nlinarith
    have hprod : (1 - δ1)⁻¹ * (1 - δ2)⁻¹ ≤ 1 + 4 * δ1 + 2 * δ2 := by
      have hmul := mul_le_mul hinv1 hinv2 (by positivity) (by positivity)
      have hδ1_nn : 0 ≤ δ1 := by positivity
      nlinarith
    have hK_eq : 4 * (2 * (D : ℝ) / (n : ℝ)) + 2 * (2 * (C1 : ℝ) / (n : ℝ)) = K / (n : ℝ) := by
      dsimp [K]; push_cast; ring
    linarith

/-- Bounded change-of-measure corollary of Lemma 4.7: expectations of functions `Ψ(G', e)` bounded
by `M` under `𝕄_n` and `ℝ_{n-2}` differ by at most `2 K M / n`. -/
theorem cavity_expect_diff_le {d n : ℕ} (hn : 2 ≤ n) (K M : ℝ) (hM : 0 ≤ M)
    (hK_supp : ∀ H (e : Fin d → Fin (n - 2) × Fin (n - 2)),
      ¬ IsCavityMarked H e → cavityCoupledPMF hn H e = 0)
    (hK_mass : 1 - K / (n : ℝ) ≤ ∑ H : SimpleGraph (Fin (n - 2)),
      ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e)
    (hK_rn : ∀ H e, IsCavityMarked H e →
      0 < cavityRefPMF d (n - 2) H e ∧
      |cavityCoupledPMF hn H e / cavityRefPMF d (n - 2) H e - 1| ≤ K / (n : ℝ))
    (hd : 1 ≤ d) (hn3 : 3 ≤ n) (hne2 : (regGraphs d (n - 2)).Nonempty)
    {Ψ : SimpleGraph (Fin (n - 2)) → (Fin d → Fin (n - 2) × Fin (n - 2)) → ℝ}
    (hΨ : ∀ H e, |Ψ H e| ≤ M) :
    |cavityCoupledExpect hn (fun G τ B C => Ψ (cavityGraph G τ B C) (fun i => (B i, C i))) -
        cavityRefExpect d (n - 2) Ψ| ≤ 2 * K * M / (n : ℝ) := by
  classical
  rw [cavity_expect_pushforward hn Ψ, cavityRefExpect, ← Finset.sum_sub_distrib]
  have htot : ∑ H : SimpleGraph (Fin (n - 2)), ∑ e : Fin d → Fin (n - 2) × Fin (n - 2),
      cavityRefPMF d (n - 2) H e = 1 := by
    have h := cavityRefExpect_graph_only hd (by omega : 1 ≤ n - 2) hne2 (fun _ => (1 : ℝ))
    simp only [cavityRefExpect, mul_one, integral_rrgMeasure_eq_avg hne2, Finset.sum_const,
      nsmul_eq_mul] at h
    rwa [one_div_mul_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne2).ne')] at h
  have hdiff : ∀ H : SimpleGraph (Fin (n - 2)),
      |∑ e : Fin d → Fin (n - 2) × Fin (n - 2),
          (cavityCoupledPMF hn H e * Ψ H e - cavityRefPMF d (n - 2) H e * Ψ H e)| ≤
        M * ((K / (n : ℝ)) * ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e +
          ∑ e ∈ (Finset.univ \ cavityMarkedTuples d H), cavityRefPMF d (n - 2) H e) := by
    intro H
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ e ∈ cavityMarkedTuples d H,
        |cavityCoupledPMF hn H e * Ψ H e - cavityRefPMF d (n - 2) H e * Ψ H e| ≤
        ∑ e ∈ cavityMarkedTuples d H,
          M * ((K / (n : ℝ)) * cavityRefPMF d (n - 2) H e) := by
      refine Finset.sum_le_sum fun e he => ?_
      have hM' : IsCavityMarked H e := (Finset.mem_filter.mp he).2
      rcases hK_rn H e hM' with ⟨hRpos, hrn⟩
      have heq : cavityCoupledPMF hn H e * Ψ H e - cavityRefPMF d (n - 2) H e * Ψ H e =
          (cavityCoupledPMF hn H e / cavityRefPMF d (n - 2) H e - 1) *
            cavityRefPMF d (n - 2) H e * Ψ H e := by field_simp [hRpos.ne']
      rw [heq, abs_mul, abs_mul, abs_of_pos hRpos]
      calc |cavityCoupledPMF hn H e / cavityRefPMF d (n - 2) H e - 1| *
            cavityRefPMF d (n - 2) H e * |Ψ H e|
          ≤ (K / (n : ℝ)) * cavityRefPMF d (n - 2) H e * M :=
            mul_le_mul (mul_le_mul_of_nonneg_right hrn hRpos.le) (hΨ H e) (abs_nonneg _)
              (mul_nonneg (le_trans (abs_nonneg _) hrn) hRpos.le)
        _ = M * ((K / (n : ℝ)) * cavityRefPMF d (n - 2) H e) := by ring
    have h2 : ∑ e ∈ Finset.univ \ cavityMarkedTuples d H,
        |cavityCoupledPMF hn H e * Ψ H e - cavityRefPMF d (n - 2) H e * Ψ H e| ≤
        ∑ e ∈ Finset.univ \ cavityMarkedTuples d H, M * cavityRefPMF d (n - 2) H e := by
      refine Finset.sum_le_sum fun e he => ?_
      have hnot : ¬ IsCavityMarked H e := fun hM' =>
        (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)
      rw [hK_supp H e hnot, zero_mul, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (cavityRefPMF_nonneg _ _ H e), mul_comm]
      exact mul_le_mul_of_nonneg_right (hΨ H e) (cavityRefPMF_nonneg _ _ H e)
    rw [← Finset.sum_sdiff (Finset.subset_univ (cavityMarkedTuples d H))]
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
    rw [← Finset.mul_sum] at h2
    linarith
  have hcomp_mass : ∑ H : SimpleGraph (Fin (n - 2)),
      ∑ e ∈ Finset.univ \ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e ≤ K / (n : ℝ) := by
    have hsplit : ∀ H : SimpleGraph (Fin (n - 2)),
        (∑ e ∈ Finset.univ \ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e) +
          ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e =
        ∑ e : Fin d → Fin (n - 2) × Fin (n - 2), cavityRefPMF d (n - 2) H e := fun H =>
      Finset.sum_sdiff (Finset.subset_univ _)
    have hsum := Finset.sum_congr rfl fun H (_ : H ∈ Finset.univ) => hsplit H
    rw [Finset.sum_add_distrib, htot] at hsum; linarith
  have hA_le_one : ∑ H : SimpleGraph (Fin (n - 2)),
      ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e ≤ 1 := by
    rw [← htot]
    exact Finset.sum_le_sum fun H _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun e _ _ => cavityRefPMF_nonneg _ _ H e
  calc |∑ H, (∑ e, cavityCoupledPMF hn H e * Ψ H e - ∑ e, cavityRefPMF d (n - 2) H e * Ψ H e)|
      ≤ ∑ H, |∑ e, (cavityCoupledPMF hn H e * Ψ H e - cavityRefPMF d (n - 2) H e * Ψ H e)| := by
        simp_rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ H, M * ((K / (n : ℝ)) * ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e +
          ∑ e ∈ Finset.univ \ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e) :=
        Finset.sum_le_sum fun H _ => hdiff H
    _ = M * ((K / (n : ℝ)) * (∑ H, ∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e) +
          ∑ H, ∑ e ∈ Finset.univ \ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ M * ((K / (n : ℝ)) * 1 + K / (n : ℝ)) := by
        have hKn_nn : 0 ≤ K / (n : ℝ) := by
          have : 0 ≤ ∑ H : SimpleGraph (Fin (n - 2)),
              ∑ e ∈ Finset.univ \ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e :=
            Finset.sum_nonneg fun H _ => Finset.sum_nonneg fun e _ => cavityRefPMF_nonneg _ _ H e
          linarith
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hA_le_one hKn_nn) hcomp_mass) hM
    _ = 2 * K * M / (n : ℝ) := by ring

/-- Nonnegative upper change-of-measure bound from Lemma 4.7. -/
theorem cavity_expect_le_ref {d n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 0 ≤ K)
    (hK_supp : ∀ H (e : Fin d → Fin (n - 2) × Fin (n - 2)),
      ¬ IsCavityMarked H e → cavityCoupledPMF hn H e = 0)
    (hK_rn : ∀ H e, IsCavityMarked H e →
      0 < cavityRefPMF d (n - 2) H e ∧
      |cavityCoupledPMF hn H e / cavityRefPMF d (n - 2) H e - 1| ≤ K / (n : ℝ))
    {Ψ : SimpleGraph (Fin (n - 2)) → (Fin d → Fin (n - 2) × Fin (n - 2)) → ℝ}
    (hΨ : ∀ H e, 0 ≤ Ψ H e) :
    cavityCoupledExpect hn (fun G τ B C => Ψ (cavityGraph G τ B C) (fun i => (B i, C i))) ≤
      (1 + K / (n : ℝ)) * cavityRefExpect d (n - 2) Ψ := by
  classical
  rw [cavity_expect_pushforward hn Ψ, cavityRefExpect, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hM : IsCavityMarked H e
  · rcases hK_rn H e hM with ⟨hRpos, hrn⟩
    have hle : cavityCoupledPMF hn H e ≤ (1 + K / (n : ℝ)) * cavityRefPMF d (n - 2) H e := by
      have := (abs_le.mp hrn).2
      have h1 := mul_le_mul_of_nonneg_right (by linarith :
        cavityCoupledPMF hn H e / cavityRefPMF d (n - 2) H e ≤ 1 + K / (n : ℝ)) hRpos.le
      rwa [div_mul_cancel₀ _ hRpos.ne'] at h1
    calc cavityCoupledPMF hn H e * Ψ H e
        ≤ ((1 + K / (n : ℝ)) * cavityRefPMF d (n - 2) H e) * Ψ H e :=
          mul_le_mul_of_nonneg_right hle (hΨ H e)
      _ = (1 + K / (n : ℝ)) * (cavityRefPMF d (n - 2) H e * Ψ H e) := by ring
  · rw [hK_supp H e hM, zero_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (cavityRefPMF_nonneg _ _ H e) (hΨ H e))

/-- Marginal Radon–Nikodym bound: the marginal law `𝕄_n^\star` of `G'` satisfies
`|𝕄_n^\star(H) / 𝒢_{n-2,d}(H) - 1| ≤ K / n` uniformly for every `H ∈ 𝒢_{n-2,d}`. -/
theorem cavity_marginal_rn_bound {d : ℕ} (hd : 3 ≤ d) :
    ∃ K > 0, ∀ᶠ n in admissibleFilter d,
      ∀ (hn : 2 ≤ n),
        (regGraphs d n).Nonempty ∧ (regGraphs d (n - 2)).Nonempty ∧
        (∀ G ∈ regGraphs d n, (validPerms hn G).Nonempty) ∧
        (∀ H, H ∉ regGraphs d (n - 2) → cavityMarginalPMF (d := d) hn H = 0) ∧
        (∀ H ∈ regGraphs d (n - 2),
          |cavityMarginalPMF (d := d) hn H * (#(regGraphs d (n - 2)) : ℝ) - 1| ≤ K / (n : ℝ)) := by
  classical
  obtain ⟨K0, hK0_pos, hcomp⟩ := cavity_increment_comparison hd
  let C1 : ℕ := d * (4 * d + d ^ 2)
  refine ⟨K0 + 2 * (C1 : ℝ), by positivity, ?_⟩
  have hne_sub : ∀ᶠ n in admissibleFilter d, (regGraphs d (n - 2)).Nonempty :=
    (tendsto_sub_two_admissibleFilter hd).eventually (eventually_regGraphs_nonempty hd)
  let D : ℕ := 1 + d + d ^ 2 + d ^ 3
  have hbig : ∀ᶠ n : ℕ in admissibleFilter d, max 4 (2 * (D + C1) + 4) ≤ n :=
    (inf_le_left : admissibleFilter d ≤ Filter.atTop)
      (Filter.eventually_atTop.mpr ⟨max 4 (2 * (D + C1) + 4), fun _ h => h⟩)
  filter_upwards [hcomp, eventually_regGraphs_nonempty hd, hne_sub, hbig]
    with n hcomp_n hne hne2 hn_big hn
  rcases hcomp_n hn with ⟨hsupp, _, hrn⟩
  have hvp : ∀ G ∈ regGraphs d n, (validPerms hn G).Nonempty := fun G hG => by
    have hlb := (card_validPerms_bounds hn hG).1
    have hfact : n.factorial = n * (n - 1) * (n - 2).factorial := by
      have hn1 : n = (n - 1) + 1 := by omega
      have hn2 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [hn1, Nat.factorial_succ, hn2, Nat.factorial_succ]
      rw [← hn2, ← hn1]; ring
    have hpos : 0 < #(validPerms hn G) := by
      have h1 : n * D < n * (n - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have h2 : n * D * (n - 2).factorial < n.factorial := by
        rw [hfact]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.factorial_pos _)
      dsimp only [D] at h2; omega
    exact Finset.card_pos.mp hpos
  refine ⟨hne, hne2, hvp, fun H hH => ?_, fun H hH => ?_⟩
  · exact Finset.sum_eq_zero fun e _ =>
      hsupp H e fun hM => hH (mem_regGraphs.mpr hM.1)
  · have hM_sum : cavityMarginalPMF (d := d) hn H =
        ∑ e ∈ cavityMarkedTuples d H, cavityCoupledPMF hn H e := by
      rw [cavityMarginalPMF]
      exact (Finset.sum_subset (Finset.subset_univ _) fun e _ he =>
        hsupp H e fun hM => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)).symm
    have hG2_pos : (0 : ℝ) < (#(regGraphs d (n - 2)) : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne2)
    have hdm_pos : (0 : ℝ) < ((d * (n - 2) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hR_val : ∀ e ∈ cavityMarkedTuples d H,
        cavityRefPMF d (n - 2) H e =
          1 / ((#(regGraphs d (n - 2)) : ℝ) * (((d * (n - 2) : ℕ) : ℝ) ^ d)) := fun e he => by
      have hM : IsCavityMarked H e := (Finset.mem_filter.mp he).2
      rw [cavityRefPMF]; split_ifs with hcond
      · rw [Nat.cast_mul]
      · exact False.elim (hcond ⟨hH, hM.2.1⟩)
    have hlo_e : ∀ e ∈ cavityMarkedTuples d H,
        (1 - K0 / (n : ℝ)) * cavityRefPMF d (n - 2) H e ≤ cavityCoupledPMF hn H e := fun e he => by
      rcases hrn H e (Finset.mem_filter.mp he).2 with ⟨hRpos, habs⟩
      have := (abs_le.mp habs).1
      have h1 := mul_le_mul_of_nonneg_right (by linarith :
        1 - K0 / (n : ℝ) ≤ cavityCoupledPMF hn H e / cavityRefPMF d (n - 2) H e) hRpos.le
      rwa [div_mul_cancel₀ _ hRpos.ne'] at h1
    have hhi_e : ∀ e ∈ cavityMarkedTuples d H,
        cavityCoupledPMF hn H e ≤ (1 + K0 / (n : ℝ)) * cavityRefPMF d (n - 2) H e := fun e he => by
      rcases hrn H e (Finset.mem_filter.mp he).2 with ⟨hRpos, habs⟩
      have := (abs_le.mp habs).2
      have h1 := mul_le_mul_of_nonneg_right (by linarith :
        cavityCoupledPMF hn H e / cavityRefPMF d (n - 2) H e ≤ 1 + K0 / (n : ℝ)) hRpos.le
      rwa [div_mul_cancel₀ _ hRpos.ne'] at h1
    have hfrac_hi : (#(cavityMarkedTuples d H) : ℝ) / (((d * (n - 2) : ℕ) : ℝ) ^ d) ≤ 1 := by
      have hbd := card_cavityMarkedTuples_bounds (by omega : 1 ≤ d) hH
      rw [div_le_one (pow_pos hdm_pos d)]
      have hle := (Finset.card_le_card hbd.2.1).trans_eq hbd.1
      exact_mod_cast hle
    have hfrac_lo : 1 - 2 * (C1 : ℝ) / (n : ℝ) ≤
        (#(cavityMarkedTuples d H) : ℝ) / (((d * (n - 2) : ℕ) : ℝ) ^ d) := by
      have hbd := card_cavityMarkedTuples_bounds (by omega : 1 ≤ d) hH
      have hsd := Finset.card_sdiff_add_card_eq_card hbd.2.1
      have hE : (d * (n - 2)) ^ d ≤ #(cavityMarkedTuples d H) +
          d ^ 2 * (4 * d + d ^ 2) * (d * (n - 2)) ^ (d - 1) := by
        rw [← hbd.1]; omega
      have hR : (((d * (n - 2)) ^ d : ℕ) : ℝ) ≤
          ((#(cavityMarkedTuples d H) +
            d ^ 2 * (4 * d + d ^ 2) * (d * (n - 2)) ^ (d - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hE
      push_cast at hR
      have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hpow : ((d * (n - 2) : ℕ) : ℝ) ^ d =
          ((d * (n - 2) : ℕ) : ℝ) * ((d * (n - 2) : ℕ) : ℝ) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      have hC1_le : (C1 : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ 2 * (C1 : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hn2_pos hn_pos]
        have : n ≤ 2 * (n - 2) := by omega
        have hRn : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast this
        nlinarith
      rw [le_div_iff₀ (pow_pos hdm_pos d)]
      have hsub_eq : (1 - (C1 : ℝ) / ((n - 2 : ℕ) : ℝ)) * ((d * (n - 2) : ℕ) : ℝ) ^ d =
          ((d * (n - 2) : ℕ) : ℝ) ^ d -
            (d : ℝ) ^ 2 * (4 * (d : ℝ) + (d : ℝ) ^ 2) * ((d * (n - 2) : ℕ) : ℝ) ^ (d - 1) := by
        rw [hpow]; dsimp only [C1]; push_cast
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        field_simp [hn2_pos.ne', hd0]
      have hmul_le := mul_le_mul_of_nonneg_right (by linarith :
        1 - 2 * (C1 : ℝ) / (n : ℝ) ≤ 1 - (C1 : ℝ) / ((n - 2 : ℕ) : ℝ)) (pow_pos hdm_pos d).le
      push_cast at hsub_eq hmul_le ⊢
      linarith
    have hsumR_eq : (∑ e ∈ cavityMarkedTuples d H, cavityRefPMF d (n - 2) H e) *
        (#(regGraphs d (n - 2)) : ℝ) =
        (#(cavityMarkedTuples d H) : ℝ) / (((d * (n - 2) : ℕ) : ℝ) ^ d) := by
      rw [Finset.sum_congr rfl hR_val, Finset.sum_const, nsmul_eq_mul]
      field_simp [hG2_pos.ne', (pow_pos hdm_pos d).ne']
    rw [hM_sum, abs_le]
    have hadd_div : (K0 + 2 * (C1 : ℝ)) / (n : ℝ) = K0 / (n : ℝ) + 2 * (C1 : ℝ) / (n : ℝ) := by
      ring
    constructor
    · by_cases hpos : 0 ≤ 1 - K0 / (n : ℝ)
      · have h1 : (1 - K0 / (n : ℝ)) *
            ((#(cavityMarkedTuples d H) : ℝ) / (((d * (n - 2) : ℕ) : ℝ) ^ d)) ≤
            (∑ e ∈ cavityMarkedTuples d H, cavityCoupledPMF hn H e) *
              (#(regGraphs d (n - 2)) : ℝ) := by
          rw [← hsumR_eq, ← mul_assoc, Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum hlo_e) hG2_pos.le
        have h2 : 1 - (K0 + 2 * (C1 : ℝ)) / (n : ℝ) ≤
            (1 - K0 / (n : ℝ)) * (1 - 2 * (C1 : ℝ) / (n : ℝ)) := by
          have : 0 ≤ (K0 / (n : ℝ)) * (2 * (C1 : ℝ) / (n : ℝ)) := by positivity
          linarith [show (1 - K0 / (n : ℝ)) * (1 - 2 * (C1 : ℝ) / (n : ℝ)) =
            1 - (K0 + 2 * (C1 : ℝ)) / (n : ℝ) + (K0 / (n : ℝ)) * (2 * (C1 : ℝ) / (n : ℝ)) by ring]
        have h3 := mul_le_mul_of_nonneg_left hfrac_lo hpos
        linarith
      · have hnn : 0 ≤ (∑ e ∈ cavityMarkedTuples d H, cavityCoupledPMF hn H e) *
            (#(regGraphs d (n - 2)) : ℝ) :=
          mul_nonneg (Finset.sum_nonneg fun e _ => cavityCoupledPMF_nonneg hn H e) hG2_pos.le
        have hC1_nn : 0 ≤ 2 * (C1 : ℝ) / (n : ℝ) := by positivity
        linarith
    · have h1 : (∑ e ∈ cavityMarkedTuples d H, cavityCoupledPMF hn H e) *
            (#(regGraphs d (n - 2)) : ℝ) ≤
          (1 + K0 / (n : ℝ)) *
            ((#(cavityMarkedTuples d H) : ℝ) / (((d * (n - 2) : ℕ) : ℝ) ^ d)) := by
        rw [← hsumR_eq, ← mul_assoc, Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum hhi_e) hG2_pos.le
      have h2 : (1 + K0 / (n : ℝ)) *
            ((#(cavityMarkedTuples d H) : ℝ) / (((d * (n - 2) : ℕ) : ℝ) ^ d)) ≤
          1 + K0 / (n : ℝ) := by
        have : 0 ≤ 1 + K0 / (n : ℝ) := by positivity
        simpa using mul_le_mul_of_nonneg_left hfrac_hi this
      have hC1_nn : 0 ≤ 2 * (C1 : ℝ) / (n : ℝ) := by positivity
      linarith

/-- **Eq. (14) (`eq:diff-energy`)**: the free-energy increment `F̄_n - F̄_{n-2}` equals
`𝔼_{𝕄_n}[log Z_G - log Z_{G'}]` up to `O(n^{-1/2})`. -/
theorem cavity_free_energy_diff_coupling {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∀ᶠ n in admissibleFilter d,
      ∀ (hn : 2 ≤ n),
        |(∫ G, Real.log (hcZ G lam) ∂rrgMeasure d n -
            ∫ H, Real.log (hcZ H lam) ∂rrgMeasure d (n - 2)) -
          cavityCoupledExpect (d := d) hn (fun G τ B C =>
            Real.log (hcZ G lam) - Real.log (hcZ (cavityGraph G τ B C) lam))| ≤
          C / Real.sqrt (n : ℝ) := by
  classical
  obtain ⟨C_var, hCvar_pos, hvar_ev⟩ := var_log_hcZ_le hd hlam
  obtain ⟨K, hK_pos, hmrn_ev⟩ := cavity_marginal_rn_bound hd
  have hvar_sub : ∀ᶠ n in admissibleFilter d,
      ∫ H, (Real.log (hcZ H lam) - ∫ H', Real.log (hcZ H' lam) ∂rrgMeasure d (n - 2)) ^ 2
        ∂rrgMeasure d (n - 2) ≤ C_var * ((n - 2 : ℕ) : ℝ) :=
    (tendsto_sub_two_admissibleFilter hd).eventually hvar_ev
  refine ⟨K * Real.sqrt C_var, by positivity, ?_⟩
  filter_upwards [hvar_sub, hmrn_ev] with n hvar hmrn hn
  rcases hmrn hn with ⟨hne, hne2, hvp, hsupp, hrn⟩
  set μ2 : ℝ := ∫ H, Real.log (hcZ H lam) ∂rrgMeasure d (n - 2)
  set mPMF : SimpleGraph (Fin (n - 2)) → ℝ := cavityMarginalPMF (d := d) hn
  have hpush : cavityCoupledExpect (d := d) hn
      (fun G τ B C => Real.log (hcZ (cavityGraph G τ B C) lam)) =
      ∑ H ∈ regGraphs d (n - 2), mPMF H * Real.log (hcZ H lam) := by
    rw [cavity_expect_pushforward (d := d) hn (fun H _ => Real.log (hcZ H lam))]
    have h1 : ∀ H, ∑ e : Fin d → Fin (n - 2) × Fin (n - 2),
        cavityCoupledPMF hn H e * Real.log (hcZ H lam) = mPMF H * Real.log (hcZ H lam) :=
      fun H => by rw [← Finset.sum_mul]; rfl
    simp_rw [h1]
    exact (Finset.sum_subset (Finset.subset_univ _) fun H _ hH => by
      rw [hsupp H hH, zero_mul]).symm
  have hsum_M1 : ∑ H ∈ regGraphs d (n - 2), mPMF H = 1 := by
    rw [← sum_cavityCoupledPMF (d := d) hn hne hvp]
    have h1 : ∀ H, ∑ e : Fin d → Fin (n - 2) × Fin (n - 2), cavityCoupledPMF hn H e = mPMF H :=
      fun _ => rfl
    simp_rw [h1]
    exact Finset.sum_subset (Finset.subset_univ _) fun H _ hH => hsupp H hH
  have hG2_pos : (0 : ℝ) < (#(regGraphs d (n - 2)) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne2)
  have hdiff_eq : (∫ G, Real.log (hcZ G lam) ∂rrgMeasure d n - μ2) -
      cavityCoupledExpect (d := d) hn (fun G τ B C =>
        Real.log (hcZ G lam) - Real.log (hcZ (cavityGraph G τ B C) lam)) =
      (1 / (#(regGraphs d (n - 2)) : ℝ)) * ∑ H ∈ regGraphs d (n - 2),
        (mPMF H * (#(regGraphs d (n - 2)) : ℝ) - 1) * (Real.log (hcZ H lam) - μ2) := by
    rw [cavityCoupledExpect_sub, cavityCoupledExpect_graph_only hn hne hvp, hpush]
    have hμ2_avg : μ2 = (1 / (#(regGraphs d (n - 2)) : ℝ)) *
        ∑ H ∈ regGraphs d (n - 2), Real.log (hcZ H lam) := integral_rrgMeasure_eq_avg hne2 _
    have hsub_const : ∑ H ∈ regGraphs d (n - 2),
        (mPMF H * (#(regGraphs d (n - 2)) : ℝ) - 1) * μ2 = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_M1, one_mul,
        Finset.sum_const, nsmul_eq_mul, mul_one, sub_self, zero_mul]
    have hexpand : ∑ H ∈ regGraphs d (n - 2),
        (mPMF H * (#(regGraphs d (n - 2)) : ℝ) - 1) * (Real.log (hcZ H lam) - μ2) =
        (#(regGraphs d (n - 2)) : ℝ) *
          (∑ H ∈ regGraphs d (n - 2), mPMF H * Real.log (hcZ H lam)) -
        ∑ H ∈ regGraphs d (n - 2), Real.log (hcZ H lam) := by
      calc _ = (∑ H ∈ regGraphs d (n - 2),
              (mPMF H * (#(regGraphs d (n - 2)) : ℝ) - 1) * Real.log (hcZ H lam)) -
            ∑ H ∈ regGraphs d (n - 2),
              (mPMF H * (#(regGraphs d (n - 2)) : ℝ) - 1) * μ2 := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ H ∈ regGraphs d (n - 2),
              (mPMF H * (#(regGraphs d (n - 2)) : ℝ)) * Real.log (hcZ H lam)) -
            ∑ H ∈ regGraphs d (n - 2), Real.log (hcZ H lam) := by
            rw [hsub_const, sub_zero, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hexpand, mul_sub, ← mul_assoc, one_div_mul_cancel hG2_pos.ne', one_mul, ← hμ2_avg]; ring
  rw [hdiff_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (regGraphs d (n - 2))
    (fun H => |mPMF H * (#(regGraphs d (n - 2)) : ℝ) - 1|)
    (fun H => |Real.log (hcZ H lam) - μ2|)
  have h1 : ∑ H ∈ regGraphs d (n - 2), |mPMF H * (#(regGraphs d (n - 2)) : ℝ) - 1| ^ 2 ≤
      (#(regGraphs d (n - 2)) : ℝ) * (K / (n : ℝ)) ^ 2 := by
    calc _ ≤ ∑ _H ∈ regGraphs d (n - 2), (K / (n : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun H hH => pow_le_pow_left₀ (abs_nonneg _) (hrn H hH) 2
      _ = (#(regGraphs d (n - 2)) : ℝ) * (K / (n : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ H ∈ regGraphs d (n - 2), |Real.log (hcZ H lam) - μ2| ^ 2 ≤
      (#(regGraphs d (n - 2)) : ℝ) * (C_var * (n : ℝ)) := by
    rw [integral_rrgMeasure_eq_avg hne2] at hvar
    have hvar' : ∑ H ∈ regGraphs d (n - 2), (Real.log (hcZ H lam) - μ2) ^ 2 ≤
        (#(regGraphs d (n - 2)) : ℝ) * (C_var * ((n - 2 : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hvar hG2_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hG2_pos.ne', one_mul] at this
    have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 2)
    have hsq_eq : ∑ H ∈ regGraphs d (n - 2), |Real.log (hcZ H lam) - μ2| ^ 2 =
        ∑ H ∈ regGraphs d (n - 2), (Real.log (hcZ H lam) - μ2) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => sq_abs _
    rw [hsq_eq]; exact hvar'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hn2_le hCvar_pos.le) hG2_pos.le)
  have habs_le : |(1 / (#(regGraphs d (n - 2)) : ℝ)) * ∑ H ∈ regGraphs d (n - 2),
      (mPMF H * (#(regGraphs d (n - 2)) : ℝ) - 1) * (Real.log (hcZ H lam) - μ2)| ≤
      (1 / (#(regGraphs d (n - 2)) : ℝ)) * ∑ H ∈ regGraphs d (n - 2),
        |mPMF H * (#(regGraphs d (n - 2)) : ℝ) - 1| * |Real.log (hcZ H lam) - μ2| := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hG2_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
  refine habs_le.trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : ((1 / (#(regGraphs d (n - 2)) : ℝ)) * ∑ H ∈ regGraphs d (n - 2),
      |mPMF H * (#(regGraphs d (n - 2)) : ℝ) - 1| * |Real.log (hcZ H lam) - μ2|) ^ 2 ≤
      (K * Real.sqrt C_var / Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow]
    calc (1 / (#(regGraphs d (n - 2)) : ℝ)) ^ 2 * (∑ H ∈ regGraphs d (n - 2), _) ^ 2
        ≤ (1 / (#(regGraphs d (n - 2)) : ℝ)) ^ 2 *
            (((#(regGraphs d (n - 2)) : ℝ) * (K / (n : ℝ)) ^ 2) *
              ((#(regGraphs d (n - 2)) : ℝ) * (C_var * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul h1 h2
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))) (sq_nonneg _)
      _ = (K * Real.sqrt C_var / Real.sqrt (n : ℝ)) ^ 2 := by
          simp only [div_pow, mul_pow, one_pow, Real.sq_sqrt hCvar_pos.le, Real.sq_sqrt hn_pos.le]
          field_simp [hG2_pos.ne', hn_pos.ne']
  exact le_of_sq_le_sq hsq (by positivity)

end CavityCoupling

end Papers.arxiv_2610_40510

