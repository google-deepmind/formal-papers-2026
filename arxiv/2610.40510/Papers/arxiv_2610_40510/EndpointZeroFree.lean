module

/-
Source attribution:
Formalizes Lemma 5.7 (deterministic endpoint zero-freeness for hardcore and Potts models) of
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
by Zejia Chen, Chunyang Wang, and Xinyuan Zhang (arXiv:2610.40510v2).
-/

public import PaperLib.Combinatorics.SimpleGraph.FernandezProcacci
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint Zero-Freeness for Hardcore and Potts Models

Formalizes Lemma 5.7 (`endpoint_zero_free`, `hardcore_endpoint_zero_free`,
`potts_endpoint_zero_free`) of arXiv:2610.40510v2:
- Hardcore zero-freeness on `‖λ‖ < (d - 1)^(d - 1) / d^d` (`d ≥ 2`) via Shearer/Scott–Sokal
  induction.
- `q`-state Potts zero-freeness on `‖β - 1‖ < 0.35 / d` (`d ≥ 1`, `q ≥ 2`) via Barvinok–Soberón
  vertex-by-vertex complex angle contraction.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2610_40510

/-! ### 1. Partition Function Definitions -/

section PartitionDefs

/-- The hardcore partition function in fugacity `Z_{G,fug}(λ) = ∑_{I ∈ ℐ(G)} λ^{|I|}`. -/
@[expose] noncomputable def hardcoreFugacityZ {V R : Type*} [Fintype V] [CommSemiring R]
    (G : SimpleGraph V) (lam : R) : R :=
  G.mvIndependenceEval (fun _ ↦ lam)

/-- The hardcore fugacity partition function as a univariate rational polynomial. -/
@[expose] noncomputable def hardcoreFugacityPoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℚ[X] :=
  ∑ I ∈ G.indepFinsets, Polynomial.X ^ I.card

/-- The normalized density-parameterized hardcore polynomial
`(1 - 2X)^(d * n) Z_G(X) = ∑_{I ∈ ℐ(G)} (X (1 - X)^(d - 1))^{|I|} (1 - 2X)^{d (n - |I|)}`. -/
@[expose] noncomputable def hardcoreNormalizedPoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) (d : ℕ) : ℚ[X] :=
  ∑ I ∈ G.indepFinsets,
    (Polynomial.X * (1 - Polynomial.X) ^ (d - 1)) ^ I.card *
      (1 - Polynomial.C (2 : ℚ) * Polynomial.X) ^ (d * (Fintype.card V - I.card))

/-- Boolean test checking whether an undirected edge `e : Sym2 V` is monochromatic under `σ`. -/
@[expose] def isMonoEdge {V : Type*} {q : ℕ} (σ : V → Fin q) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦ decide (σ u = σ v), fun u v ↦ by simp [eq_comm]⟩ e

/-- Number of monochromatic edges of `G` with both endpoints in `W` under `σ : V → Fin q`. -/
@[expose] noncomputable def monoEdgeCountOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) (W : Finset V) {q : ℕ} (σ : V → Fin q) : ℕ := by
  classical
  exact ((G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ W).filter
    fun e ↦ isMonoEdge σ e = true).card

/-- The `q`-state Potts partition function `Z_{G,q}(β) = ∑_{σ : V → Fin q} β^{m_G(σ)}`. -/
@[expose] noncomputable def pottsZ {V R : Type*} [Fintype V] [CommSemiring R]
    (G : SimpleGraph V) (q : ℕ) (β : R) : R := by
  classical
  exact ∑ σ : V → Fin q, β ^ monoEdgeCountOn G Finset.univ σ

/-- The normalized shifted Potts polynomial `q^{-|V|} Z_{G,q}(1 - X) ∈ ℚ[X]`. -/
@[expose] noncomputable def pottsNormalizedPoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) (q : ℕ) : ℚ[X] := by
  classical
  exact Polynomial.C (((q : ℚ) ^ Fintype.card V)⁻¹) *
    ∑ σ : V → Fin q, (1 - Polynomial.X) ^ monoEdgeCountOn G Finset.univ σ

/-- Boolean test checking whether an edge `e : Sym2 V` lies inside `W` and is monochromatic under
a partial coloring `σ : W → Fin q`. -/
@[expose] def edgeMonoOnSub {V : Type*} [DecidableEq V] {W : Finset V} {q : ℕ}
    (σ : W → Fin q) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦
    if h : u ∈ W ∧ v ∈ W then decide (σ ⟨u, h.1⟩ = σ ⟨v, h.2⟩) else false,
    fun u v ↦ by by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;> simp [hu, hv, eq_comm]⟩ e

lemma edgeMonoOnSub_mk {V : Type*} [DecidableEq V] {W : Finset V} {q : ℕ}
    (σ : W → Fin q) {u v : V} (hu : u ∈ W) (hv : v ∈ W) :
    edgeMonoOnSub σ s(u, v) = true ↔ σ ⟨u, hu⟩ = σ ⟨v, hv⟩ := by
  simp [edgeMonoOnSub, hu, hv]

end PartitionDefs

/-! ### 2. Lemma 5.7 (Hardcore Half): Sharp Shearer / Scott–Sokal Zero-Free Disk -/

section HardcoreEndpoint

private lemma mvIndepSum_eq_erase_add_mul_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) {v : V} (hv : v ∈ W) (lam : ℂ) :
    G.mvIndepSum W (fun _ ↦ lam) =
      G.mvIndepSum (W.erase v) (fun _ ↦ lam) +
        lam * G.mvIndepSum (W \ insert v (G.neighborFinset v)) (fun _ ↦ lam) := by
  classical
  simp only [SimpleGraph.mvIndepSum_def, Finset.prod_const]
  set F := W.powerset.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun I ↦ v ∈ I), add_comm]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext I; simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]; tauto
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun I _ ↦ I.erase v) ?_ ?_ ?_ ?_
    · intro I hI
      simp only [F, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
      refine ⟨fun x hx ↦ ?_, hI.1.2.mono fun x hx ↦ (Finset.mem_erase.mp hx).2⟩
      have hx' := Finset.mem_erase.mp hx
      rw [Finset.mem_sdiff, Finset.mem_insert, G.mem_neighborFinset]
      refine ⟨hI.1.1 hx'.2, ?_⟩
      rintro (rfl | hadj)
      · exact hx'.1 rfl
      · exact hI.1.2 hI.2 hx'.2 (Ne.symm hx'.1) hadj
    · intro I₁ hI₁ I₂ hI₂ h
      simp only [F, Finset.mem_filter] at hI₁ hI₂
      rw [← Finset.insert_erase hI₁.2, ← Finset.insert_erase hI₂.2, h]
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
      refine ⟨insert v J, ?_, Finset.erase_insert fun hvJ ↦
        (Finset.mem_sdiff.mp (hJ.1 hvJ)).2 (Finset.mem_insert_self v _)⟩
      simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hv (hJ.1.trans Finset.sdiff_subset), fun x hx y hy hxy hadj ↦ ?_⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact (Finset.mem_sdiff.mp (hJ.1 hy)).2
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hadj))
      · exact (Finset.mem_sdiff.mp (hJ.1 hx)).2
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset y x).mpr hadj.symm))
      · exact hJ.2 hx hy hxy hadj
    · intro I hI
      simp only [F, Finset.mem_filter] at hI
      rw [Finset.card_erase_of_mem hI.2, ← pow_succ',
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v, hI.2⟩)]

private lemma hardcore_shearer_induction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ d)
    {lam : ℂ} (hlam : ‖lam‖ < ((d - 1 : ℝ) ^ (d - 1)) / (d : ℝ) ^ d) :
    ∀ W : Finset V,
      G.mvIndepSum W (fun _ ↦ lam) ≠ 0 ∧
      ∀ v ∈ W, (G.neighborFinset v ∩ W).card ≤ d - 1 →
        (1 - (d : ℝ)⁻¹) * ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖ ≤
          ‖G.mvIndepSum W (fun _ ↦ lam)‖ := by
  set p : ℝ := (d : ℝ)⁻¹
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1p : 1 - p = ((d : ℝ) - 1) / d := by dsimp only [p]; field_simp
  have h1p_pos : 0 < 1 - p := by rw [h1p]; positivity
  have h1p_inv : (1 - p)⁻¹ = (d : ℝ) / ((d : ℝ) - 1) := by rw [h1p, inv_div]
  have h1p_inv_ge1 : 1 ≤ (1 - p)⁻¹ := by rw [h1p_inv, one_le_div hd1_pos]; linarith
  have hlam_dm1 : ‖lam‖ * (1 - p)⁻¹ ^ (d - 1) < p := by
    have hdd : (d : ℝ) ^ d = (d : ℝ) ^ (d - 1) * d := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [h1p_inv, div_pow]
    calc
      ‖lam‖ * ((d : ℝ) ^ (d - 1) / ((d : ℝ) - 1) ^ (d - 1))
        < (((d - 1 : ℝ) ^ (d - 1)) / (d : ℝ) ^ d) *
            ((d : ℝ) ^ (d - 1) / ((d : ℝ) - 1) ^ (d - 1)) := by gcongr
      _ = p := by
          dsimp only [p]; rw [hdd]
          have h1 : ((d : ℝ) - 1) ^ (d - 1) ≠ 0 := pow_ne_zero _ hd1_pos.ne'
          have h2 : (d : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hd_pos.ne'
          field_simp
  have hlam_d : ‖lam‖ * (1 - p)⁻¹ ^ d < 1 := by
    have hpow : (1 - p)⁻¹ ^ d = (1 - p)⁻¹ ^ (d - 1) * (1 - p)⁻¹ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hp_le : p * (1 - p)⁻¹ ≤ 1 := by
      rw [h1p_inv]; dsimp only [p]
      rw [mul_div_assoc', inv_mul_cancel₀ hd_pos.ne', one_div, inv_le_one₀ hd1_pos]; linarith
    calc
      ‖lam‖ * (1 - p)⁻¹ ^ d = (‖lam‖ * (1 - p)⁻¹ ^ (d - 1)) * (1 - p)⁻¹ := by rw [hpow]; ring
      _ < p * (1 - p)⁻¹ := by gcongr
      _ ≤ 1 := hp_le
  intro W
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    rcases W.eq_empty_or_nonempty with rfl | hWne
    · exact ⟨by simp, fun _ hv ↦ (Finset.notMem_empty _ hv).elim⟩
    · have htele : ∀ v ∈ W,
          ‖G.mvIndepSum (W \ insert v (G.neighborFinset v)) (fun _ ↦ lam)‖ ≤
            (1 - p)⁻¹ ^ (G.neighborFinset v ∩ W).card *
              ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖ := by
        intro v hv
        set N := G.neighborFinset v ∩ W; set U := W.erase v
        have hEq : W \ insert v (G.neighborFinset v) = U \ N := by
          ext x; simp only [U, N, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
            Finset.mem_inter]; tauto
        rw [hEq]
        suffices ∀ S : Finset V, S ⊆ N →
            ‖G.mvIndepSum (U \ S) (fun _ ↦ lam)‖ ≤
              (1 - p)⁻¹ ^ S.card * ‖G.mvIndepSum U (fun _ ↦ lam)‖ from
          this N (Finset.Subset.refl N)
        intro S hSN
        induction S using Finset.induction_on with
        | empty => simp
        | insert u S huS ihS =>
          have huN : u ∈ N := hSN (Finset.mem_insert_self u S)
          have hSN' : S ⊆ N := (Finset.subset_insert u S).trans hSN
          have huv : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp huN).1
          have huU : u ∈ U \ S := Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨huv.ne.symm, (Finset.mem_inter.mp huN).2⟩, huS⟩
          have hdeg_u : (G.neighborFinset u ∩ (U \ S)).card ≤ d - 1 := by
            have hsub_u : G.neighborFinset u ∩ (U \ S) ⊆ (G.neighborFinset u).erase v := fun x hx ↦
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp
                (Finset.mem_inter.mp hx).2).1).1, (Finset.mem_inter.mp hx).1⟩
            calc
              (G.neighborFinset u ∩ (U \ S)).card ≤ ((G.neighborFinset u).erase v).card :=
                Finset.card_le_card hsub_u
              _ = (G.neighborFinset u).card - 1 :=
                Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv.symm)
              _ ≤ d - 1 := Nat.sub_le_sub_right (hdeg u) 1
          have hcard_lt : (U \ S).card < n := by
            have h1 := Finset.card_le_card (Finset.sdiff_subset : U \ S ⊆ U)
            have h2 : U.card < W.card := Finset.card_erase_lt_of_mem hv; omega
          have hstep := (ih (U \ S).card hcard_lt (U \ S) rfl).2 u huU hdeg_u
          have herase_eq : (U \ S).erase u = U \ insert u S := by
            ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
          rw [herase_eq] at hstep
          have hstep' : ‖G.mvIndepSum (U \ insert u S) (fun _ ↦ lam)‖ ≤
              (1 - p)⁻¹ * ‖G.mvIndepSum (U \ S) (fun _ ↦ lam)‖ := by
            rwa [inv_mul_eq_div, le_div_iff₀' h1p_pos]
          rw [Finset.card_insert_of_notMem huS, pow_succ']
          calc
            ‖G.mvIndepSum (U \ insert u S) (fun _ ↦ lam)‖
              ≤ (1 - p)⁻¹ * ‖G.mvIndepSum (U \ S) (fun _ ↦ lam)‖ := hstep'
            _ ≤ (1 - p)⁻¹ * ((1 - p)⁻¹ ^ S.card * ‖G.mvIndepSum U (fun _ ↦ lam)‖) := by
                gcongr; exact ihS hSN'
            _ = (1 - p)⁻¹ * (1 - p)⁻¹ ^ S.card * ‖G.mvIndepSum U (fun _ ↦ lam)‖ := by ring
      have hrev : ∀ v ∈ W,
          ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖ -
            ‖lam‖ * ‖G.mvIndepSum (W \ insert v (G.neighborFinset v)) (fun _ ↦ lam)‖ ≤
              ‖G.mvIndepSum W (fun _ ↦ lam)‖ := fun v hv ↦ by
        rw [mvIndepSum_eq_erase_add_mul_sdiff G W hv lam, ← norm_mul]
        simpa [sub_neg_eq_add] using norm_sub_norm_le
          (G.mvIndepSum (W.erase v) (fun _ ↦ lam))
          (-(lam * G.mvIndepSum (W \ insert v (G.neighborFinset v)) (fun _ ↦ lam)))
      refine ⟨?_, fun v hv hdeg_v ↦ ?_⟩
      · obtain ⟨v, hv⟩ := hWne
        have hnz := (ih (W.erase v).card (by have := Finset.card_erase_lt_of_mem hv; omega)
          (W.erase v) rfl).1
        have hnorm_pos : 0 < ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖ := norm_pos_iff.mpr hnz
        have hNle : (G.neighborFinset v ∩ W).card ≤ d :=
          (Finset.card_le_card Finset.inter_subset_left).trans (hdeg v)
        have hbd : ‖lam‖ * ‖G.mvIndepSum (W \ insert v (G.neighborFinset v)) (fun _ ↦ lam)‖ ≤
            ‖lam‖ * (1 - p)⁻¹ ^ d * ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖ := by
          calc
            ‖lam‖ * ‖G.mvIndepSum (W \ insert v (G.neighborFinset v)) (fun _ ↦ lam)‖
              ≤ ‖lam‖ * ((1 - p)⁻¹ ^ (G.neighborFinset v ∩ W).card *
                  ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖) := by gcongr; exact htele v hv
            _ ≤ ‖lam‖ * ((1 - p)⁻¹ ^ d * ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖) := by gcongr
            _ = ‖lam‖ * (1 - p)⁻¹ ^ d * ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖ := by ring
        exact norm_pos_iff.mp (by nlinarith [hrev v hv])
      · have hbd : ‖lam‖ * ‖G.mvIndepSum (W \ insert v (G.neighborFinset v)) (fun _ ↦ lam)‖ ≤
            p * ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖ := by
          calc
            ‖lam‖ * ‖G.mvIndepSum (W \ insert v (G.neighborFinset v)) (fun _ ↦ lam)‖
              ≤ ‖lam‖ * ((1 - p)⁻¹ ^ (G.neighborFinset v ∩ W).card *
                  ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖) := by gcongr; exact htele v hv
            _ ≤ ‖lam‖ * ((1 - p)⁻¹ ^ (d - 1) * ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖) := by
                gcongr
            _ = (‖lam‖ * (1 - p)⁻¹ ^ (d - 1)) * ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖ := by ring
            _ ≤ p * ‖G.mvIndepSum (W.erase v) (fun _ ↦ lam)‖ := by gcongr
        linarith [hrev v hv]

/-- **Lemma 5.7 (Hardcore half)**: for every finite simple graph `G` of maximum degree at most `d`
(`d ≥ 2`), `Z_{G,fug}(λ) ≠ 0` whenever `‖λ‖ < (d - 1)^(d - 1) / d^d`. -/
theorem hardcore_endpoint_zero_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ d)
    {lam : ℂ} (hlam : ‖lam‖ < ((d - 1 : ℝ) ^ (d - 1)) / (d : ℝ) ^ d) :
    hardcoreFugacityZ G lam ≠ 0 := by
  classical
  have hdeg' : ∀ v : V, (G.neighborFinset v).card ≤ d := fun v ↦ by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]; exact hdeg v
  simpa [hardcoreFugacityZ] using (hardcore_shearer_induction G hd hdeg' hlam Finset.univ).1

end HardcoreEndpoint

/-! ### 3. Lemma 5.7 (Potts Half): Barvinok–Soberón Complex Angle Contraction -/

section PottsEndpoint

private lemma seven_eighths_le_cos_half : (7 / 8 : ℝ) ≤ Real.cos (1 / 2) := by
  have hsin : Real.sin (1 / 4) ≤ 1 / 4 := Real.sin_le (by norm_num)
  have hsin0 : 0 ≤ Real.sin (1 / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hcos : Real.cos (1 / 2) = 1 - 2 * Real.sin (1 / 4) ^ 2 := by
    rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, Real.cos_two_mul, Real.cos_sq']; ring
  nlinarith

private lemma abs_arg_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 2 / 5) :
    0 < (1 + z).re ∧ |(1 + z).arg| ≤ (5 / 3 : ℝ) * ‖z‖ := by
  have hre_ge : 3 / 5 ≤ (1 + z).re := by
    have := neg_le_of_abs_le (Complex.abs_re_le_norm z)
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hre_pos : 0 < (1 + z).re := by linarith
  have hne : (1 + z) ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre_pos; linarith
  have harg_le : |(1 + z).arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre_pos.le
  have harg_lt : |(1 + z).arg| < Real.pi / 2 := by
    refine lt_of_le_of_ne harg_le fun heq ↦ ?_
    have hcos0 : Real.cos (1 + z).arg = 0 := by
      rw [← Real.cos_abs, heq, Real.cos_pi_div_two]
    rw [Complex.cos_arg hne] at hcos0
    have : 0 < (1 + z).re / ‖1 + z‖ := div_pos hre_pos (norm_pos_iff.mpr hne)
    linarith
  have htan : |(1 + z).arg| ≤ |Real.tan (1 + z).arg| := by
    have h1 := Real.le_tan (abs_nonneg _) harg_lt
    rcases le_total 0 (1 + z).arg with h0 | h0
    · rw [abs_of_nonneg h0] at h1 ⊢
      exact h1.trans (le_abs_self _)
    · rw [abs_of_nonpos h0, Real.tan_neg] at h1
      rw [abs_of_nonpos h0]
      exact h1.trans (neg_le_abs _)
  have htan_eq : Real.tan (1 + z).arg = (1 + z).im / (1 + z).re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hne,
      div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hne)]
  have him : |(1 + z).im| ≤ ‖z‖ := by
    simpa [Complex.add_im, Complex.one_im] using Complex.abs_im_le_norm z
  refine ⟨hre_pos, ?_⟩
  rw [htan_eq, abs_div, abs_of_pos hre_pos] at htan
  calc
    |(1 + z).arg| ≤ |(1 + z).im| / (1 + z).re := htan
    _ ≤ ‖z‖ / (3 / 5) := div_le_div₀ (norm_nonneg z) him (by norm_num) hre_ge
    _ = (5 / 3 : ℝ) * ‖z‖ := by ring

private lemma abs_arg_mul_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : |a.arg| + |b.arg| < Real.pi) : |(a * b).arg| ≤ |a.arg| + |b.arg| := by
  rw [Complex.arg_mul ha hb ⟨by linarith [neg_abs_le a.arg, neg_abs_le b.arg],
    by linarith [le_abs_self a.arg, le_abs_self b.arg]⟩]
  exact abs_add_le _ _

private lemma arg_inv_of_abs_lt_pi {a : ℂ} (ha : |a.arg| < Real.pi) : (a⁻¹).arg = -a.arg := by
  rw [Complex.arg_inv, ite_eq_right_iff]
  intro h; linarith [le_abs_self a.arg]

private lemma abs_arg_div_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : |a.arg| + |b.arg| < Real.pi) : |(a / b).arg| ≤ |a.arg| + |b.arg| := by
  rw [div_eq_mul_inv]
  have hinv : |(b⁻¹).arg| = |b.arg| := by
    rw [arg_inv_of_abs_lt_pi (by linarith [abs_nonneg a.arg]), abs_neg]
  simpa [hinv] using abs_arg_mul_le ha (inv_ne_zero hb) (by linarith)

private lemma abs_arg_pow_le {z : ℂ} (hz : z ≠ 0) {c : ℝ} (hc : |z.arg| ≤ c) :
    ∀ k : ℕ, (k : ℝ) * c < Real.pi → |(z ^ k).arg| ≤ (k : ℝ) * c := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hc0 : 0 ≤ c := (abs_nonneg _).trans hc
    have hprev : (k : ℝ) * c < Real.pi := by push_cast at hk; linarith
    have hlt : |(z ^ k).arg| + |z.arg| < Real.pi := by
      have := ih hprev; push_cast at hk; linarith
    rw [pow_succ]
    calc
      |(z ^ k * z).arg| ≤ |(z ^ k).arg| + |z.arg| := abs_arg_mul_le (pow_ne_zero _ hz) hz hlt
      _ ≤ (k : ℝ) * c + c := add_le_add (ih hprev) hc
      _ = ((k + 1 : ℕ) : ℝ) * c := by push_cast; ring

private lemma sector_sum_norm_ge {q : ℕ} (hq : 1 ≤ q) {Y : Fin q → ℂ}
    (hY : ∀ c, Y c ≠ 0) (hang : ∀ c₁ c₂, |(Y c₁ / Y c₂).arg| ≤ 1) :
    (7 / 8 : ℝ) * ∑ c : Fin q, ‖Y c‖ ≤ ‖∑ c : Fin q, Y c‖ := by
  let c₀ : Fin q := ⟨0, by omega⟩
  let α : Fin q → ℝ := fun c ↦ (Y c / Y c₀).arg
  obtain ⟨c_min, _, hmin⟩ := Finset.exists_min_image Finset.univ α ⟨c₀, Finset.mem_univ _⟩
  obtain ⟨c_max, _, hmax⟩ := Finset.exists_max_image Finset.univ α ⟨c₀, Finset.mem_univ _⟩
  have hspan : α c_max - α c_min ≤ 1 := by
    have hq_eq : Y c_max / Y c_min = (Y c_max / Y c₀) * (Y c_min / Y c₀)⁻¹ := by
      have := hY c₀; have := hY c_min; field_simp
    have hinv : ((Y c_min / Y c₀)⁻¹).arg = -α c_min :=
      arg_inv_of_abs_lt_pi (by linarith [hang c_min c₀, Real.pi_gt_three])
    have hmem : (Y c_max / Y c₀).arg + ((Y c_min / Y c₀)⁻¹).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [hinv]
      have := abs_le.mp (hang c_max c₀); have := abs_le.mp (hang c_min c₀)
      exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have harg_eq : (Y c_max / Y c_min).arg = α c_max - α c_min := by
      rw [hq_eq, Complex.arg_mul (div_ne_zero (hY c_max) (hY c₀))
        (inv_ne_zero (div_ne_zero (hY c_min) (hY c₀))) hmem, hinv]; ring
    exact (le_abs_self _).trans (harg_eq ▸ hang c_max c_min)
  let φ : ℝ := (α c_min + α c_max) / 2
  let u : ℂ := (Y c₀ / (‖Y c₀‖ : ℂ)) * Complex.exp ((φ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hY c₀)), one_mul, Complex.norm_exp_ofReal_mul_I]
  have hterm : ∀ c : Fin q, (7 / 8 : ℝ) * ‖Y c‖ ≤ (Y c / u).re := fun c ↦ by
    have hYc_div : Y c / u = (‖Y c‖ : ℂ) * Complex.exp (((α c - φ : ℝ) : ℂ) * Complex.I) := by
      have hc0 := hY c₀
      have hnorm0 : (‖Y c₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
      have hexp : Complex.exp ((α c : ℂ) * Complex.I) / Complex.exp ((φ : ℂ) * Complex.I) =
          Complex.exp (((α c - φ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_sub]; congr 1; push_cast; ring
      calc
        Y c / u = ((Y c / Y c₀) * (‖Y c₀‖ : ℂ)) / Complex.exp ((φ : ℂ) * Complex.I) := by
            dsimp only [u]; field_simp
        _ = ((‖Y c / Y c₀‖ : ℂ) * Complex.exp ((α c : ℂ) * Complex.I) * (‖Y c₀‖ : ℂ)) /
              Complex.exp ((φ : ℂ) * Complex.I) := by rw [Complex.norm_mul_exp_arg_mul_I]
        _ = ((‖Y c‖ / ‖Y c₀‖ : ℝ) * (‖Y c₀‖ : ℂ)) *
              (Complex.exp ((α c : ℂ) * Complex.I) / Complex.exp ((φ : ℂ) * Complex.I)) := by
            rw [norm_div]; ring
        _ = (‖Y c‖ : ℂ) * Complex.exp (((α c - φ : ℝ) : ℂ) * Complex.I) := by
            rw [hexp]; push_cast; field_simp
    rw [hYc_div, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    have hdiff : |α c - φ| ≤ 1 / 2 := abs_le.mpr (by
      dsimp only [φ]
      exact ⟨by linarith [hmin c (Finset.mem_univ c)], by linarith [hmax c (Finset.mem_univ c)]⟩)
    have hcos : (7 / 8 : ℝ) ≤ Real.cos (α c - φ) := by
      rw [← Real.cos_abs]
      exact seven_eighths_le_cos_half.trans
        (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) hdiff)
    nlinarith [norm_nonneg (Y c)]
  calc
    (7 / 8 : ℝ) * ∑ c : Fin q, ‖Y c‖ = ∑ c : Fin q, (7 / 8 : ℝ) * ‖Y c‖ := Finset.mul_sum ..
    _ ≤ ∑ c : Fin q, (Y c / u).re := Finset.sum_le_sum fun c _ ↦ hterm c
    _ = ((∑ c : Fin q, Y c) / u).re := by rw [Finset.sum_div, Complex.re_sum]
    _ ≤ ‖(∑ c : Fin q, Y c) / u‖ := Complex.re_le_norm _
    _ = ‖∑ c : Fin q, Y c‖ := by rw [norm_div, hu_norm, div_one]

private def pottsPinnedZ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) (w : ℂ) (W : Finset V) (M : V → Fin q → ℕ) : ℂ :=
  ∑ σ : W → Fin q,
    (∏ v : W, (1 + w) ^ M v.1 (σ v)) *
      (1 + w) ^ (G.edgeFinset.filter fun e ↦ (∀ u ∈ e, u ∈ W) ∧ edgeMonoOnSub σ e = true).card

private def updatePinned {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (M : V → Fin q → ℕ) (v : V) (c : Fin q) : V → Fin q → ℕ :=
  fun u x ↦ M u x + if G.Adj v u ∧ x = c then 1 else 0

private def bumpPinned {V : Type*} [DecidableEq V] {q : ℕ}
    (M : V → Fin q → ℕ) (u : V) (c : Fin q) : V → Fin q → ℕ :=
  fun x a ↦ M x a + if x = u ∧ a = c then 1 else 0

private lemma pottsPinnedZ_congr {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) (w : ℂ) (W : Finset V) {M₁ M₂ : V → Fin q → ℕ}
    (hM : ∀ u ∈ W, ∀ c, M₁ u c = M₂ u c) :
    pottsPinnedZ G q w W M₁ = pottsPinnedZ G q w W M₂ :=
  Finset.sum_congr rfl fun σ _ ↦ congrArg (· * _)
    (Finset.prod_congr rfl fun v _ ↦ by rw [hM v.1 v.2 (σ v)])

private lemma pottsPinnedZ_empty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) (w : ℂ) (M : V → Fin q → ℕ) :
    pottsPinnedZ G q w ∅ M = 1 := by
  unfold pottsPinnedZ
  have hfilt : ∀ σ : (∅ : Finset V) → Fin q,
      (G.edgeFinset.filter fun e ↦ (∀ u ∈ e, u ∈ (∅ : Finset V)) ∧
        edgeMonoOnSub σ e = true) = ∅ := fun σ ↦
    Finset.eq_empty_of_forall_notMem fun e he ↦ by
      have h1 := (Finset.mem_filter.mp he).2.1
      induction e using Sym2.ind with
      | _ u v => exact Finset.notMem_empty u (h1 u (Sym2.mem_mk_left u v))
  rw [Fintype.sum_unique, hfilt]; simp

private lemma pottsPinnedZ_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (w : ℂ)
    (W : Finset V) {v : V} (hv : v ∈ W) (M : V → Fin q → ℕ) :
    pottsPinnedZ G q w W M =
      ∑ c : Fin q,
        (1 + w) ^ M v c * pottsPinnedZ G q w (W.erase v) (updatePinned G M v c) := by
  let eEquiv : (W → Fin q) ≃ (Fin q × ((W.erase v) → Fin q)) :=
    { toFun := fun σ ↦ (σ ⟨v, hv⟩, fun u ↦ σ ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
      invFun := fun p u ↦
        if h : u.1 = v then p.1 else p.2 ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩
      left_inv := fun σ ↦ funext fun u ↦ by
        by_cases h : u.1 = v
        · simp only [h, ↓reduceDIte]; congr 1; exact Subtype.ext h.symm
        · simp [h]
      right_inv := fun ⟨c, τ⟩ ↦ Prod.ext (by simp)
        (funext fun u ↦ by simp [(Finset.mem_erase.mp u.2).1]) }
  unfold pottsPinnedZ
  rw [Fintype.sum_equiv eEquiv _ (fun p ↦
    (1 + w) ^ M v p.1 * ((∏ u : W.erase v, (1 + w) ^ updatePinned G M v p.1 u.1 (p.2 u)) *
      (1 + w) ^ (G.edgeFinset.filter fun e ↦
        (∀ x ∈ e, x ∈ W.erase v) ∧ edgeMonoOnSub p.2 e = true).card))]
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ ↦ by dsimp only; rw [← Finset.mul_sum]
  · intro σ
    set c := σ ⟨v, hv⟩
    set τ : W.erase v → Fin q := fun u ↦ σ ⟨u.1, Finset.mem_of_mem_erase u.2⟩
    have hprod : (∏ x : W, (1 + w) ^ M x.1 (σ x)) =
        (1 + w) ^ M v c * ∏ u : W.erase v, (1 + w) ^ M u.1 (τ u) := by
      rw [show (∏ x : W, (1 + w) ^ M x.1 (σ x)) = ∏ x ∈ W.attach, (1 + w) ^ M x.1 (σ x) from rfl,
        ← Finset.mul_prod_erase _ _ (Finset.mem_attach W ⟨v, hv⟩)]
      congr 1
      refine Finset.prod_bij (fun x hx ↦ ⟨x.1, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : W.erase v ↦ z.1) h))
        (fun u _ ↦ ⟨⟨u.1, Finset.mem_of_mem_erase u.2⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val h),
            Finset.mem_attach _ _⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hedge : (G.edgeFinset.filter fun e ↦ (∀ x ∈ e, x ∈ W) ∧ edgeMonoOnSub σ e = true).card =
        (G.edgeFinset.filter fun e ↦ (∀ x ∈ e, x ∈ W.erase v) ∧ edgeMonoOnSub τ e = true).card +
          ((Finset.univ : Finset (W.erase v)).filter fun u ↦ G.Adj v u.1 ∧ τ u = c).card := by
      set E := G.edgeFinset.filter fun e ↦ (∀ x ∈ e, x ∈ W) ∧ edgeMonoOnSub σ e = true
      rw [← Finset.card_filter_add_card_filter_not (s := E) (p := fun e ↦ v ∉ e)]
      congr 1
      · congr 1; ext e; simp only [E, Finset.mem_filter]
        refine ⟨fun ⟨⟨he, hW, hm⟩, hvn⟩ ↦ ?_, fun ⟨he, hWe, hm⟩ ↦ ?_⟩
        · have hWe : ∀ x ∈ e, x ∈ W.erase v := fun x hx ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hvn (h ▸ hx), hW x hx⟩
          refine ⟨he, hWe, ?_⟩
          induction e using Sym2.ind with | _ x y =>
            have hxW := hW x (Sym2.mem_mk_left x y)
            have hyW := hW y (Sym2.mem_mk_right x y)
            have hxe := hWe x (Sym2.mem_mk_left x y)
            have hye := hWe y (Sym2.mem_mk_right x y)
            simp only [edgeMonoOnSub, Sym2.lift_mk, hxW, hyW, hxe, hye, and_self,
              ↓reduceDIte, τ] at hm ⊢
            exact hm
        · have hW : ∀ x ∈ e, x ∈ W := fun x hx ↦ Finset.mem_of_mem_erase (hWe x hx)
          refine ⟨⟨he, hW, ?_⟩, fun hvi ↦ (Finset.mem_erase.mp (hWe v hvi)).1 rfl⟩
          induction e using Sym2.ind with | _ x y =>
            have hxW := hW x (Sym2.mem_mk_left x y)
            have hyW := hW y (Sym2.mem_mk_right x y)
            have hxe := hWe x (Sym2.mem_mk_left x y)
            have hye := hWe y (Sym2.mem_mk_right x y)
            simp only [edgeMonoOnSub, Sym2.lift_mk, hxW, hyW, hxe, hye, and_self,
              ↓reduceDIte, τ] at hm ⊢
            exact hm
      · refine Finset.card_bij (fun e he ↦ ?_) ?_ ?_ ?_
        · have hvi : v ∈ e := Classical.not_not.mp (Finset.mem_filter.mp he).2
          have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
          have hadj : G.Adj v (Sym2.Mem.other hvi) := by
            have := h1.1; rwa [SimpleGraph.mem_edgeFinset, ← Sym2.other_spec hvi] at this
          exact ⟨Sym2.Mem.other hvi, Finset.mem_erase.mpr
            ⟨hadj.ne.symm, h1.2.1 _ (Sym2.other_mem hvi)⟩⟩
        · intro e he
          simp only [E, Finset.mem_filter, not_not, Finset.mem_univ, true_and] at he ⊢
          have hspec := Sym2.other_spec he.2
          have hadj : G.Adj v (Sym2.Mem.other he.2) := by
            have := he.1.1; rwa [SimpleGraph.mem_edgeFinset, ← hspec] at this
          have huW : Sym2.Mem.other he.2 ∈ W := he.1.2.1 _ (Sym2.other_mem he.2)
          have hm := he.1.2.2; rw [← hspec] at hm
          simp only [edgeMonoOnSub, Sym2.lift_mk, hv, huW, and_self, ↓reduceDIte,
            decide_eq_true_eq] at hm
          exact ⟨hadj, hm.symm⟩
        · intro e₁ he₁ e₂ he₂ h
          have h1 : v ∈ e₁ := Classical.not_not.mp (Finset.mem_filter.mp he₁).2
          have h2 : v ∈ e₂ := Classical.not_not.mp (Finset.mem_filter.mp he₂).2
          have hv_eq : Sym2.Mem.other h1 = Sym2.Mem.other h2 := congrArg Subtype.val h
          rw [← Sym2.other_spec h1, ← Sym2.other_spec h2, hv_eq]
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨s(v, u.1), ?_, Subtype.ext <| (Sym2.eq_iff.mp
            (Sym2.other_spec (Sym2.mem_mk_left v u.1))).elim (·.2) (fun h ↦ absurd h.1 hu.1.ne)⟩
          simp only [E, Finset.mem_filter, not_not]
          refine ⟨⟨SimpleGraph.mem_edgeFinset.mpr hu.1,
            fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ hv) (· ▸ Finset.mem_of_mem_erase u.2),
            by simp [edgeMonoOnSub, hv, Finset.mem_of_mem_erase u.2, τ, c, hu.2]⟩,
            Sym2.mem_mk_left v u.1⟩
    have hupd : (∏ u : W.erase v, (1 + w) ^ updatePinned G M v c u.1 (τ u)) =
        (∏ u : W.erase v, (1 + w) ^ M u.1 (τ u)) *
          (1 + w) ^ ((Finset.univ : Finset (W.erase v)).filter
            fun u ↦ G.Adj v u.1 ∧ τ u = c).card := by
      simp_rw [updatePinned, pow_add]; rw [Finset.prod_mul_distrib]
      congr 1
      have hite : ∀ u : W.erase v,
          (1 + w) ^ (if G.Adj v u.1 ∧ τ u = c then 1 else 0) =
            if G.Adj v u.1 ∧ τ u = c then 1 + w else 1 := fun u ↦ by split_ifs <;> simp
      simp_rw [hite, Finset.prod_ite, Finset.prod_const_one, mul_one]; simp
    dsimp only [eEquiv, Equiv.coe_fn_mk]
    rw [hprod, hedge, pow_add, hupd]; ring

private lemma pottsPinnedZ_bumpPinned {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (w : ℂ)
    (W : Finset V) {u : V} (hu : u ∈ W) (M : V → Fin q → ℕ) (c : Fin q) :
    pottsPinnedZ G q w W (bumpPinned M u c) =
      pottsPinnedZ G q w W M +
        w * ((1 + w) ^ M u c * pottsPinnedZ G q w (W.erase u) (updatePinned G M u c)) := by
  rw [pottsPinnedZ_eq_sum_erase G q w W hu (bumpPinned M u c),
      pottsPinnedZ_eq_sum_erase G q w W hu M]
  have hcongr : ∀ a, pottsPinnedZ G q w (W.erase u) (updatePinned G (bumpPinned M u c) u a) =
      pottsPinnedZ G q w (W.erase u) (updatePinned G M u a) := fun a ↦
    pottsPinnedZ_congr G q w (W.erase u) fun x hx b ↦ by
      simp [updatePinned, bumpPinned, (Finset.mem_erase.mp hx).1]
  simp_rw [hcongr]
  have hterm : ∀ a : Fin q,
      (1 + w) ^ bumpPinned M u c u a * pottsPinnedZ G q w (W.erase u) (updatePinned G M u a) =
        (1 + w) ^ M u a * pottsPinnedZ G q w (W.erase u) (updatePinned G M u a) +
          if a = c then
            w * ((1 + w) ^ M u c * pottsPinnedZ G q w (W.erase u) (updatePinned G M u c))
          else 0 := fun a ↦ by
    by_cases hac : a = c
    · subst hac; simp only [bumpPinned, and_self, ↓reduceIte, pow_add, pow_one]; ring
    · simp [bumpPinned, hac]
  simp_rw [hterm]
  simp [Finset.sum_add_distrib]

private lemma budget_erase_add {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d q : ℕ} {W : Finset V} {v : V} (hv : v ∈ W)
    {M M' : V → Fin q → ℕ}
    (hbudget : ∀ u ∈ W, (G.neighborFinset u ∩ W).card + ∑ a : Fin q, M u a ≤ d)
    (hM' : ∀ u ∈ W.erase v,
      ∑ a : Fin q, M' u a ≤ (∑ a : Fin q, M u a) + if G.Adj v u then 1 else 0) :
    ∀ u ∈ W.erase v, (G.neighborFinset u ∩ W.erase v).card + ∑ a : Fin q, M' u a ≤ d := by
  intro u hu
  have huW : u ∈ W := Finset.mem_of_mem_erase hu
  have hb := hbudget u huW; have hm := hM' u hu
  by_cases hadj : G.Adj v u
  · have hvm : v ∈ G.neighborFinset u ∩ W :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj.symm, hv⟩
    have her : G.neighborFinset u ∩ W.erase v = (G.neighborFinset u ∩ W).erase v := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
    rw [her, Finset.card_erase_of_mem hvm]; simp only [hadj, ↓reduceIte] at hm
    have := Finset.card_pos.mpr ⟨v, hvm⟩; omega
  · have her : G.neighborFinset u ∩ W.erase v = G.neighborFinset u ∩ W := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, ?_, h3⟩⟩
      rintro rfl; exact hadj ((G.mem_neighborFinset u x).mp h1).symm
    rw [her]; simp only [hadj, ↓reduceIte, add_zero] at hm; omega

private lemma potts_angle_induction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q)
    {w : ℂ} (hw : ‖w‖ < (7 / 20 : ℝ) / (d : ℝ)) :
    ∀ (W : Finset V) (M : V → Fin q → ℕ),
      (∀ u ∈ W, (G.neighborFinset u ∩ W).card + ∑ c : Fin q, M u c ≤ d) →
      pottsPinnedZ G q w W M ≠ 0 ∧
      ∀ v ∈ W,
        (∀ c : Fin q,
          (1 + w) ^ M v c * pottsPinnedZ G q w (W.erase v) (updatePinned G M v c) ≠ 0) ∧
        (∀ c₁ c₂ : Fin q,
          |(((1 + w) ^ M v c₁ * pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₁)) /
            ((1 + w) ^ M v c₂ * pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₂))).arg| ≤
            1) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hw_arg := abs_arg_one_add_le (show ‖w‖ ≤ 2 / 5 by
    linarith [div_le_self (show (0 : ℝ) ≤ 7 / 20 by norm_num) hd_ge1])
  have h1w_ne : (1 + w) ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw_arg; linarith
  have hw_step : |(1 + w).arg| ≤ (2 / 3 : ℝ) / d := by
    have : (5 / 3 : ℝ) * ((7 / 20 : ℝ) / d) ≤ (2 / 3 : ℝ) / d := by
      rw [mul_div_assoc']; gcongr; norm_num
    nlinarith [hw_arg.2]
  intro W
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    intro M hbudget
    have hbranch : ∀ v ∈ W,
        (∀ c : Fin q,
          (1 + w) ^ M v c * pottsPinnedZ G q w (W.erase v) (updatePinned G M v c) ≠ 0) ∧
        (∀ c₁ c₂ : Fin q,
          |(((1 + w) ^ M v c₁ * pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₁)) /
            ((1 + w) ^ M v c₂ * pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₂))).arg| ≤
            1) := by
      intro v hv
      have hcard_lt : (W.erase v).card < n := by have := Finset.card_erase_lt_of_mem hv; omega
      have hupd_bd : ∀ c, ∀ u ∈ W.erase v,
          (G.neighborFinset u ∩ W.erase v).card + ∑ a : Fin q, updatePinned G M v c u a ≤ d :=
        fun c ↦ budget_erase_add G hv hbudget fun u _ ↦ by
          simp only [updatePinned, Finset.sum_add_distrib]
          by_cases h : G.Adj v u <;> simp [h]
      have hnz : ∀ c, (1 + w) ^ M v c * pottsPinnedZ G q w (W.erase v) (updatePinned G M v c) ≠ 0 :=
        fun c ↦ mul_ne_zero (pow_ne_zero _ h1w_ne)
          (ih (W.erase v).card hcard_lt (W.erase v) rfl _ (hupd_bd c)).1
      refine ⟨hnz, fun c₁ c₂ ↦ ?_⟩
      by_cases hceq : c₁ = c₂
      · subst hceq; rw [div_self (hnz c₁), Complex.arg_one, abs_zero]; norm_num
      · set N := G.neighborFinset v ∩ W
        let interp : Finset V → V → Fin q → ℕ := fun S u a ↦
          M u a + (if u ∈ S ∧ a = c₁ then 1 else 0) + (if u ∈ N \ S ∧ a = c₂ then 1 else 0)
        have hS_bd : ∀ S ⊆ N, ∀ u ∈ W.erase v,
            (G.neighborFinset u ∩ W.erase v).card + ∑ a : Fin q, interp S u a ≤ d :=
          fun S hSN ↦ budget_erase_add G hv hbudget fun u hu ↦ by
            simp only [interp, Finset.sum_add_distrib]
            have h1 : (∑ a : Fin q, if u ∈ S ∧ a = c₁ then 1 else 0) = if u ∈ S then 1 else 0 := by
              by_cases h : u ∈ S <;> simp [h]
            have h2 : (∑ a : Fin q, if u ∈ N \ S ∧ a = c₂ then 1 else 0) =
                if u ∈ N \ S then 1 else 0 := by by_cases h : u ∈ N \ S <;> simp [h]
            rw [h1, h2]
            by_cases huN : u ∈ N
            · have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp huN).1
              by_cases huS : u ∈ S <;> simp [huS, huN, hadj]
            · have : u ∉ S := fun h ↦ huN (hSN h)
              have : u ∉ N \ S := fun h ↦ huN (Finset.mem_sdiff.mp h).1
              simp [*]
        have hN_arg : ∀ S ⊆ N,
            |(pottsPinnedZ G q w (W.erase v) (interp S) /
              pottsPinnedZ G q w (W.erase v) (interp ∅)).arg| ≤
              (S.card : ℝ) * ((2 / 3 : ℝ) / d) := by
          intro S hSN
          induction S using Finset.induction_on with
          | empty =>
            have h0 := (ih (W.erase v).card hcard_lt (W.erase v) rfl _
              (hS_bd ∅ (Finset.empty_subset N))).1
            rw [div_self h0, Complex.arg_one, abs_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
          | insert u S' huS' ihS' =>
            have huN : u ∈ N := hSN (Finset.mem_insert_self u S')
            have hS'N : S' ⊆ N := (Finset.subset_insert u S').trans hSN
            have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp huN).1
            have hu_in : u ∈ W.erase v :=
              Finset.mem_erase.mpr ⟨hadj.ne.symm, (Finset.mem_inter.mp huN).2⟩
            let M₀ : V → Fin q → ℕ := fun x a ↦
              M x a + (if x ∈ S' ∧ a = c₁ then 1 else 0) +
                (if x ∈ N \ insert u S' ∧ a = c₂ then 1 else 0)
            have hM0_bd : ∀ x ∈ W.erase v,
                (G.neighborFinset x ∩ W.erase v).card + ∑ a : Fin q, M₀ x a ≤ d := fun x hx ↦
              (Nat.add_le_add_left (Finset.sum_le_sum fun a _ ↦ by
                dsimp only [M₀, interp]
                by_cases h1 : x ∈ S' <;> by_cases h2 : x = u <;> by_cases h3 : a = c₁ <;>
                  simp [h1, h2, h3, huS']) _).trans (hS_bd (insert u S') hSN x hx)
            have hih0 := ih (W.erase v).card hcard_lt (W.erase v) rfl M₀ hM0_bd
            set Z₀ := pottsPinnedZ G q w (W.erase v) M₀
            let Y : Fin q → ℂ := fun a ↦
              (1 + w) ^ M₀ u a * pottsPinnedZ G q w ((W.erase v).erase u) (updatePinned G M₀ u a)
            have hsec : (7 / 8 : ℝ) * ∑ a : Fin q, ‖Y a‖ ≤ ‖Z₀‖ := by
              rw [show Z₀ = ∑ a, Y a from pottsPinnedZ_eq_sum_erase G q w (W.erase v) hu_in M₀]
              exact sector_sum_norm_ge (by omega) (hih0.2 u hu_in).1 (hih0.2 u hu_in).2
            have hpair : ‖Y c₁‖ + ‖Y c₂‖ ≤ ∑ a : Fin q, ‖Y a‖ := by
              simpa [Finset.sum_pair hceq] using Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ ({c₁, c₂} : Finset (Fin q))) (fun _ _ _ ↦ norm_nonneg _)
            set ζ₁ : ℂ := w * (Y c₁ / Z₀); set ζ₂ : ℂ := w * (Y c₂ / Z₀)
            have hζ_sum : ‖ζ₁‖ + ‖ζ₂‖ ≤ (2 / 5 : ℝ) / d := by
              have hZ0_pos : 0 < ‖Z₀‖ := norm_pos_iff.mpr hih0.1
              have hdiv : (‖Y c₁‖ + ‖Y c₂‖) / ‖Z₀‖ ≤ 8 / 7 :=
                (div_le_iff₀ hZ0_pos).mpr (by linarith)
              calc
                ‖ζ₁‖ + ‖ζ₂‖ = ‖w‖ * ((‖Y c₁‖ + ‖Y c₂‖) / ‖Z₀‖) := by
                  simp only [ζ₁, ζ₂, norm_mul, norm_div]; ring
                _ ≤ ((7 / 20 : ℝ) / d) * (8 / 7) :=
                  mul_le_mul hw.le hdiv (by positivity) (by positivity)
                _ = (2 / 5 : ℝ) / d := by ring
            have h25 : (2 / 5 : ℝ) / d ≤ 2 / 5 := div_le_self (by norm_num) hd_ge1
            have h1ζ1 := abs_arg_one_add_le (show ‖ζ₁‖ ≤ 2 / 5 by linarith [norm_nonneg ζ₂])
            have h1ζ2 := abs_arg_one_add_le (show ‖ζ₂‖ ≤ 2 / 5 by linarith [norm_nonneg ζ₁])
            have hZ1 : pottsPinnedZ G q w (W.erase v) (interp S') =
                pottsPinnedZ G q w (W.erase v) (bumpPinned M₀ u c₂) :=
              pottsPinnedZ_congr G q w (W.erase v) fun x _ a ↦ by
                dsimp only [interp, bumpPinned, M₀]
                by_cases hxu : x = u
                · subst x; simp [huS', huN]
                · have : (x ∈ N \ insert u S') ↔ (x ∈ N \ S') := by
                    simp [Finset.mem_sdiff, Finset.mem_insert, hxu]
                  simp [hxu, this]
            have hZ2 : pottsPinnedZ G q w (W.erase v) (interp (insert u S')) =
                pottsPinnedZ G q w (W.erase v) (bumpPinned M₀ u c₁) :=
              pottsPinnedZ_congr G q w (W.erase v) fun x _ a ↦ by
                dsimp only [interp, bumpPinned, M₀]
                by_cases hxu : x = u
                · subst x; simp [huS']
                · simp [hxu]
            have hstep_u : |(pottsPinnedZ G q w (W.erase v) (interp (insert u S')) /
                pottsPinnedZ G q w (W.erase v) (interp S')).arg| ≤ (2 / 3 : ℝ) / d := by
              have hrat : pottsPinnedZ G q w (W.erase v) (interp (insert u S')) /
                  pottsPinnedZ G q w (W.erase v) (interp S') = (1 + ζ₁) / (1 + ζ₂) := by
                rw [hZ1, hZ2, pottsPinnedZ_bumpPinned G q w (W.erase v) hu_in M₀ c₁,
                  pottsPinnedZ_bumpPinned G q w (W.erase v) hu_in M₀ c₂]
                change (Z₀ + w * Y c₁) / (Z₀ + w * Y c₂) =
                  (1 + w * (Y c₁ / Z₀)) / (1 + w * (Y c₂ / Z₀))
                field_simp [hih0.1]
              have hsum_a : |(1 + ζ₁).arg| + |(1 + ζ₂).arg| ≤ (2 / 3 : ℝ) / d := by
                calc
                  |(1 + ζ₁).arg| + |(1 + ζ₂).arg|
                    ≤ (5 / 3 : ℝ) * ‖ζ₁‖ + (5 / 3 : ℝ) * ‖ζ₂‖ := add_le_add h1ζ1.2 h1ζ2.2
                  _ = (5 / 3 : ℝ) * (‖ζ₁‖ + ‖ζ₂‖) := by ring
                  _ ≤ (5 / 3 : ℝ) * ((2 / 5 : ℝ) / d) := by gcongr
                  _ = (2 / 3 : ℝ) / d := by ring
              have hpi : |(1 + ζ₁).arg| + |(1 + ζ₂).arg| < Real.pi := by
                linarith [div_le_self (show (0 : ℝ) ≤ 2 / 3 by norm_num) hd_ge1, Real.pi_gt_three]
              rw [hrat]
              exact (abs_arg_div_le (fun h ↦ by rw [h, Complex.zero_re] at h1ζ1; linarith)
                (fun h ↦ by rw [h, Complex.zero_re] at h1ζ2; linarith) hpi).trans hsum_a
            have hnz_ins := (ih (W.erase v).card hcard_lt (W.erase v) rfl _ (hS_bd _ hSN)).1
            have hnz_S' := (ih (W.erase v).card hcard_lt (W.erase v) rfl _ (hS_bd _ hS'N)).1
            have hnz_0 := (ih (W.erase v).card hcard_lt (W.erase v) rfl _
              (hS_bd ∅ (Finset.empty_subset N))).1
            have hcard_le : (insert u S').card ≤ d :=
              (Finset.card_le_card hSN).trans (Nat.le_trans (Nat.le_add_right _ _) (hbudget v hv))
            have hsum_le : (2 / 3 : ℝ) / d + (S'.card : ℝ) * ((2 / 3 : ℝ) / d) ≤ 2 / 3 := by
              have hc : ((S'.card : ℝ) + 1) ≤ d := by
                have := hcard_le; rw [Finset.card_insert_of_notMem huS'] at this
                exact_mod_cast this
              calc
                (2 / 3 : ℝ) / d + (S'.card : ℝ) * ((2 / 3 : ℝ) / d)
                  = ((S'.card : ℝ) + 1) * ((2 / 3 : ℝ) / d) := by ring
                _ ≤ (d : ℝ) * ((2 / 3 : ℝ) / d) := by gcongr
                _ = 2 / 3 := by field_simp
            have hmul : pottsPinnedZ G q w (W.erase v) (interp (insert u S')) /
                pottsPinnedZ G q w (W.erase v) (interp ∅) =
                (pottsPinnedZ G q w (W.erase v) (interp (insert u S')) /
                  pottsPinnedZ G q w (W.erase v) (interp S')) *
                (pottsPinnedZ G q w (W.erase v) (interp S') /
                  pottsPinnedZ G q w (W.erase v) (interp ∅)) := by field_simp [hnz_S', hnz_0]
            rw [hmul, Finset.card_insert_of_notMem huS', Nat.cast_add, Nat.cast_one]
            exact (abs_arg_mul_le (div_ne_zero hnz_ins hnz_S') (div_ne_zero hnz_S' hnz_0)
              (by linarith [ihS' hS'N, Real.pi_gt_three])).trans
              (by linarith [ihS' hS'N])
        have hZ_c2 : pottsPinnedZ G q w (W.erase v) (interp ∅) =
            pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₂) :=
          pottsPinnedZ_congr G q w (W.erase v) fun u hu a ↦ by
            simp [interp, updatePinned, N, Finset.mem_inter, Finset.mem_of_mem_erase hu,
              G.mem_neighborFinset]
        have hZ_c1 : pottsPinnedZ G q w (W.erase v) (interp N) =
            pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₁) :=
          pottsPinnedZ_congr G q w (W.erase v) fun u hu a ↦ by
            simp [interp, updatePinned, N, Finset.mem_inter, Finset.mem_of_mem_erase hu,
              G.mem_neighborFinset]
        have hN_rat : |(pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₁) /
            pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₂)).arg| ≤
              (N.card : ℝ) * ((2 / 3 : ℝ) / d) := by
          rw [← hZ_c1, ← hZ_c2]; exact hN_arg N (Finset.Subset.refl N)
        have hM_le : M v c₁ + M v c₂ + N.card ≤ d := by
          have hpair : M v c₁ + M v c₂ ≤ ∑ c : Fin q, M v c := by
            simpa [Finset.sum_pair hceq] using
              Finset.sum_le_sum_of_subset (Finset.subset_univ ({c₁, c₂} : Finset (Fin q)))
                (f := fun c ↦ M v c)
          have hb : N.card + ∑ c : Fin q, M v c ≤ d := hbudget v hv
          omega
        have htot_r : ((M v c₁ : ℝ) + (M v c₂ : ℝ) + (N.card : ℝ)) * ((2 / 3 : ℝ) / d) ≤ 2 / 3 := by
          have hmr : (M v c₁ : ℝ) + (M v c₂ : ℝ) + (N.card : ℝ) ≤ d := by exact_mod_cast hM_le
          calc
            ((M v c₁ : ℝ) + (M v c₂ : ℝ) + (N.card : ℝ)) * ((2 / 3 : ℝ) / d)
              ≤ (d : ℝ) * ((2 / 3 : ℝ) / d) := by gcongr
            _ = 2 / 3 := by field_simp
        have hp1 := abs_arg_pow_le h1w_ne hw_step (M v c₁) (by
          have : (M v c₁ : ℝ) * ((2 / 3 : ℝ) / d) ≤ 2 / 3 := by
            nlinarith [div_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) hd_pos.le]
          linarith [Real.pi_gt_three])
        have hp2 := abs_arg_pow_le h1w_ne hw_step (M v c₂) (by
          have : (M v c₂ : ℝ) * ((2 / 3 : ℝ) / d) ≤ 2 / 3 := by
            nlinarith [div_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) hd_pos.le]
          linarith [Real.pi_gt_three])
        have hp_rat : |(((1 + w) ^ M v c₁) / ((1 + w) ^ M v c₂)).arg| ≤
            ((M v c₁ : ℝ) + (M v c₂ : ℝ)) * ((2 / 3 : ℝ) / d) :=
          (abs_arg_div_le (pow_ne_zero _ h1w_ne) (pow_ne_zero _ h1w_ne) (by
            nlinarith [div_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) hd_pos.le,
              Real.pi_gt_three])).trans (by linarith)
        have hsplit :
            ((1 + w) ^ M v c₁ * pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₁)) /
              ((1 + w) ^ M v c₂ * pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₂)) =
            (((1 + w) ^ M v c₁) / ((1 + w) ^ M v c₂)) *
              (pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₁) /
                pottsPinnedZ G q w (W.erase v) (updatePinned G M v c₂)) := by ring
        rw [hsplit]
        exact (abs_arg_mul_le (div_ne_zero (pow_ne_zero _ h1w_ne) (pow_ne_zero _ h1w_ne))
          (div_ne_zero (ih (W.erase v).card hcard_lt (W.erase v) rfl _ (hupd_bd c₁)).1
            (ih (W.erase v).card hcard_lt (W.erase v) rfl _ (hupd_bd c₂)).1)
          (by linarith [Real.pi_gt_three])).trans (by linarith)
    refine ⟨?_, hbranch⟩
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · rw [pottsPinnedZ_empty]; exact one_ne_zero
    · rw [pottsPinnedZ_eq_sum_erase G q w W hv M]
      have hsec := sector_sum_norm_ge (by omega : 1 ≤ q)
        (hbranch v hv).1 (hbranch v hv).2
      have hpos : 0 < ∑ c : Fin q,
          ‖(1 + w) ^ M v c * pottsPinnedZ G q w (W.erase v) (updatePinned G M v c)‖ :=
        Finset.sum_pos (fun c _ ↦ norm_pos_iff.mpr ((hbranch v hv).1 c))
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact norm_pos_iff.mp (by linarith)

/-- **Lemma 5.7 (Potts half)**: for every finite simple graph `G` of maximum degree at most `d`
(`d ≥ 1`) and every `q ≥ 2`, `Z_{G,q}(β) ≠ 0` whenever `‖β - 1‖ < 0.35 / d`. -/
theorem potts_endpoint_zero_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ d)
    {β : ℂ} (hβ : ‖β - 1‖ < (0.35 : ℝ) / (d : ℝ)) :
    pottsZ G q β ≠ 0 := by
  classical
  have hdeg' : ∀ v : V, (G.neighborFinset v).card ≤ d := fun v ↦ by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]; exact hdeg v
  set w : ℂ := β - 1
  have hw : ‖w‖ < (7 / 20 : ℝ) / (d : ℝ) := by
    rwa [show (0.35 : ℝ) = 7 / 20 by norm_num] at hβ
  have hnz := (potts_angle_induction G hd hq hw Finset.univ (fun _ _ ↦ 0)
    (fun u _ ↦ by simpa using hdeg' u)).1
  have hEq : pottsPinnedZ G q w Finset.univ (fun _ _ ↦ 0) = pottsZ G q β := by
    unfold pottsPinnedZ pottsZ
    rw [show (1 : ℂ) + w = β by dsimp only [w]; ring]
    let eEquiv : ({x : V // x ∈ (Finset.univ : Finset V)} → Fin q) ≃ (V → Fin q) :=
      Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ) (Equiv.refl _)
    refine Fintype.sum_equiv eEquiv _ _ fun σ ↦ ?_
    simp only [pow_zero, Finset.prod_const_one, one_mul]
    congr 1; unfold monoEdgeCountOn; congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, implies_true, true_and, and_true]
    refine and_congr_right fun _ ↦ ?_
    induction e using Sym2.ind with | _ u v => simp [edgeMonoOnSub, isMonoEdge, eEquiv]
  rwa [← hEq]

/-- **Lemma 5.7 (`lem:endpoint-zero-free`)**: combined deterministic zero-freeness near the
trivial endpoints for both the hardcore model (`‖λ‖ < (d - 1)^(d - 1) / d^d`, `d ≥ 2`) and the
`q`-state Potts model (`‖β - 1‖ < 0.35 / d`, `d ≥ 1`, `q ≥ 2`). -/
theorem endpoint_zero_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ d) :
    (∀ lam : ℂ, ‖lam‖ < ((d - 1 : ℝ) ^ (d - 1)) / (d : ℝ) ^ d → hardcoreFugacityZ G lam ≠ 0) ∧
    (∀ q : ℕ, 2 ≤ q → ∀ β : ℂ, ‖β - 1‖ < (0.35 : ℝ) / (d : ℝ) → pottsZ G q β ≠ 0) :=
  ⟨fun _ hlam ↦ hardcore_endpoint_zero_free G hd hdeg hlam,
   fun _ hq _ hβ ↦ potts_endpoint_zero_free G (by omega) hq hdeg hβ⟩

end PottsEndpoint


end Papers.arxiv_2610_40510
