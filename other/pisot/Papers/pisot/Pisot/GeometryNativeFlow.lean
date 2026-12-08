/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.TargetDynamics
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

public section

/-! # The continuous real flow on the native geometric suspension -/

open Set
open Papers.pisot.Pisot.Native

namespace Papers.pisot.Pisot.Geometry

variable {alphabetCard : ℕ} [Papers.pisot.Pisot.Native.AlphabetSize alphabetCard]

/-- The translations defined on the native quotient are jointly continuous
in time and tiling. The locally compact real time coordinate allows the
product quotient map to test continuity. -/
@[expose] def nativeSuspensionFlow (σ : Substitution) (ℓ : Letter → ℝ) :
    Flow ℝ (Suspension σ ℓ) where
  toFun := translate σ ℓ
  cont' := by
    let q : Subshift σ × ℝ → Suspension σ ℓ := Quot.mk (roofRelation σ ℓ)
    have hq : Topology.IsQuotientMap q := isQuotientMap_quot_mk
    apply hq.continuous_lift_prod_right
    change Continuous (fun v : ℝ × (Subshift σ × ℝ) ↦ q (v.2.1, v.2.2 + v.1))
    exact hq.continuous.comp (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_fst))
  map_add' := translate_add σ ℓ
  map_zero' := translate_zero σ ℓ

private theorem suspension_step (σ : Substitution) (ℓ : Letter → ℝ) (x : Subshift σ) (t : ℝ) :
    Quot.mk (roofRelation σ ℓ) (x, t) =
      Quot.mk (roofRelation σ ℓ) (shift σ x, t - roof ℓ x) :=
  Quot.sound ⟨rfl, rfl⟩

/-- Every suspension class has a representative whose offset belongs to a
single common compact interval. Each return to the next or previous row
moves the offset by at least the minimum tile length. -/
theorem exists_bounded_suspension_representative (σ : Substitution) (ℓ : Letter → ℝ)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ i, m ≤ ℓ i) (hhi : ∀ i, ℓ i ≤ M)
    (z : Suspension σ ℓ) :
    ∃ (x : Subshift σ) (t : ℝ), t ∈ Icc 0 M ∧ Quot.mk (roofRelation σ ℓ) (x, t) = z := by
  let good (x : Subshift σ) (t : ℝ) :=
    ∃ (y : Subshift σ) (s : ℝ), s ∈ Icc 0 M ∧
      Quot.mk (roofRelation σ ℓ) (y, s) = Quot.mk (roofRelation σ ℓ) (x, t)
  have self (x : Subshift σ) {t : ℝ} (ht : t ∈ Icc 0 M) : good x t := ⟨x, t, ht, rfl⟩
  have forward (n : ℕ) (x : Subshift σ) (t : ℝ) (ht : 0 ≤ t) (hn : t ≤ n * m) : good x t := by
    induction n generalizing x t with
    | zero =>
      exact self x ⟨ht, (by simpa using hn : t ≤ 0) |>.trans (hm.le.trans ((hlo 0).trans (hhi 0)))⟩
    | succ n ih =>
      by_cases h : t ≤ M
      · exact self x ⟨ht, h⟩
      · have hr₁ : m ≤ roof ℓ x := hlo _
        have hr₂ : roof ℓ x ≤ M := hhi _
        have hnext := ih (shift σ x) (t - roof ℓ x) (by linarith)
          (by push_cast at hn; nlinarith)
        obtain ⟨y, s, hs, he⟩ := hnext
        exact ⟨y, s, hs, he.trans (suspension_step σ ℓ x t).symm⟩
  have backward (n : ℕ) (x : Subshift σ) (t : ℝ) (ht : t ≤ M) (hn : -(n * m) ≤ t) : good x t := by
    induction n generalizing x t with
    | zero => exact self x ⟨by simpa using hn, ht⟩
    | succ n ih =>
      by_cases h : 0 ≤ t
      · exact self x ⟨h, ht⟩
      · let y := shiftBy σ (-1) x
        have hy : shift σ y = x := by simp [y, shift, ← shiftBy_add]
        have hr₁ : m ≤ roof ℓ y := hlo _
        have hr₂ : roof ℓ y ≤ M := hhi _
        have hprev := ih y (t + roof ℓ y) (by linarith) (by push_cast at hn; nlinarith)
        obtain ⟨v, s, hs, he⟩ := hprev
        exact ⟨v, s, hs, he.trans (by simpa [hy] using suspension_step σ ℓ y (t + roof ℓ y))⟩
  induction z using Quot.ind with
  | _ v =>
    obtain ⟨x, t⟩ := v
    by_cases ht : 0 ≤ t
    · obtain ⟨n, hn⟩ := exists_lt_nsmul hm t
      exact forward n x t ht (by simpa only [nsmul_eq_mul] using hn.le)
    · obtain ⟨n, hn⟩ := exists_lt_nsmul hm (-t)
      have hM : 0 ≤ M := hm.le.trans ((hlo 0).trans (hhi 0))
      apply backward n x t (le_trans (le_of_not_ge ht) hM)
      simpa only [nsmul_eq_mul] using neg_le.mp hn.le

/-- The native suspension of the compact legal subshift is compact for
every choice of positive letter lengths. -/
theorem compactSpace_nativeSuspension (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) : CompactSpace (Suspension σ ℓ) := by
  let m := Finset.univ.inf' Finset.univ_nonempty ℓ
  let M := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun i _ ↦ hℓ i)
  have hlo (i) : m ≤ ℓ i := Finset.inf'_le _ (Finset.mem_univ i)
  have hhi (i) : ℓ i ≤ M := Finset.le_sup' _ (Finset.mem_univ i)
  let q : Subshift σ × Icc 0 M → Suspension σ ℓ :=
    fun v ↦ Quot.mk (roofRelation σ ℓ) (v.1, v.2.val)
  have hq : Continuous q := (continuous_quot_mk (r := roofRelation σ ℓ)).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  apply Function.Surjective.compactSpace hq
  intro z
  obtain ⟨x, t, ht, hz⟩ := exists_bounded_suspension_representative σ ℓ hm hlo hhi z
  exact ⟨(x, ⟨t, ht⟩), hz⟩


end Papers.pisot.Pisot.Geometry
