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

public import Papers.HeineShephard.Decidability.FiniteTest

/-!
# From computable separator heights to a decision algorithm

The input is a full rational array, so it may have negative entries or be
identically zero. The normalization is total. Only the nonnegative, nonzero
branch of the correctness proof uses division by a positive coefficient sum.
-/

@[expose] public section

namespace Papers.HeineShephard.Height

open VolumePolynomials VolumePolynomials.RationalCoefficientNets
open MixedVolume MixedVolume.CoefficientCoding MixedVolume.Represented Finset

variable {n d : ℕ}

/-- A putative height bound is required only on the indicated part of the simplex. -/
def Bounds (n d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ c : MultiIndex n d → ℚ, (∀ i, 0 ≤ c i) → (∑ i, c i) = 1 →
    (fun i => (c i : ℝ)) ∉ VolumeLocus n d →
      ∃ A, HeightLE A (f (denominator c)) ∧ Separates c A

private theorem integral_iff (q : ℚ) :
    (∃ z : ℤ, q = z) ↔ q = (⌈q⌉₊ : ℚ) ∨ 0 - q = (⌈0 - q⌉₊ : ℚ) := by
  constructor
  · rintro ⟨z, rfl⟩
    cases z with
    | ofNat m => left; simp
    | negSucc m =>
      right
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_add_rev, zero_sub, neg_neg]
      rw [← Nat.cast_add_one, Nat.ceil_natCast]
  · rintro (h | h)
    · exact ⟨⌈q⌉₊, by simpa using h⟩
    · exact ⟨-(⌈0 - q⌉₊ : ℤ), by push_cast; linarith⟩

private theorem ceil_test {α : Type} [MixedVolume.Represented.Representation α]
    {f : α → ℚ} (h : Effective f) :
    EffectivePred (fun x => f x = (⌈f x⌉₊ : ℚ)) := by
  have g := (Effective.ceil.comp h).nat
  exact ((EffectivePred.le h g).and (EffectivePred.le g h)).of_eq fun _ => le_antisymm_iff.symm

private theorem effective_clears (n d : ℕ) :
    EffectivePred (fun p : CoRE.Vector n d × ℕ => Clears (CoRE.expand p.1) p.2) := by
  classical
  have he (i : MultiIndex n d) : EffectivePred (fun p : CoRE.Vector n d × ℕ =>
      ∃ z : ℤ, (p.2 : ℚ) * CoRE.expand p.1 i = z) := by
    have h : Effective (fun p : CoRE.Vector n d × ℕ => (p.2 : ℚ) * CoRE.expand p.1 i) :=
      Effective.snd.nat.mul (Primitive.fin_app.effective.comp
        (Effective.fst.pair (Effective.const (coordinateEquiv n d i))))
    exact ((ceil_test h).or (ceil_test ((Effective.const 0).sub h))).of_eq
      fun _ => (integral_iff _).symm
  have h (s : Finset (MultiIndex n d)) :
      EffectivePred (fun p : CoRE.Vector n d × ℕ =>
        ∀ i ∈ s, ∃ z : ℤ, (p.2 : ℚ) * CoRE.expand p.1 i = z) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using (EffectivePred.le (Effective.const (α := CoRE.Vector n d × ℕ) 0)
        (Effective.const 0))
    | @insert i s _ ih => simpa only [Finset.forall_mem_insert] using (he i).and ih
  apply EffectivePred.and ((PrimitivePred.nat_lt (Primitive.const 0) Primitive.snd).effective)
  simpa only [Finset.mem_univ, forall_const] using h univ

theorem effective_denominator (n d : ℕ) :
    Effective (fun v : CoRE.Vector n d => denominator (CoRE.expand v)) := by
  classical
  exact Effective.find (effective_clears n d) (fun v => exists_clears (CoRE.expand v))

/-- Least net stage meeting the prescribed height and denominator accuracy test. -/
noncomputable def stage (n d M D : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_fine n d M D)

private theorem fine_stage (n d M D : ℕ) : Fine n d M D (stage n d M D) := by
  classical
  exact Nat.find_spec (exists_fine n d M D)

private theorem stage_effective (n d : ℕ) :
    Effective (fun p : ℕ × ℕ => stage n d p.1 p.2) := by
  classical
  have h : Effective (fun p : (ℕ × ℕ) × ℕ => budget n d p.2) :=
    (Effective.const _).mul ((Effective.const 3).mul
      ((EffectiveNets.netError_primitive n d d).effective.comp Effective.snd))
  have g : EffectivePred (fun p : (ℕ × ℕ) × ℕ => Fine n d p.1.1 p.1.2 p.2) := by
    refine (EffectivePred.lt h (Effective.const 1)).and ?_
    apply EffectivePred.lt _ (Effective.const 1)
    refine (((Effective.const 3).mul (Effective.fst.comp Effective.fst).nat).mul ?_).mul h
    exact (((Primitive.snd.comp Primitive.fst).nat).pow 2).effective
  exact Effective.find g (fun p => exists_fine n d p.1 p.2)

/-- The normalized input, with division in ℚ. -/
def normal (v : CoRE.Vector n d) : CoRE.Vector n d := fun i => v i / ∑ j, v j

private theorem normal_effective (n d : ℕ) : Effective (@normal n d) := by
  have hp (i : Fin (coordinateCount n d)) : Effective (fun v : CoRE.Vector n d => v i) :=
    Primitive.fin_app.effective.comp (Effective.id.pair (Effective.const i))
  exact Effective.fin_function fun i => (hp i).div (Effective.finite_sum hp)

/-- Test the ball centered at the normalized input at a sufficiently fine scale. -/
noncomputable def ball (f : ℕ → ℕ) (v : CoRE.Vector n d) : CoRE.Certificate n d :=
  let D := denominator (CoRE.expand (normal v))
  let k := stage n d (f D) D
  (normal v, netError n d d k, k)

private theorem ball_effective (n d : ℕ) {f : ℕ → ℕ} (hf : Computable f) :
    Effective (@ball n d f) := by
  have hf' : Effective f := ⟨f, hf, fun _ => rfl⟩
  have hD := (effective_denominator n d).comp (normal_effective n d)
  have hk := (stage_effective n d).comp ((hf'.comp hD).pair hD)
  exact (normal_effective n d).pair
    (((EffectiveNets.netError_primitive n d d).effective.comp hk).pair hk)

private theorem positive_total (hd : 0 < d) {v : CoRE.Vector n d} (hn : CoRE.Nonnegative v)
    (hout : (fun i => (CoRE.expand v i : ℝ)) ∉ VolumeLocus n d) : 0 < ∑ i, v i := by
  by_contra! h
  have he (i : Fin (coordinateCount n d)) : v i = 0 :=
    le_antisymm ((single_le_sum (fun j _ => hn j) (mem_univ i)).trans h) (hn i)
  apply hout
  simpa only [CoRE.expand, he, Rat.cast_zero, Pi.zero_def] using
    (zero_mem_volumeLocus (n := n) hd)

private theorem normal_sum {v : CoRE.Vector n d} (hs : 0 < ∑ i, v i) :
    ∑ i, CoRE.expand (normal v) i = 1 := by
  exact ((coordinateEquiv n d).sum_comp (normal v)).trans (by
    simp only [normal, ← sum_div, div_self hs.ne'])

private theorem normal_outside (hd : 0 < d) {v : CoRE.Vector n d} (hs : 0 < ∑ i, v i)
    (hout : (fun i => (CoRE.expand v i : ℝ)) ∉ VolumeLocus n d) :
    (fun i => (CoRE.expand (normal v) i : ℝ)) ∉ VolumeLocus n d := by
  intro hin
  have hs' : (0 : ℝ) < ((∑ i, v i : ℚ) : ℝ) := by exact_mod_cast hs
  have he : (((∑ i, v i : ℚ) : ℝ) • fun i => (CoRE.expand (normal v) i : ℝ)) =
      (fun i => (CoRE.expand v i : ℝ)) := by
    funext i
    simp only [CoRE.expand, normal, Rat.cast_div, Pi.smul_apply, smul_eq_mul,
      mul_div_cancel₀ _ hs'.ne']
  exact hout (he ▸ smul_mem_volumeLocus hd hin hs'.le)

/-- A single candidate certificate suffices under the height hypothesis. -/
theorem reject_iff (hd : 0 < d) {f : ℕ → ℕ} (h : Bounds n d f) (v : CoRE.Vector n d) :
    CoRE.Reject n d (v, ball f v) ↔ (fun i => (CoRE.expand v i : ℝ)) ∉ VolumeLocus n d := by
  constructor
  · exact fun hr => (CoRE.rejection_iff n d hd v).mpr ⟨_, hr⟩
  intro hout
  by_cases hn : CoRE.Nonnegative v
  · have hs := positive_total hd hn hout
    have hc (i : MultiIndex n d) : 0 ≤ CoRE.expand (normal v) i :=
      div_nonneg (hn _) hs.le
    obtain ⟨A, hA, hsep⟩ := h _ hc (normal_sum hs) (normal_outside hd hs hout)
    have ha : CoRE.Admission n d (ball f v) :=
      (CoRE.admission_iff n d _).mpr
        (admitted_of_separator hc (normal_sum hs) hA hsep (fine_stage _ _ _ _))
    refine Or.inr ⟨ha, ?_⟩
    have hv (i : Fin (coordinateCount n d)) : v i - (∑ j, v j) * (ball f v).1 i = 0 :=
      sub_eq_zero.mpr (mul_div_cancel₀ (v i) hs.ne').symm
    have hr : 0 < (ball f v).2.1 := ha.1
    simp only [CoRE.quadraticValue, hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero, zero_sub, neg_lt_zero]
    positivity
  · exact Or.inl hn

/-- An effective height bound would decide membership for all signed inputs. -/
theorem computable_of_bound (hd : 0 < d) {f : ℕ → ℕ} (hf : Computable f) (h : Bounds n d f) :
    ComputablePred (@CoefficientCoding.Realizable n d) := by
  have he := (CoRE.reject_effective n d).comp (Effective.id.pair (ball_effective n d hf))
  have hm : EffectivePred (fun v : CoRE.Vector n d =>
      (fun i => (CoRE.expand v i : ℝ)) ∈ VolumeLocus n d) :=
    he.not.of_eq fun v => (not_congr (reject_iff hd h v)).trans not_not
  exact hm

end Papers.HeineShephard.Height
