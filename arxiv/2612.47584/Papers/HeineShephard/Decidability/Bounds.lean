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

public import Papers.HeineShephard.Reduction.Radix.Completeness
public import Papers.HeineShephard.VolumePolynomial.BinarySemialgebraic

namespace Papers.HeineShephard

/-! # Bounds in Question 2

Padding by point bodies is an exact computable many-one reduction.
The finite two-body inequalities are primitive-recursively testable on
the same coefficient codes as Theorem 3. -/

@[expose] public section Threshold
noncomputable section
open VolumePolynomials MixedVolume MixedVolume.CoefficientCoding MixedVolume.RationalPrimrec

namespace Arithmetic

/-- Membership of the decoded rational coefficient array in the volume-polynomial locus. -/
def membership (n d : ℕ) (c : ArrayCode n d) : Prop := CoefficientCoding.Realizable c

theorem decode_primrec {n d : ℕ} (i : MultiIndex n d) :
    RationalPrimrec (fun c : ArrayCode n d => rationalDecode c i) :=
  RationalPrimrec.eval.comp (Primrec.fin_app.comp Primrec.id (Primrec.const
    (coordinateEquiv n d i)))

theorem padding_reduction {m n : ℕ} (d : ℕ) (hm : m ≤ n) : membership m d ≤₀ membership n d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨emit,he,hd⟩ := output_program
    (pad_primrec (c := rationalDecode (n := m) (d := d)) decode_primrec k)
  refine ⟨emit,he.to_comp,?_⟩
  intro c
  change realDecode c ∈ VolumeLocus m d ↔ realArray (rationalDecode (emit c)) ∈ _
  rw [hd,pad_cast,pad_iff]
  rfl

section Primitive
variable {α : Type*} [Primcodable α] {f g : α → ℚ}

theorem rational_pos (hf : RationalPrimrec f) :
    PrimrecPred (fun e => 0 < f e) := by
  obtain ⟨c,hc,he⟩ := hf
  apply (Primrec.nat_lt.comp ((Primrec.fst.comp Primrec.snd).comp hc)
    (Primrec.fst.comp hc)).of_eq
  intro e
  rw [← he, RationalCode.eval]
  have hd : (0:ℚ) < RationalCode.denominator (c e) := by
    exact_mod_cast RationalCode.denominator_pos (c e)
  rw [lt_div_iff₀ hd, zero_mul, sub_pos, Nat.cast_lt]

theorem rational_eq (hf : RationalPrimrec f) (hg : RationalPrimrec g) :
    PrimrecPred (fun e => f e = g e) := by
  apply (rational_pos (hf.sub hg).abs).not.of_eq
  intro e
  simp only [abs_pos, not_not, sub_eq_zero]

theorem finite_all {ι : Type*} [Finite ι] {p : α → ι → Prop}
    (h : ∀ i, PrimrecPred (fun e => p e i)) :
    PrimrecPred (fun e => ∀ i, p e i) := by
  let := Fintype.ofFinite ι
  classical
  have h' (s : Finset ι) : PrimrecPred (fun e => ∀ i ∈ s, p e i) := by
    induction s using Finset.induction_on with
    | empty =>
      apply (Primrec.eq.comp (Primrec.const (0:ℕ)) (Primrec.const 0)).of_eq
      intro e
      simp
    | insert a s ha ih =>
      exact ((h a).and ih).of_eq (fun e => by simp)
  exact (h' Finset.univ).of_eq (fun e => by simp)

end Primitive

theorem rational_le {α : Type} [Primcodable α] {u v : α → ℚ}
    (hu : RationalPrimrec u) (hv : RationalPrimrec v) :
    PrimrecPred (fun c => (u c : ℝ) ≤ (v c : ℝ)) := by
  apply (rational_pos (hu.sub hv)).not.of_eq
  intro c
  simp only [sub_pos,not_lt,Rat.cast_le]

theorem binary_coordinate_primrec {d : ℕ} (i : Fin (d + 1)) :
    ∃ u : ArrayCode 2 d → ℚ, RationalPrimrec u ∧
      ∀ c, (u c : ℝ) = binaryNormalizedSequence (realDecode c) i := by
  refine ⟨_,(decode_primrec (binaryIndex d i)).div (const (d.choose i : ℚ)),?_⟩
  intro c
  rw [binaryNormalizedSequence_apply,realDecode,Rat.cast_div,Rat.cast_natCast]

theorem binary_primrec {d : ℕ} (hd : 0 < d) :
    PrimrecPred (membership 2 d) := by
  let v (c : ArrayCode 2 d) (i : Fin (d+1)) := binaryNormalizedSequence (realDecode c) i
  have h₁ : PrimrecPred (fun c => ∀ i, 0 ≤ v c i) := by
    apply finite_all
    intro i
    obtain ⟨u,hu,he⟩ := binary_coordinate_primrec i
    exact (rational_le (const 0) hu).of_eq fun c => by simp [v,he]
  have h₂ : PrimrecPred (fun c => ∀ p : BinaryAdmissiblePair d,
      v c ⟨p.val.1.val-1,by have := p.val.1.isLt;omega⟩ *
        v c ⟨p.val.2.val+1,by have := p.property.2.2;omega⟩ ≤ v c p.val.1 * v c p.val.2) := by
    apply finite_all
    intro p
    obtain ⟨w,hw,hw'⟩ := binary_coordinate_primrec
      (⟨p.val.1.val-1,by have := p.val.1.isLt;omega⟩ : Fin (d+1))
    obtain ⟨x,hx,hx'⟩ := binary_coordinate_primrec
      (⟨p.val.2.val+1,by have := p.property.2.2;omega⟩ : Fin (d+1))
    obtain ⟨y,hy,hy'⟩ := binary_coordinate_primrec p.val.1
    obtain ⟨z,hz,hz'⟩ := binary_coordinate_primrec p.val.2
    apply (rational_le (hw.mul hx) (hy.mul hz)).of_eq
    intro c
    simp only [v,Rat.cast_mul,hw',hx',hy',hz']
  apply (h₁.and h₂).of_eq
  intro c
  rw [membership,CoefficientCoding.Realizable,twoBody_realizable_iff hd]
  change _ ↔ realDecode c ∈ {u | BinarySequences.Criterion d (binaryNormalizedSequence u)}
  rw [binaryCriterion_set_eq]
  simp only [v,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,binaryLeftPolynomial,
    binaryRightPolynomial,MvPolynomial.eval_mul,eval_binaryCoordinatePolynomial]

theorem few_decidable {n d : ℕ} (hn : n ≤ 2) (hd : 0 < d) :
    ComputablePred (membership n d) :=
  ComputablePred.computable_of_manyOneReducible (padding_reduction d hn)
    (binary_primrec hd).computablePred

/-- The first undecidable size is between three and seventeen,
inclusive. At all larger sizes the problem remains undecidable. -/
theorem threshold {d : ℕ} (hd : 3 ≤ d) :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 17 ∧ ∀ n : ℕ, (¬ ComputablePred (membership n d)) ↔ m ≤ n := by
  classical
  have he : ∃ n, ¬ ComputablePred (membership n d) :=
    ⟨17,Radix.many_undecidable le_rfl hd⟩
  let m := Nat.find he
  have hm : ¬ ComputablePred (membership m d) := Nat.find_spec he
  refine ⟨m,?_,Nat.find_min' he (Radix.many_undecidable le_rfl hd),?_⟩
  · by_contra! h
    exact hm (few_decidable (by omega) (by omega))
  intro n
  exact ⟨Nat.find_min' he,fun h hc =>
    hm (ComputablePred.computable_of_manyOneReducible (padding_reduction d h) hc)⟩

theorem question_two_bounds :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 17 ∧ ∀ n : ℕ, (¬ ComputablePred (membership n 3)) ↔ m ≤ n :=
  threshold le_rfl

end Arithmetic

end
end Threshold

/-! The lower bound of Theorem 3 also holds when the input domain
is restricted, in advance, to coefficientwise nonnegative rational arrays.
We send any negative entry to the explicit obstruction x^d + y^d. -/

@[expose] public section Promised
noncomputable section
open VolumePolynomials Machines.Undecidability
open MixedVolume MixedVolume.CoefficientCoding

namespace Arithmetic

/-- Binary form supported only at the two pure degree-d powers. -/
def binaryObstruction (d : ℕ) : RationalArray 2 d :=
  fun α => if (α.val 1).val = 0 ∨ (α.val 1).val = d then 1 else 0

theorem obstruction_value {d i : ℕ} (hi : i ≤ d) :
    binaryNormalizedSequence (realArray (binaryObstruction d)) i =
      (if i = 0 ∨ i = d then (1:ℝ) else 0) / d.choose i := by
  simp [binaryNormalizedSequence,hi,binaryIndex,realArray,binaryObstruction,apply_ite]

theorem obstruction_bad {d : ℕ} (hd : 2 ≤ d) :
    realArray (binaryObstruction d) ∉ VolumeLocus 2 d := by
  intro hc
  have hu := ((twoBody_realizable_iff (by omega) _).mp hc).noInternalZeros
    0 1 d (by omega) (by omega) le_rfl
  rw [obstruction_value (by omega : 0 ≤ d),obstruction_value (le_refl d),
    obstruction_value (by omega : 1 ≤ d)] at hu
  norm_num [show 1 ≠ d by omega] at hu

theorem obstruction_nonnegative (d : ℕ) (i : MultiIndex 2 d) :
    0 ≤ binaryObstruction d i := by unfold binaryObstruction; split <;> norm_num

theorem nonnegative_obstruction {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ bad : NonnegativeArray n d, ¬ membership n d bad.val := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hnn (i) : 0 ≤ pad k (binaryObstruction d) i := by
    exact Finset.sum_nonneg fun j _ => by
      split
      · exact obstruction_nonnegative d j
      · exact le_rfl
  obtain ⟨bad,hb⟩ := nonnegative_input_coverage _ hnn
  refine ⟨bad,?_⟩
  change realArray (rationalDecode bad.val) ∉ VolumeLocus (2+k) d
  rw [hb,pad_cast,pad_iff]
  exact obstruction_bad hd

theorem nonnegative_emission {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    ∃ emit : Nat.Partrec.Code → ArrayCode n d, Primrec emit ∧
      (∀ e, Nonnegative (emit e)) ∧ (∀ e, membership n d (emit e) ↔ ¬ CodeHalts e) := by
  obtain ⟨bad,hb⟩ := nonnegative_obstruction (by omega : 2 ≤ n) (by omega : 2 ≤ d)
  obtain ⟨p,hp,he,_⟩ := Radix.signed_reduction hn hd
  let emit (e : Nat.Partrec.Code) := if Nonnegative (p e) then p e else bad.val
  have hu : Primrec emit :=
    Primrec.ite ((nonnegative_primrec n d).comp hp) hp (Primrec.const _)
  refine ⟨emit,hu,?_,?_⟩
  · intro e
    unfold emit
    split
    · assumption
    · exact bad.property
  intro e
  rw [← he]
  unfold emit
  split
  · exact Iff.rfl
  rename_i h
  exact iff_of_false hb (fun hc => h (realizable_nonnegative hc))

/-- Completeness on the promised input type itself. -/
theorem nonnegative_complete {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    Completeness.CoREComplete (fun c : NonnegativeArray n d => membership n d c.val) := by
  obtain ⟨p,hp,hnn,he⟩ := nonnegative_emission hn hd
  have hu : Primrec (fun e => (⟨p e,hnn e⟩ : NonnegativeArray n d)) :=
    Primrec.subtype_mk hp (hp := nonnegative_primrec n d)
  exact Completeness.complete_of_nonhalting_reduction
    (CoRE.nonnegative_realization_complement_re n d (by omega))
    ⟨_,hu.to_comp,fun e => (he e).symm⟩

theorem no_partial_decider {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    ¬ ∃ decision : ArrayCode n d →. Bool, Partrec decision ∧
      ∀ c, Nonnegative c → ∃ answer : Bool,
        answer ∈ decision c ∧ (answer = true ↔ membership n d c) := by
  obtain ⟨p,hp,hnn,he⟩ := nonnegative_emission hn hd
  exact Completeness.no_partial_decider_on_promise p hp.to_comp hnn he

end Arithmetic

end
end Promised

end Papers.HeineShephard
