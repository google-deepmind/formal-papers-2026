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

public import Papers.HeineShephard.Decidability.Input.RationalPrimrec
public import Papers.HeineShephard.Effective.GridCorrectness
public import Papers.HeineShephard.Effective.RepresentedSearch
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

namespace Papers.HeineShephard

/- Primitive-recursive sign tests on encoded rational coefficients. -/

@[expose] public section EffectiveSigns

namespace MixedVolume.EffectiveSigns
open RationalCode

/-- Sign detection uses integer comparisons on a denominator-positive code. -/
def Nonnegative (c : Code) : Prop := c.2.1 ≤ c.1

instance (c : Code) : Decidable (Nonnegative c) := inferInstanceAs (Decidable (c.2.1 ≤ c.1))

theorem nonnegative_iff (c : Code) : Nonnegative c ↔ 0 ≤ eval c := by
  have hd : 0 < (denominator c : ℚ) := by exact_mod_cast denominator_pos c
  rw [eval,le_div_iff₀ hd,zero_mul,sub_nonneg]
  exact_mod_cast (Iff.rfl : c.2.1 ≤ c.1 ↔ c.2.1 ≤ c.1)

theorem nonnegative_primrec : PrimrecPred Nonnegative :=
  Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) Primrec.fst

/-- All rational codes in the family represent nonnegative values. -/
def AllNonnegative {n : ℕ} (c : Fin n → Code) : Prop := ∀ i, Nonnegative (c i)

instance {n : ℕ} (c : Fin n → Code) : Decidable (AllNonnegative c) :=
  inferInstanceAs (Decidable (∀ i, Nonnegative (c i)))

theorem allNonnegative_iff {n : ℕ} (c : Fin n → Code) :
    AllNonnegative c ↔ ∀ i, 0 ≤ eval (c i) := by
  simp only [AllNonnegative,nonnegative_iff]

theorem allNonnegative_primrec (n : ℕ) :
    PrimrecPred (AllNonnegative (n := n)) := by
  have hlist : Primrec (fun c : Fin n → Code => List.ofFn c) :=
    Primrec.list_ofFn (fun i => Primrec.fin_app.comp Primrec.id (Primrec.const i))
  have h := (PrimrecPred.forall_mem_list nonnegative_primrec).comp hlist
  exact h.of_eq (fun c => by simp [AllNonnegative])

end MixedVolume.EffectiveSigns

end EffectiveSigns

/-!
# Exact rational inputs

A coefficient array is encoded by a fixed finite vector of triples of natural
numbers. A triple `(a,b,c)` denotes `(a-b)/(c+1)`. Every rational coefficient
array has such a code, and membership depends only on the decoded array.
This is the input representation for the computability statements.
-/

@[expose] public section CoefficientCoding
noncomputable section

namespace MixedVolume.CoefficientCoding

open VolumePolynomials RationalCode

/-- The array contains every ordinary monomial of total degree `d`. -/
def coordinateCount (n d : ℕ) : ℕ := Fintype.card (MultiIndex n d)

/-- Numbering of homogeneous multi-indices by a finite ordinal. -/
def coordinateEquiv (n d : ℕ) : MultiIndex n d ≃ Fin (coordinateCount n d) :=
  Fintype.equivFin _

/-- Rational codes for the entries of a numbered coefficient vector. -/
abbrev ArrayCode (n d : ℕ) := Fin (coordinateCount n d) → RationalCode.Code
/-- Rational coefficient array indexed by homogeneous multi-indices. -/
abbrev RationalArray (n d : ℕ) := MultiIndex n d → ℚ

/-- Decode the numbered rational codes as a homogeneous array. -/
def rationalDecode {n d : ℕ} (c : ArrayCode n d) : RationalArray n d :=
  fun a => RationalCode.eval (c (coordinateEquiv n d a))

/-- Real coefficient array obtained by casting the decoded rational entries. -/
def realDecode {n d : ℕ} (c : ArrayCode n d) : Coefficients n d :=
  fun a => (rationalDecode c a : ℝ)

/-- The real array represented by these codes belongs to the volume-polynomial locus. -/
def Realizable {n d : ℕ} (c : ArrayCode n d) : Prop :=
  realDecode c ∈ VolumeLocus n d

/-- All encoded coefficients have nonnegative rational value. -/
def Nonnegative {n d : ℕ} (c : ArrayCode n d) : Prop :=
  EffectiveSigns.AllNonnegative c

instance {n d : ℕ} : DecidablePred (Nonnegative (n := n) (d := d)) :=
  fun c => inferInstanceAs (Decidable (EffectiveSigns.AllNonnegative c))

theorem nonnegative_primrec (n d : ℕ) :
    PrimrecPred (Nonnegative (n := n) (d := d)) :=
  EffectiveSigns.allNonnegative_primrec (coordinateCount n d)

/-- The restricted decision problem genuinely has only nonnegative inputs. -/
abbrev NonnegativeArray (n d : ℕ) := {c : ArrayCode n d // Nonnegative c}

instance (n d : ℕ) : Primcodable (NonnegativeArray n d) :=
  Primcodable.subtype (nonnegative_primrec n d)

theorem nonnegative_val_primrec (n d : ℕ) :
    Primrec (Subtype.val : NonnegativeArray n d → ArrayCode n d) :=
  Primrec.subtypeVal (hp := nonnegative_primrec n d)

/-- There is no restriction on the rational arrays represented by the input. -/
theorem rationalDecode_surjective (n d : ℕ) :
    Function.Surjective (rationalDecode (n := n) (d := d)) := by
  intro a
  choose c hc using (fun i => RationalCode.eval_surjective (a i))
  refine ⟨fun i => c ((coordinateEquiv n d).symm i),?_⟩
  funext i
  simpa only [rationalDecode,Equiv.symm_apply_apply] using hc i

theorem nonnegative_iff {n d : ℕ} (c : ArrayCode n d) :
    Nonnegative c ↔ ∀ a, 0 ≤ rationalDecode c a := by
  rw [Nonnegative,EffectiveSigns.allNonnegative_iff]
  constructor
  · intro h a; exact h _
  · intro h i
    simpa only [rationalDecode,Equiv.apply_symm_apply] using h ((coordinateEquiv n d).symm i)

/-- The restricted input type represents every coefficientwise nonnegative
rational array, without a bound on entries or denominators. -/
theorem nonnegative_input_coverage {n d : ℕ} (a : RationalArray n d)
    (ha : ∀ i, 0 ≤ a i) :
    ∃ c : NonnegativeArray n d, rationalDecode c.val = a := by
  obtain ⟨c,hc⟩ := rationalDecode_surjective n d a
  refine ⟨⟨c,(nonnegative_iff c).mpr ?_⟩,hc⟩
  simpa only [hc] using ha

theorem realizable_nonnegative {n d : ℕ} {c : ArrayCode n d}
    (hc : Realizable c) : Nonnegative c := by
  rw [nonnegative_iff]
  intro a
  have h := volumeLocus_coefficients_nonnegative hc a
  change (0 : ℝ) ≤ (rationalDecode c a : ℝ) at h
  exact_mod_cast h

theorem membership_ext {n d : ℕ} {c e : ArrayCode n d}
    (h : rationalDecode c = rationalDecode e) : Realizable c ↔ Realizable e := by
  have hh : realDecode c = realDecode e := by ext i; simp [realDecode,h]
  simp only [Realizable,hh]

/-- Pointwise effective rational values assemble into one program emitting the
entire ordinary coefficient array, with its full decoding theorem. -/
theorem output_program {α : Type*} [Primcodable α] {n d : ℕ}
    {f : α → RationalArray n d}
    (hf : ∀ i, RationalPrimrec (fun x => f x i)) :
    ∃ emit : α → ArrayCode n d, Primrec emit ∧ ∀ x, rationalDecode (emit x) = f x := by
  obtain ⟨emit,he,hd⟩ := RationalPrimrec.finite_output
    (fun i : Fin (coordinateCount n d) => hf ((coordinateEquiv n d).symm i))
  refine ⟨emit,he,?_⟩
  intro x
  funext i
  simpa only [rationalDecode,Equiv.symm_apply_apply] using hd x (coordinateEquiv n d i)

end MixedVolume.CoefficientCoding

end

end CoefficientCoding

section EffectiveNets

/-! Actual computability of the finite rational coefficient nets.

The terminating sample search is the same `Nat.find` used in the geometric
construction. The equalities in the preceding modules identify every finite
list operation with its dimension-indexed geometric counterpart. The result
therefore computes the existing model, without a replacement assumption.
-/

@[expose] public section
open scoped BigOperators

namespace MixedVolume.Represented.Effective

theorem ceil : Effective (Nat.ceil : ℚ → ℕ) := by
  have hp : EffectivePred (fun p : ℚ × ℕ => p.1 ≤ (p.2 : ℚ)) :=
    EffectivePred.le fst snd.nat
  have he (q : ℚ) : ∃ k : ℕ, q ≤ (k : ℚ) := ⟨⌈q⌉₊,Nat.le_ceil q⟩
  apply (find hp he).of_eq
  intro q
  apply Nat.le_antisymm
  · exact Nat.find_min' (he q) (Nat.le_ceil q)
  · exact Nat.ceil_le.mpr (Nat.find_spec (he q))

end MixedVolume.Represented.Effective

namespace MixedVolume.EffectiveNets
open VolumePolynomials Represented CoefficientCoding

theorem radiusBound_primitive (d : ℕ) : Primitive (@RationalHulls.radiusBound d) := by
  apply Primitive.list_sum
  apply Primitive.list_map
    (g := fun p : List (Fin d → ℚ) × (Fin d → ℚ) => ∑ i, |p.2 i|) Primitive.id
  apply Primitive.finite_sum
  intro i
  exact (Primitive.fin_app.comp (Primitive.snd.pair (Primitive.const i))).abs

theorem integerRadius_effective (d : ℕ) : Effective (@RationalHulls.integerRadius d) :=
  Effective.ceil.comp (radiusBound_primitive d).effective

theorem hullBoxVolume_effective (d : ℕ) (outer : Bool) :
    Effective (fun p : List (Fin d → ℚ) × ℕ =>
      if outer then RationalElimination.upperVolume (RationalElimination.hullHalfspaces p.1.get)
        (RationalHulls.integerRadius p.1) p.2
      else RationalElimination.lowerVolume (RationalElimination.hullHalfspaces p.1.get)
        (RationalHulls.integerRadius p.1) p.2) := by
  have hh : Effective (fun p : List (Fin d → ℚ) × ℕ =>
      EffectiveElimination.hullHalfspaces d p.1) :=
    (EffectiveElimination.hullHalfspaces_primitive d).effective.comp Effective.fst
  have hr : Effective (fun p : List (Fin d → ℚ) × ℕ =>
      RationalHulls.integerRadius p.1) := (integerRadius_effective d).comp Effective.fst
  have h := (EffectiveGrids.boxVolume_primitive d outer).effective.comp
    (hh.pair (hr.pair Effective.snd))
  exact h.of_eq fun p => by
    rw [EliminationCorrectness.hullHalfspaces_pack,GridCorrectness.boxVolume_pack]

theorem tolerance_primitive : Primitive RationalCoefficientNets.samplingTolerance :=
  (Primitive.const (1 : ℚ)).div (Primitive.id.nat.add (Primitive.const 1))

theorem sample_effective (d : ℕ) :
    Effective (fun p : List (Fin d → ℚ) × ℕ =>
      RationalHulls.approximateHullVolume p.1 (RationalCoefficientNets.samplingTolerance p.2)
        (RationalCoefficientNets.samplingTolerance_pos p.2)) := by
  let P : (List (Fin d → ℚ) × ℕ) × ℕ → Prop := fun p =>
    RationalElimination.upperVolume (RationalElimination.hullHalfspaces p.1.1.get)
      (RationalHulls.integerRadius p.1.1) p.2 -
    RationalElimination.lowerVolume (RationalElimination.hullHalfspaces p.1.1.get)
      (RationalHulls.integerRadius p.1.1) p.2 <
      RationalCoefficientNets.samplingTolerance p.1.2
  have hupper := (hullBoxVolume_effective d true).of_eq
    (g := fun p : List (Fin d → ℚ) × ℕ =>
      RationalElimination.upperVolume (RationalElimination.hullHalfspaces p.1.get)
        (RationalHulls.integerRadius p.1) p.2)
    (fun _ => ite_eq_left rfl)
  have hlower := (hullBoxVolume_effective d false).of_eq
    (g := fun p : List (Fin d → ℚ) × ℕ =>
      RationalElimination.lowerVolume (RationalElimination.hullHalfspaces p.1.get)
        (RationalHulls.integerRadius p.1) p.2)
    (fun _ => ite_eq_right (by decide))
  have hargs : Effective (fun x : (List (Fin d → ℚ) × ℕ) × ℕ =>
      (x.1.1,x.2)) :=
    ((Effective.fst (α := List (Fin d → ℚ)) (β := ℕ)).comp
      (Effective.fst (α := List (Fin d → ℚ) × ℕ) (β := ℕ))).pair Effective.snd
  have hgap := (hupper.comp hargs).sub (hlower.comp hargs)
  have htolerance := tolerance_primitive.effective.comp
    ((Effective.snd (α := List (Fin d → ℚ)) (β := ℕ)).comp
      (Effective.fst (α := List (Fin d → ℚ) × ℕ) (β := ℕ)))
  have hP : EffectivePred P :=
    (EffectivePred.lt hgap htolerance).of_eq (q := P) (fun _ => Iff.rfl)
  have he (p : List (Fin d → ℚ) × ℕ) : ∃ j, P (p,j) :=
    RationalElimination.exists_gap_lt (RationalElimination.hullHalfspaces p.1.get)
      (RationalHulls.integerRadius p.1)
      (by
        rw [RationalHulls.halfspaces_solution_eq_hull]
        exact RationalHulls.hull_subset_ambient p.1)
      (RationalCoefficientNets.samplingTolerance p.2)
        (RationalCoefficientNets.samplingTolerance_pos p.2)
  have hj := Effective.find hP he
  have h := hlower.comp (Effective.fst.pair hj)
  exact h.of_eq fun p => rfl

theorem weightedVertices_primitive (n d : ℕ) (t : Fin n → ℚ) :
    Primitive (fun L : Fin n → List (Fin d → ℚ) => RationalHulls.weightedVertices L t) := by
  have h : Primitive (fun L : Fin n → List (Fin d → ℚ) =>
      (EffectiveGrids.selections L).map (fun f => ∑ i, t i • f i)) := by
    apply Primitive.list_map
      (g := fun p : (Fin n → List (Fin d → ℚ)) × (Fin n → Fin d → ℚ) =>
        ∑ i, t i • p.2 i) (EffectiveGrids.selections_primitive n)
    apply Primitive.fin_function
    intro j
    apply (Primitive.finite_sum (fun i =>
      (Primitive.const (t i)).mul
        (Primitive.fin_app.comp
          ((Primitive.fin_app.comp (Primitive.snd.pair (Primitive.const i))).pair
            (Primitive.const j))))).of_eq
    intro x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact h.of_eq fun _ => by rw [GridCorrectness.selections_eq]; rfl

theorem coefficient_effective (n d : ℕ) (a : MultiIndex n d) :
    Effective (fun p : (Fin n → List (Fin d → ℚ)) × ℕ =>
      RationalHulls.approximateCoefficients p.1 (RationalCoefficientNets.samplingTolerance p.2)
        (RationalCoefficientNets.samplingTolerance_pos p.2) a) := by
  have hweights (j : Fin (interpolationSize n d)) :=
    (weightedVertices_primitive n d (interpolationWeight j)).effective.comp
      (Effective.fst (α := Fin n → List (Fin d → ℚ)) (β := ℕ))
  have hsamples (j : Fin (interpolationSize n d)) :=
    (sample_effective d).comp ((hweights j).pair
      (Effective.snd (α := Fin n → List (Fin d → ℚ)) (β := ℕ)))
  have hsum := Effective.finite_sum (fun j : Fin (interpolationSize n d) =>
    (Effective.const (coefficientExtractionWeight a j)).mul (hsamples j))
  exact hsum.of_eq
    (g := fun p : (Fin n → List (Fin d → ℚ)) × ℕ =>
      RationalHulls.approximateCoefficients p.1 (RationalCoefficientNets.samplingTolerance p.2)
        (RationalCoefficientNets.samplingTolerance_pos p.2) a)
    (fun _ => rfl)

/-- Finite list of rational coefficient approximations from candidate tuples of grid hulls. -/
noncomputable def netList (n d R k : ℕ) : List (Fin (coordinateCount n d) → ℚ) :=
  (RationalHulls.candidateTuples n d R (RationalCoefficientNets.resolution n d k)).map
    (fun L i => RationalHulls.approximateCoefficients L
      (RationalCoefficientNets.samplingTolerance k)
      (RationalCoefficientNets.samplingTolerance_pos k) ((coordinateEquiv n d).symm i))

theorem netList_effective (n d R : ℕ) : Effective (netList n d R) := by
  have hres : Primitive (RationalCoefficientNets.resolution n d) :=
    Primitive.nat_mul (Primitive.const (RationalCoefficientNets.gridMultiplier n d))
      (Primitive.nat_add Primitive.id (Primitive.const 1))
  have hc : Primitive (fun k =>
      RationalHulls.candidateTuples n d R (RationalCoefficientNets.resolution n d k)) :=
    ((EffectiveGrids.candidateTuples_primitive n d R).comp hres).of_eq
      (fun k => GridCorrectness.candidateTuples_eq n d R _)
  have hswap := (Effective.snd (α := ℕ) (β := Fin n → List (Fin d → ℚ))).pair
    (Effective.fst (α := ℕ) (β := Fin n → List (Fin d → ℚ)))
  have heach (i : Fin (coordinateCount n d)) :=
    (coefficient_effective n d ((coordinateEquiv n d).symm i)).comp hswap
  have hg := Effective.fin_function heach
  have hmap := Effective.list_map hc.effective hg
  exact hmap.of_eq (g := netList n d R) (fun _ => rfl)

theorem mem_netList_iff (n d R k : ℕ) (q : Fin (coordinateCount n d) → ℚ) :
    q ∈ netList n d R k ↔
      (fun a => q (coordinateEquiv n d a)) ∈ RationalCoefficientNets.coefficientNet n d R k := by
  simp only [netList,RationalCoefficientNets.coefficientNet,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨L,hL,rfl⟩
    exact ⟨L,hL,by funext a; simp⟩
  · rintro ⟨L,hL,hq⟩
    refine ⟨L,hL,?_⟩
    funext i
    simpa only [Equiv.apply_symm_apply] using congrFun hq ((coordinateEquiv n d).symm i)

theorem netError_primitive (n d R : ℕ) : Primitive (RationalCoefficientNets.netError n d R) :=
  ((Primitive.const (((Fintype.card (MultiIndex n d) : ℚ)+1) *
    RationalCoefficientNets.coordinateBudget n d R))).mul tolerance_primitive

end MixedVolume.EffectiveNets

end

end EffectiveNets

end Papers.HeineShephard
