/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StreamFisherThirty
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One phase block per distinct type of device

Index the list by pairs of a device type and a position within that
type. Averaging a type's cross blocks preserves both the total loss
and the total slope. Multiplicity zero is allowed.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open Metrology (jOne jStar)

section Average

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  {V : Submodule ℝ (Mat d)} {X : Mat d} {m : ℕ} {Z : Fin m → Mat d}

lemma average_block (hv : traceless V) (hx : proc V X) (D : Mat d)
    (hz : ∀ j, cross V (Z j)) (hi : ∀ j, (X * Z j).trace.im = 0) :
    ∃ W, cross V W ∧ (X * W).trace.im = 0 ∧
      (m:ℝ)*(1-rp X W) = ∑ j, (1-rp X (Z j)) ∧
      (m:ℝ)*(D * W).trace.im = ∑ j, (D * Z j).trace.im := by
  by_cases hm : m = 0
  · subst m
    have hf := uniform_tester hv
    exact ⟨_,hf.cross_self,by rw [hf.2 _ hx,Complex.one_im],by simp,by simp⟩
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let W := (m:ℝ)⁻¹ • ∑ j, Z j
  have hc : Convex ℝ {Y | cross V Y} := fun _ ha _ hb _ _ h₁ h₂ he =>
    cross.mix ha hb h₁ h₂ he
  have hw : cross V W := by
    have he : (∑ _ : Fin m, (m:ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hm']
    unfold W
    rw [Finset.smul_sum]
    exact hc.sum_mem (fun _ _ => by positivity) he (fun j _ => hz j)
  have he : (m:ℝ) • W = ∑ j, Z j := by
    rw [show W = (m:ℝ)⁻¹ • ∑ j, Z j from rfl,smul_smul,mul_inv_cancel₀ hm',one_smul]
  have ht (A : Mat d) : (m:ℝ) • (A * W).trace = ∑ j, (A * Z j).trace := by
    rw [← trace_smul,← Matrix.mul_smul,he,Matrix.mul_sum,trace_sum]
  have hr := congrArg Complex.re (ht X)
  have hj (A : Mat d) := congrArg Complex.im (ht A)
  simp only [Complex.smul_re,Complex.re_sum,smul_eq_mul] at hr
  simp only [Complex.smul_im,Complex.im_sum,smul_eq_mul] at hj
  refine ⟨W,hw,?_,?_,hj D⟩
  · have h := hj X
    rw [Finset.sum_eq_zero (fun j _ => hi j)] at h
    exact (mul_eq_zero.mp h).resolve_left hm'
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,mul_sub,mul_one]
  exact congrArg (fun a => (m:ℝ)-a) hr

end Average

variable {ι : Type} {n : ι → Type} {k : ι → ℕ}

/-- A sum of finite groups of identical copies, including groups of size zero. -/
abbrev repeated (k : ι → ℕ) {α : ι → Type} (v : ∀ i, α i) : ∀ p : Σ i, Fin (k i), α p.1 :=
  fun p => v p.1

variable [Fintype ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {X D Z : ∀ i, Mat (n i)}

/-- `weightedLoss` is given by `∑ i, (k i:ℝ)*(1-rp (X i) (Z i))`. -/
def weightedLoss (k : ι → ℕ) (X Z : ∀ i, Mat (n i)) :=
  ∑ i, (k i:ℝ)*(1-rp (X i) (Z i))

/-- `weightedSlope` is given by `∑ i, (k i:ℝ)*(D i * Z i).trace.im`. -/
def weightedSlope (k : ι → ℕ) (D Z : ∀ i, Mat (n i)) :=
  ∑ i, (k i:ℝ)*(D i * Z i).trace.im

/-- `weightedSet` is given by `{Z | (∀ i, cross (V i) (Z i)) ∧ (∀ i, (X i * Z i).trace.im = 0) ∧
weightedLoss k X Z ≤ 1/2}`. -/
def weightedSet (k : ι → ℕ) (V : Spaces n) (X : ∀ i, Mat (n i)) : Set (∀ i, Mat (n i)) :=
  {Z | (∀ i, cross (V i) (Z i)) ∧
       (∀ i, (X i * Z i).trace.im = 0) ∧ weightedLoss k X Z ≤ 1/2}

/-- `weightedScore` is given by `(1-weightedLoss k X Z/3)^3 * weightedSlope k D Z`. -/
def weightedScore (k : ι → ℕ) (X D Z : ∀ i, Mat (n i)) :=
  (1-weightedLoss k X Z/3)^3 * weightedSlope k D Z

lemma sum_repeated (k : ι → ℕ) (v : ι → ℝ) :
    (∑ p : Σ i, Fin (k i), v p.1) = ∑ i, (k i:ℝ)*v i := by
  rw [Fintype.sum_sigma]
  simp [nsmul_eq_mul]

omit [∀ i, DecidableEq (n i)] in
lemma loss_repeated (k : ι → ℕ) (X Z : ∀ i, Mat (n i)) :
    listLoss (repeated k X) (repeated k Z) = weightedLoss k X Z :=
  sum_repeated k (fun i => 1-rp (X i) (Z i))

omit [∀ i, DecidableEq (n i)] in
lemma slope_repeated (k : ι → ℕ) (D Z : ∀ i, Mat (n i)) :
    listSlope (repeated k D) (repeated k Z) = weightedSlope k D Z :=
  sum_repeated k (fun i => (D i * Z i).trace.im)

lemma weighted_lift (hz : Z ∈ weightedSet k V X) :
    repeated k Z ∈ phaseSet (repeated k V) (repeated k X) :=
  ⟨fun p => hz.1 p.1,fun p => hz.2.1 p.1,(loss_repeated k X Z).trans_le hz.2.2⟩

variable [∀ i, Nonempty (n i)]

lemma averaged_family (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (D : ∀ i, Mat (n i)) (Y : ∀ i, Fin (k i) → Mat (n i))
    (hc : ∀ i j, cross (V i) (Y i j)) (hi : ∀ i j, (X i * Y i j).trace.im = 0) :
    ∃ Z : ∀ i, Mat (n i), (∀ i, cross (V i) (Z i)) ∧ (∀ i, (X i * Z i).trace.im = 0) ∧
      weightedLoss k X Z = ∑ i, ∑ j, (1-rp (X i) (Y i j)) ∧
      weightedSlope k D Z = ∑ i, ∑ j, (D i * Y i j).trace.im := by
  choose Z hz hr hl hs using fun i => average_block (hv i) (hx i) (D i) (hc i) (hi i)
  exact ⟨Z,hz,hr,Finset.sum_congr rfl fun i _ => hl i,Finset.sum_congr rfl fun i _ => hs i⟩

/-- Every feasible list yields one feasible block per type with both scalar totals unchanged. -/
theorem compress_types (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (D : ∀ i, Mat (n i)) {Y : ∀ p : Σ i, Fin (k i), Mat (n p.1)}
    (hy : Y ∈ phaseSet (repeated k V) (repeated k X)) :
    ∃ Z ∈ weightedSet k V X, weightedLoss k X Z = listLoss (repeated k X) Y ∧
      weightedSlope k D Z = listSlope (repeated k D) Y := by
  obtain ⟨hC,hI,hY⟩ := hy
  let A := fun i (j : Fin (k i)) => Y ⟨i,j⟩
  obtain ⟨Z,hz,hi,hl,hs⟩ := averaged_family hv hx D A
    (fun i j => hC ⟨i,j⟩) (fun i j => hI ⟨i,j⟩)
  have hL : weightedLoss k X Z = listLoss (repeated k X) Y := by
    rw [listLoss,Fintype.sum_sigma]
    exact hl
  refine ⟨Z,⟨hz,hi,hL.trans_le hY⟩,hL,?_⟩
  rw [listSlope,Fintype.sum_sigma]
  exact hs

/-- Exactly the same set of scores, in both directions. -/
theorem grouped_values (k : ι → ℕ) (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (D : ∀ i, Mat (n i)) :
    phaseScore (repeated k X) (repeated k D) '' phaseSet (repeated k V) (repeated k X) =
      weightedScore k X D '' weightedSet k V X := by
  ext t
  constructor
  · rintro ⟨Y,hy,rfl⟩
    obtain ⟨Z,hz,hl,hs⟩ := compress_types hv hx D hy
    exact ⟨Z,hz,by rw [weightedScore,phaseScore,hl,hs]⟩
  rintro ⟨Z,hz,rfl⟩
  exact ⟨_,weighted_lift hz,by rw [weightedScore,phaseScore,loss_repeated,slope_repeated]⟩

/-- The two auxiliary SDP blocks are unchanged by the reduction. -/
theorem grouped_sdp (k : ι → ℕ) (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (D : ∀ i, Mat (n i)) (a b : ℝ) :
    (∃ Y, phaseSDP (repeated k V) (repeated k X) (repeated k D) Y a b) ↔
    ∃ Z ∈ weightedSet k V X, 0 ≤ weightedSlope k D Z ∧ 0 ≤ a ∧ 0 ≤ b ∧
      (!![weightedSlope k D Z,a;a,1-weightedLoss k X Z/3]).PosSemidef ∧
      (!![a,b;b,1-weightedLoss k X Z/3]).PosSemidef := by
  constructor
  · rintro ⟨Y,hy⟩
    obtain ⟨Z,hz,hl,hs⟩ := compress_types hv hx D hy.1
    refine ⟨Z,hz,?_⟩
    rw [hl,hs]
    exact hy.2
  rintro ⟨Z,hz,h⟩
  refine ⟨_,weighted_lift hz,?_⟩
  rw [loss_repeated,slope_repeated]
  exact h

variable [DecidableEq ι] {f : ℝ → ∀ i, Mat (n i)} {l t u : ℝ}

/-- Repeated-type version of the law comparison using only type-level scores. -/
theorem grouped_programs (k : ι → ℕ) (hv : ∀ i, traceless (V i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (V i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    let J := jAll (repeated k V) (repeated k (f t)) (repeated k D)
    let R := sSup (weightedScore k (f t) D '' weightedSet k V (f t))
    max (∑ i, (k i:ℝ) * jOne (V i) (f t i) (D i)) (R^2) ≤ J ∧
      J ≤ 30 * max (∑ i, (k i:ℝ) * jStar (V i) (f t i) (D i)) (R^2) := by
  let g := fun x => repeated k (f x)
  have h : ∀ p, HasDerivAt (fun x => g x p) (repeated k D p) t := fun p => hf p.1
  have h0 := two_programs (V := repeated k V) (f := g)
    (fun p => hv p.1) ht (fun x hx p => hp x hx p.1) h
  have h₁ := sum_repeated k (fun i => jOne (V i) (f t i) (D i))
  have h₂ := sum_repeated k (fun i => jStar (V i) (f t i) (D i))
  dsimp only at h0 ⊢
  rw [law_jAll (repeated k V) (fun p => (hp t ht p.1).1) h] at h0
  rw [← h₁,← h₂,← grouped_values k hv (hp t ht) D]
  exact h0

/-- One local measurement and one phase block per type suffice for the finite designs.
Both are reused unchanged at every occurrence of their type. -/
theorem grouped_design (k : ι → ℕ) (hv : ∀ i, traceless (V i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (V i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    let g := fun x => repeated k (f x)
    let R := sSup (weightedScore k (f t) D '' weightedSet k V (f t))
    let A := ∑ i, (k i:ℝ) * jStar (V i) (f t i) (D i)
    ∃ (G : ∀ i, n i → Mat (n i)) (F Z : ∀ i, Mat (n i))
      (H K : Mat (∀ p : Σ i, Fin (k i), n p.1)),
      (∀ i y, (G i y).PosSemidef) ∧ (∀ i, tester (V i) (∑ y, G i y)) ∧
      (∀ i, Metrology.testerFloor (n i) ≤ ∑ y, G i y) ∧
      Z ∈ weightedSet k V (f t) ∧ weightedScore k (f t) D Z = R ∧
      Parity (repeated k V) (g t) (repeated k D) (repeated k F) (repeated k Z) H K ∧
      lawInformation (independent (repeated k G)) g t = A ∧
      R^2 ≤ lawInformation (bitEffects H K) g t ∧
      jAll (repeated k V) (g t) (repeated k D) ≤ 30 *
        (if R^2 ≤ A then lawInformation (independent (repeated k G)) g t
          else lawInformation (bitEffects H K) g t) := by
  let g := fun x => repeated k (f x)
  let R := sSup (weightedScore k (f t) D '' weightedSet k V (f t))
  let A := ∑ i, (k i:ℝ) * jStar (V i) (f t i) (D i)
  have hp' : ∀ x ∈ Set.Ioo l u, ∀ p, proc (repeated k V p) (g x p) :=
    fun x h p => hp x h p.1
  have hd : ∀ p, HasDerivAt (fun x => g x p) (repeated k D p) t := fun p => hf p.1
  have hv' : ∀ p, traceless (repeated k V p) := fun p => hv p.1
  have hx := hp' t ht
  obtain ⟨G,hG,hg,hfloor,hval,_⟩ := independent_design hv ht hp hf
  have hrec : lawInformation (independent (repeated k G)) g t = A := by
    rw [independent_lawInformation ht hp' hd
      (fun p y => hG p.1 y) (fun p => hg p.1)]
    exact (sum_repeated k (fun i => Metrology.oneFisher (G i) (f t i) (D i))).trans
      (Finset.sum_congr rfl fun i _ => by rw [hval i])
  have hs : IsGreatest (weightedScore k (f t) D '' weightedSet k V (f t)) R := by
    unfold R
    rw [← grouped_values k hv (hp t ht) D]
    exact rSigma_greatest hv' hx (repeated k D)
  obtain ⟨Z,hz,he⟩ := hs.1
  obtain ⟨_,_,_,hD,hr⟩ := curve_data ht hp' hd
  let F := fun i => ∑ y, G i y
  obtain ⟨H,K,h⟩ := realize_phase hx (tangent_hermitian hD) hr
    (F := repeated k F) (fun p => hg p.1) (weighted_lift hz)
  have hbit : R^2 ≤ lawInformation (bitEffects H K) g t := by
    have hl := h.score_le hx
    rw [phaseScore,loss_repeated,slope_repeated] at hl
    rw [lawInformation_eq (fun p => (hx p).1) hd h.test.bit_test.1,← he]
    exact hl
  refine ⟨G,F,Z,H,K,hG,hg,hfloor,hz,he,h,hrec,hbit,?_⟩
  refine (grouped_programs k hv ht hp hf).2.trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  split
  next hs' => rw [max_eq_left hs']; exact hrec.symm.le
  next hs' => rw [max_eq_right (le_of_not_ge hs')]; exact hbit


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
