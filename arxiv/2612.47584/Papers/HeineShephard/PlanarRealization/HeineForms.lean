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

public import Papers.HeineShephard.PlanarRealization.Probe
public import Papers.HeineShephard.PlanarRealization.RationalCAD
public import Papers.HeineShephard.PlanarRealization.Reflections

namespace Papers.HeineShephard

/-! # Tarski–Seidenberg over ℚ on arbitrary finite coordinate sets -/

@[expose] public section RationalProjection
noncomputable section
open MvPolynomial
namespace Planar
namespace RationalSigns

variable {σ τ : Type} [Finite σ]

theorem Controlled.projectOne {P : (σ → ℝ) → ℝ → Prop}
    (h : Controlled (fun z : Option σ → ℝ => P (z ∘ some) (z none))) :
    Controlled (fun x => ∃ t, P x t) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let j : Option σ → Fin (n+1) := fun a => a.elim 0 fun i => (e i).succ
  let S := {z : Fin (n+1) → ℝ | P (fun i => z (e i).succ) (z 0)}
  have hS : Controlled (fun z => z ∈ S) := h.reindex j
  convert hS.tail.reindex e.symm using 1
  funext x
  apply propext
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Fin.cons t (x ∘ e.symm), ?_, by simp⟩
    simpa [S] using ht
  · rintro ⟨z, hz, he⟩
    have eqn : (fun i => z (e i).succ) = x := by
      funext i
      simpa [Fin.tail_def] using congrFun he (e i)
    exact ⟨z 0, eqn ▸ (show P (fun i => z (e i).succ) (z 0) from hz)⟩

theorem Controlled.project [Finite τ] {P : (σ → ℝ) → (τ → ℝ) → Prop}
    (h : Controlled (fun z : σ ⊕ τ → ℝ => P (z ∘ Sum.inl) (z ∘ Sum.inr))) :
    Controlled (fun x => ∃ t, P x t) := by
  revert P
  refine Finite.induction_empty_option
    (P := fun τ => ∀ {P : (σ → ℝ) → (τ → ℝ) → Prop},
      Controlled (fun z : σ ⊕ τ → ℝ => P (z ∘ Sum.inl) (z ∘ Sum.inr)) →
      Controlled (fun x => ∃ t, P x t))
    (fun {α β} e ih {P} h => ?_) (fun {P} h => ?_) (fun {α} _ ih {P} h => ?_) τ
  · have he := ih (P := fun x y => P x (y ∘ e.symm))
      (h.reindex (Sum.map id e.symm))
    convert he using 1
    funext x
    exact propext ⟨fun ⟨y, hy⟩ => ⟨y ∘ e, by simpa [Function.comp_def] using hy⟩,
      fun ⟨y, hy⟩ => ⟨_, hy⟩⟩
  · have hp : Controlled (fun x => P x PEmpty.elim) := by
      convert h.reindex (Sum.elim id PEmpty.elim) using 1
      funext x
      exact congrArg (P x) (Subsingleton.elim _ _)
    convert hp using 1
    funext x
    exact propext ⟨fun ⟨y, hy⟩ => (Subsingleton.elim y PEmpty.elim) ▸ hy, fun hy => ⟨_, hy⟩⟩
  · let j : σ ⊕ Option α → Option (σ ⊕ α) :=
      Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)
    let Q (x : σ → ℝ) (y : α → ℝ) (t : ℝ) := P x (fun i => i.elim t y)
    have he : Controlled (fun z : σ ⊕ α → ℝ => ∃ t, Q (z ∘ Sum.inl) (z ∘ Sum.inr) t) := by
      apply Controlled.projectOne
      convert h.reindex j using 1
      funext z
      apply congrArg (P _)
      funext i
      cases i <;> rfl
    convert ih (P := fun x y => ∃ t, Q x y t) he using 1
    funext x
    apply propext
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ some, y none, ?_⟩
      convert hy using 1
      funext i
      cases i <;> rfl
    · rintro ⟨y, t, ht⟩
      exact ⟨_, ht⟩

end RationalSigns

/-- Projection with rational coefficients, variables ranging over ℝ. -/
theorem IsSemialgebraicOverQ.image_comp_inl {σ τ : Type} [Finite σ] [Finite τ]
    {s : Set (σ ⊕ τ → ℝ)} (h : IsSemialgebraicOverQ s) :
    IsSemialgebraicOverQ ((fun z : σ ⊕ τ → ℝ => z ∘ Sum.inl) '' s) := by
  apply RationalSigns.controlled_iff.mp
  have hp := RationalSigns.controlled_iff.mpr h
  let P (x : σ → ℝ) (y : τ → ℝ) := Sum.elim x y ∈ s
  have hc : RationalSigns.Controlled (fun z : σ ⊕ τ → ℝ => P (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
    convert hp using 1
    funext z
    exact congrArg (· ∈ s) (funext fun i => by cases i <;> rfl)
  convert RationalSigns.Controlled.project hc using 1
  funext x
  apply propext
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    convert hz using 1
    funext i
    cases i <;> rfl
  · rintro ⟨y, hy⟩
    exact ⟨Sum.elim x y, hy, rfl⟩

end Planar

end
end RationalProjection

/-! # Polynomial predicates and coordinate projection

This is a small interface to the rational-coefficient projection theorem.
It allows the matrix and vector quantifiers below to be kept in the same
order as in the geometric statement.
-/

@[expose] public section Projection
noncomputable section
open MvPolynomial Papers.HeineShephard.Planar.RationalSigns
namespace Planar.Projection

variable {σ τ ι : Type}

/-- A predicate cuts out a semialgebraic set. -/
def SA (P : (σ → ℝ) → Prop) : Prop := Controlled P

/-- A function is polynomial in the coordinates. -/
def PF (f : (σ → ℝ) → ℝ) : Prop := ∃ p : MvPolynomial σ ℚ, f = fun x => ev x p

theorem PF.coord (i : σ) : PF (fun x => x i) := ⟨MvPolynomial.X i, by simp [ev]⟩
theorem PF.zero : PF (fun _ : σ → ℝ => 0) := ⟨0, by simp⟩
theorem PF.one : PF (fun _ : σ → ℝ => 1) := ⟨1, by simp⟩
theorem PF.four : PF (fun _ : σ → ℝ => 4) := ⟨4, by simp⟩

variable {f g : (σ → ℝ) → ℝ}

theorem PF.neg (hf : PF f) : PF (fun x => -f x) := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨-p, by simp only [map_neg]⟩

theorem PF.mul (hf : PF f) (hg : PF g) : PF (fun x => f x * g x) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  exact ⟨p * q, by simp⟩

theorem PF.sub (hf : PF f) (hg : PF g) : PF (fun x => f x - g x) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  exact ⟨p - q, by simp only [map_sub]⟩

theorem PF.pow (hf : PF f) (k : ℕ) : PF (fun x => f x ^ k) := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p ^ k, by simp⟩

theorem PF.sum [Fintype ι] {u : (σ → ℝ) → ι → ℝ}
    (h : ∀ i, PF fun x => u x i) : PF (fun x => ∑ i, u x i) := by
  unfold PF at h
  choose p hp using h
  refine ⟨∑ i, p i, funext fun x => ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (hp i) x

theorem PF.prod [Fintype ι] {u : (σ → ℝ) → ι → ℝ}
    (h : ∀ i, PF fun x => u x i) : PF (fun x => ∏ i, u x i) := by
  unfold PF at h
  choose p hp using h
  refine ⟨∏ i, p i, funext fun x => ?_⟩
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => congrFun (hp i) x

theorem PF.eq (hf : PF f) (hg : PF g) : SA (fun x => f x = g x) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  apply (Controlled.zero (p-q)).map
  simp only [map_sub, sub_eq_zero]
  exact fun _ _ h => h

theorem PF.le (hf : PF f) (hg : PF g) : SA (fun x => f x ≤ g x) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, rfl⟩ := hg
  apply (Controlled.nonneg (q-p)).map
  simp only [map_sub, sub_nonneg]
  exact fun _ _ h => h

variable {P Q : (σ → ℝ) → Prop}

theorem SA.and (hp : SA P) (hq : SA Q) : SA (fun x => P x ∧ Q x) :=
  Controlled.join hp hq fun _ _ he hf => by rw [he, hf]

theorem SA.not (hp : SA P) : SA (fun x => ¬ P x) := Controlled.map hp fun _ _ he => congrArg Not he

theorem SA.const (p : Prop) : SA (fun _ : σ → ℝ => p) := Controlled.const p

theorem SA.imp (hp : SA P) (hq : SA Q) : SA (fun x => P x → Q x) := by
  simpa only [not_and, not_not] using (hp.and hq.not).not

theorem SA.all [Finite ι] {p : (σ → ℝ) → ι → Prop}
    (h : ∀ i, SA fun x => p x i) : SA (fun x => ∀ i, p x i) := by
  exact (Controlled.finite h).map fun _ _ he => congrArg (fun f : ι → Prop => ∀ i, f i) he

theorem SA.some [Finite ι] {p : (σ → ℝ) → ι → Prop}
    (h : ∀ i, SA fun x => p x i) : SA (fun x => ∃ i, p x i) := by
  exact (Controlled.finite h).map fun _ _ he => congrArg (fun f : ι → Prop => ∃ i, f i) he

variable [Finite σ]

theorem SA.existsVec [Finite τ] {p : (σ → ℝ) → (τ → ℝ) → Prop}
    (h : SA fun z : σ ⊕ τ → ℝ => p (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    SA (fun x => ∃ y, p x y) := by
  exact Controlled.project (P := p) h

theorem SA.forallVec [Finite τ] {p : (σ → ℝ) → (τ → ℝ) → Prop}
    (h : SA fun z : σ ⊕ τ → ℝ => p (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    SA (fun x => ∀ y, p x y) := by
  simpa only [not_exists, not_not] using
    (SA.existsVec (p := fun x y => ¬ p x y) h.not).not

theorem SA.existsReal {p : (σ → ℝ) → ℝ → Prop}
    (h : SA fun z : σ ⊕ Unit → ℝ => p (z ∘ Sum.inl) (z (.inr ()))) :
    SA (fun x => ∃ y, p x y) := by
  have he := SA.existsVec (p := fun x y => p x (y ())) h
  convert he using 1
  funext x
  exact propext ⟨fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩, fun ⟨y, hy⟩ => ⟨y (), hy⟩⟩

theorem SA.existsRows [Finite ι] [Finite τ] {p : (σ → ℝ) → (ι → τ → ℝ) → Prop}
    (h : SA fun z : σ ⊕ (ι × τ) → ℝ =>
      p (z ∘ Sum.inl) (fun i j => z (.inr (i, j)))) :
    SA (fun x => ∃ y, p x y) := by
  have he := SA.existsVec (p := fun x y => p x (Function.curry y)) h
  convert he using 1
  funext x
  exact propext ⟨fun ⟨y, hy⟩ => ⟨Function.uncurry y, hy⟩,
    fun ⟨y, hy⟩ => ⟨Function.curry y, hy⟩⟩

theorem SA.existsMat [Finite ι] [Finite τ] {p : (σ → ℝ) → Matrix ι τ ℝ → Prop}
    (h : SA fun z : σ ⊕ (ι × τ) → ℝ =>
      p (z ∘ Sum.inl) (Matrix.of fun i j => z (.inr (i, j)))) :
    SA (fun x => ∃ y, p x y) := by
  have he := SA.existsRows (p := fun x y => p x (Matrix.of y)) h
  convert he using 1
  funext x
  exact propext ⟨fun ⟨y, hy⟩ => ⟨(fun i j => y i j), hy⟩,
    fun ⟨y, hy⟩ => ⟨Matrix.of y, hy⟩⟩

end Planar.Projection

end
end Projection

/-! # The planar coefficient locus is semialgebraic

The constraints are (3.1)–(3.2) over ℚ with padding. After their projection, a second
projection relates the resulting matrices to the original coefficient
coordinates, by polynomial agreement on the full nonnegative orthant.
-/

@[expose] public section Semialgebraic
noncomputable section
open VolumePolynomials TauCeti
namespace Planar
open Projection

variable {n : ℕ}

theorem orderedGram_projection {σ : Type} [Finite σ] (indices : Fin n → Fin n → σ) :
    SA (fun x : σ → ℝ => OrderedGram (Matrix.of fun i j => x (indices i j))) := by
  unfold OrderedGram
  apply SA.some
  intro split
  apply SA.existsVec
  apply SA.existsVec
  apply SA.existsRows
  apply SA.existsReal
  simp only [Function.comp_apply, Matrix.of_apply]
  refine SA.and ?_ (SA.and ?_ (SA.and ?_ (SA.and ?_ (SA.and ?_ (SA.and ?_
    (SA.and ?_ (SA.and ?_ ?_)))))))
  · exact SA.all fun i => PF.zero.le (PF.coord _)
  · exact SA.all fun k => PF.zero.le (PF.coord _)
  · exact PF.one.neg.le (PF.coord _)
  · exact (PF.coord _).le PF.one
  · apply PF.eq _ PF.one
    exact PF.sum fun k => (PF.coord _).pow _
  · refine SA.all fun k => SA.all fun i => SA.and ?_ ?_
    · exact ((PF.coord _).neg.mul (PF.coord _)).le (PF.coord _)
    · exact (PF.coord _).le ((PF.coord _).mul (PF.coord _))
  · refine SA.all fun k => SA.all fun l => SA.imp (SA.const _) (SA.imp (SA.const _) ?_)
    exact SA.all fun i =>
      ((PF.coord _).mul (PF.coord _)).le ((PF.coord _).mul (PF.coord _))
  · refine SA.all fun i => SA.all fun j => PF.eq (PF.four.mul (PF.coord _))
      (PF.sub ((PF.coord _).mul (PF.coord _)) ?_)
    exact PF.sum fun k => (PF.coord _).mul (PF.coord _)
  · refine SA.all fun i => PF.eq ?_ ((PF.coord _).mul (PF.coord _))
    exact PF.sum fun k => (PF.coord _).mul (PF.coord _)

/-- The coefficient characterization with the auxiliary symmetric matrix
left as an existential variable. Symmetry follows from the Gram identity. -/
theorem planar_mem_iff (hn : 0 < n) (c : Coefficients n 2) :
    c ∈ VolumeLocus n 2 ↔
      ∃ B : Mat n, OrderedGram B ∧
        ∀ t : Vec n, (∀ i, 0 ≤ t i) → evaluate c t = quad B t := by
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨mixedMatrix (toPlane ∘ K), mixedMatrix_gram _ hn, fun t ht =>
      (hK t ht).trans (quad_mixedMatrix _ _ ht).symm⟩
  · rintro ⟨B, hB, h⟩
    obtain ⟨K, hK⟩ := (ordered_gram_criterion hn hB.symm).mpr hB
    exact ⟨K, fun t ht => (h t ht).trans (hK t ht)⟩

theorem planar_semialgebraic_Q (n : ℕ) (hn : 0 < n) :
    IsSemialgebraicOverQ (VolumeLocus n 2) := by
  apply RationalSigns.controlled_iff.mp
  change SA (fun x : Coefficients n 2 => x ∈ VolumeLocus n 2)
  simp_rw [planar_mem_iff hn]
  apply SA.existsMat
  apply SA.and
  · exact orderedGram_projection fun i j => Sum.inr (i, j)
  apply SA.forallVec
  simp only [evaluate, quad, Function.comp_apply, Matrix.of_apply]
  apply SA.imp
  · exact SA.all fun i => PF.zero.le (PF.coord _)
  apply PF.eq
  · refine PF.sum fun α => (PF.coord _).mul ?_
    exact PF.prod fun i => (PF.coord _).pow _
  · exact PF.sum fun i => PF.sum fun j =>
      ((PF.coord _).mul (PF.coord _)).mul (PF.coord _)

theorem planar_semialgebraic (n : ℕ) (hn : 0 < n) : IsSemialgebraic (VolumeLocus n 2) :=
  RationalSigns.semialgebraic (planar_semialgebraic_Q n hn)

end Planar

end
end Semialgebraic

/-! # A finite polynomial sign test on the independent matrix entries

The same finite table works over arbitrary real inputs and at rational inputs
using only rational polynomial evaluation. The table is given existentially.
-/

@[expose] public section Decision
noncomputable section
open MvPolynomial

namespace Planar

variable {σ : Type} {n : ℕ}

theorem sign_at_rat (x : σ → ℚ) (p : MvPolynomial σ ℚ) :
    SignType.sign (RationalSigns.ev ((algebraMap ℚ ℝ) ∘ x) p) =
      SignType.sign (eval x p) := by
  have he : RationalSigns.ev ((algebraMap ℚ ℝ) ∘ x) p =
      (algebraMap ℚ ℝ) (eval x p) := by
    rw [RationalSigns.ev,coe_eval₂Hom,eval₂_eq_eval_map,map_eval]
  rw [he]
  change SignType.sign (↑(eval x p) : ℝ) = SignType.sign (eval x p)
  simp only [sign_apply,Rat.cast_pos,Rat.cast_lt_zero]

/-- Every symmetric matrix of order n is specified by unordered pairs,
including pairs on the diagonal. -/
def symEntries (e : Sym2 (Fin n) ≃ σ) (x : σ → ℝ) : Mat n :=
  Matrix.of fun i j => x (e s(i,j))

theorem symEntries_symm (e : Sym2 (Fin n) ≃ σ) (x : σ → ℝ) : (symEntries e x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [symEntries,Matrix.of_apply,Sym2.eq_swap (a := j) (b := i)]

theorem symEntries_surj (e : Sym2 (Fin n) ≃ σ) {B : Mat n} (hb : B.IsSymm) :
    ∃ x, symEntries e x = B := by
  refine ⟨(Sym2.lift ⟨fun i j => B i j,fun i j => (hb.apply i j).symm⟩) ∘ e.symm,?_⟩
  ext i j
  simp only [symEntries,Matrix.of_apply,Function.comp_apply,Equiv.symm_apply_apply,Sym2.lift_mk]

theorem matrix_sign_table [Finite σ] (hn : 0 < n) (e : Sym2 (Fin n) ≃ σ) :
    ∃ F : Finset (MvPolynomial σ ℚ), ∃ accept : Finset (F → SignType),
      (∀ x : σ → ℝ, IsMixedArea (symEntries e x) ↔
        (fun p : F => SignType.sign (RationalSigns.ev x p.val)) ∈ accept) ∧
      (∀ x : σ → ℚ, IsMixedArea (symEntries e ((algebraMap ℚ ℝ) ∘ x)) ↔
        (fun p : F => SignType.sign (eval x p.val)) ∈ accept) := by
  classical
  have hs : IsSemialgebraicOverQ {x | IsMixedArea (symEntries e x)} := by
    apply RationalSigns.controlled_iff.mp
    simp only [Set.mem_ofPred_eq,ordered_gram_criterion hn (symEntries_symm _ _)]
    exact orderedGram_projection (fun i j => e s(i,j))
  obtain ⟨F,Φ,hΦ⟩ := hs
  let accept := Finset.univ.filter Φ
  have test (x : σ → ℝ) : IsMixedArea (symEntries e x) ↔
      (fun p : F => SignType.sign (RationalSigns.ev x p.val)) ∈ accept := by
    have hh := Set.ext_iff.mp hΦ x
    simpa only [Set.mem_ofPred_eq,RationalSigns.ev,accept, Finset.mem_filter, Finset.mem_univ,
      true_and] using hh
  exact ⟨F,accept,test,fun x => by simp_rw [test,sign_at_rat]⟩

/-- The four-body sign test on the entries alone, following Proposition 3.5. -/
theorem four_sign_table :
    ∃ e : Sym2 (Fin 4) ≃ Fin 10, ∃ F : Finset (MvPolynomial (Fin 10) ℚ),
      ∃ accept : Finset (F → SignType), ∀ x : Fin 10 → ℝ,
        IsMixedArea (symEntries e x) ↔
          (fun p : F => SignType.sign (RationalSigns.ev x p.val)) ∈ accept := by
  have hc : Fintype.card (Sym2 (Fin 4)) = 10 := by rw [Sym2.card,Fintype.card_fin]; decide
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨F,accept,h,_⟩ := matrix_sign_table (by norm_num : 0 < 4) e
  exact ⟨e,F,accept,h⟩

end Planar

end
end Decision

/-! # Projection to the off-diagonal entries, without taking a closure -/

@[expose] public section ProjectionEntries
noncomputable section
open VolumePolynomials TauCeti
namespace Planar
open Projection

variable {n : ℕ} {σ : Type}

/-- Any specified list of mixed areas, with no restriction on the other entries. -/
def entryProjection (p q : σ → Fin n) :=
  {x : σ → ℝ | ∃ K : Tuple n, ∀ i, mixedMatrix K (p i) (q i) = x i}

theorem entryProjection_iff (hn : 0 < n) (p q : σ → Fin n) (x : σ → ℝ) :
    x ∈ entryProjection p q ↔
      ∃ B : Mat n, OrderedGram B ∧ ∀ i, B (p i) (q i) = x i := by
  constructor
  · rintro ⟨K,h⟩
    exact ⟨_,mixedMatrix_gram K hn,h⟩
  · rintro ⟨B,hB,h⟩
    obtain ⟨K,rfl⟩ := hB.realize
    exact ⟨K,h⟩

theorem entryProjection_Q [Finite σ] (hn : 0 < n) (p q : σ → Fin n) :
    IsSemialgebraicOverQ (entryProjection p q) := by
  apply RationalSigns.controlled_iff.mp
  change SA (fun x => x ∈ entryProjection p q)
  simp_rw [entryProjection_iff hn]
  apply SA.existsMat
  apply SA.and
  · exact orderedGram_projection fun i j => Sum.inr (i,j)
  · exact SA.all fun i => (PF.coord _).eq (PF.coord _)

/-- Strict upper-triangular pairs of matrix indices. -/
abbrev AboveDiagonal (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Projection to the entries strictly above the diagonal. -/
def offDiagonalProjection (n : ℕ) :=
  entryProjection (fun p : AboveDiagonal n => p.val.1) (fun p => p.val.2)

theorem offDiagonal_Q (hn : 0 < n) : IsSemialgebraicOverQ (offDiagonalProjection n) :=
  entryProjection_Q hn _ _

theorem offDiagonal_semialgebraic (hn : 0 < n) : IsSemialgebraic (offDiagonalProjection n) :=
  RationalSigns.semialgebraic (offDiagonal_Q hn)

end Planar

end
end ProjectionEntries

/-! # The three linear forms and the realizing zonotope in Corollary 3.4 -/

@[expose] public section Zonotope
noncomputable section
open Matrix Finset MeasureTheory
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarExtrusion
open VolumePolynomials.PlanarCorner

namespace Planar

/-- Three-generator mixed-area matrix with vanishing diagonal and off-diagonal entries one half. -/
def generatorMatrix : Mat 3 := Matrix.of fun i j => if i = j then 0 else 1/2

/-- Two coordinate vectors and their sum as common segment directions. -/
def generators : Fin 3 → Point := ![(1,0),(0,1),(1,1)]

theorem generator_mixed : mixedMatrix (segmentBody ∘ generators) = generatorMatrix := by
  ext i j
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [mixedMatrix_apply,Function.comp_apply,Function.comp_apply,mixedArea_segments]
  fin_cases i <;> fin_cases j <;> norm_num [generatorMatrix,generators,determinant]

variable {m n : ℕ} {B : Mat n} {C : Mat m}

/-- Nonnegative Gram factorization through the three-generator mixed-area matrix. -/
def ThreeForms (B : Mat n) :=
  ∃ V : Matrix (Fin n) (Fin 3) ℝ, (∀ i j, 0 ≤ V i j) ∧ B = gram generatorMatrix V

/-- Zonotope for each row formed from the three fixed segment directions. -/
def zonotope (V : Matrix (Fin n) (Fin 3) ℝ) : Tuple n :=
  fun i => ∑ k, V i k • segmentBody (generators k)

theorem zonotope_mixed {V : Matrix (Fin n) (Fin 3) ℝ} (hv : ∀ i j, 0 ≤ V i j) :
    mixedMatrix (zonotope V) = gram generatorMatrix V := by
  ext i j
  have he := form_eq_mixedArea volume (segmentBody ∘ generators) (V i) (V j) (hv i) (hv j)
  rw [form_apply] at he
  erw [mixedMatrix_apply,gram_apply,pairing_sum,← generator_mixed]
  exact he.symm

theorem ThreeForms.realized (h : ThreeForms B) : Realized B := by
  obtain ⟨V,hv,rfl⟩ := h
  exact ⟨zonotope V,zonotope_mixed hv⟩

theorem ThreeForms.of_gram (h : ThreeForms B) (W : Fin m → Vec n) (hw : ∀ i j, 0 ≤ W i j)
    (he : ∀ i j, C i j = B.toBilin'Aux (W i) (W j)) : ThreeForms C := by
  obtain ⟨V,hv,rfl⟩ := h
  refine ⟨Matrix.of W * V, fun i j => ?_,?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hw i k) (hv k j)
  · erw [show C = gram (gram generatorMatrix V) W from Matrix.ext he,gram_eq,gram_eq,gram_eq]
    change Matrix.of W * (V * generatorMatrix * Vᵀ) * (Matrix.of W)ᵀ =
      (Matrix.of W * V) * generatorMatrix * (Matrix.of W * V)ᵀ
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

theorem ThreeForms.product (u v : Vec n) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i j, B i j = u i * v j + v i * u j) : ThreeForms B := by
  refine ⟨Matrix.of (fun i => ![2*u i,v i,0]),?_,?_⟩
  · intro i j
    fin_cases j
    · exact mul_nonneg (by norm_num) (hu _)
    · exact hv _
    · exact le_rfl
  · ext i j
    erw [h,gram_apply,pairing_sum]
    norm_num [generatorMatrix,Fin.sum_univ_three]
    ring

theorem ThreeForms.reindex (h : ThreeForms B) (φ : Fin m → Fin n) :
    ThreeForms (B.submatrix φ φ) := by
  obtain ⟨V,hv,rfl⟩ := h
  exact ⟨V.submatrix φ id,fun i j => hv _ _,rfl⟩

/-- Linear coefficient of direction j after forming the weighted Minkowski sum. -/
def linearCoeffs (V : Matrix (Fin n) (Fin 3) ℝ) (j : Fin 3) (t : Vec n) := ∑ i, V i j * t i

theorem zonotope_quad (V : Matrix (Fin n) (Fin 3) ℝ) (t : Vec n) :
    quad (gram generatorMatrix V) t = linearCoeffs V 0 t * linearCoeffs V 1 t +
      linearCoeffs V 0 t * linearCoeffs V 2 t + linearCoeffs V 1 t * linearCoeffs V 2 t := by
  erw [quad_bilin,gram_eq]
  have h := pairing_congr (B := generatorMatrix) Vᵀ t t
  rw [transpose_transpose] at h
  change (V * generatorMatrix * Vᵀ).toBilin'Aux t t = _
  rw [h,pairing_sum]
  norm_num [Fin.sum_univ_three,generatorMatrix,mulVec,dotProduct,linearCoeffs]
  ring

end Planar

end
end Zonotope

/-! Three nonnegative forms for hollow matrices and isolated rows. -/

@[expose] public section HollowForms
noncomputable section
open Matrix Finset
namespace Planar

variable {n : ℕ} {B : Mat n} {A : Mat 3}

theorem ThreeForms.star (hb : B.IsSymm) (hn : Nonnegative B) (i : Fin n)
    (hz : ∀ k l, k ≠ i → l ≠ i → B k l = 0) : ThreeForms B := by
  apply ThreeForms.product (unitVec i) (fun k => if k = i then B i i/2 else B i k)
    (unitVec_nonneg i)
  · intro k
    split
    · exact div_nonneg (hn i i) (by norm_num)
    · exact hn _ _
  intro k l
  by_cases hk : k = i <;> by_cases hl : l = i
  · subst k l
    simp [unitVec]
  · subst k
    simp [unitVec,hl]
  · subst l
    simp [unitVec,hk,symm_entry hb k i]
  · simp [unitVec,hk,hl,hz k l hk hl]

theorem ThreeForms.isolated (h : IndexOne B) (hb : B.IsSymm) (hn : Nonnegative B)
    (i : Fin n) (hi : 0 < B i i) (hz : ∀ j, j ≠ i → B i j = 0) : ThreeForms B := by
  apply ThreeForms.star hb hn i
  intro k l hk _
  have hp : 0 < B.toBilin'Aux (unitVec i) (unitVec i) := by rwa [pairing_unitVec]
  have hor : B.toBilin'Aux (unitVec i) (unitVec k) = 0 := by rw [pairing_unitVec,hz k hk]
  simpa only [pairing_unitVec] using h.radical hb hp (hn.units i k).1 hor (unitVec l)

theorem ThreeForms.hollow (hb : A.IsSymm) (hn : Nonnegative A)
    (hz : ∀ i, A i i = 0) : ThreeForms A := by
  rcases (hn 0 1).eq_or_lt with h01|h01
  · apply star hb hn 2
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [symm_entry hb 1 0]
  rcases (hn 0 2).eq_or_lt with h02|h02
  · apply star hb hn 1
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [symm_entry hb 2 0]
  rcases (hn 1 2).eq_or_lt with h12|h12
  · apply star hb hn 0
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all [symm_entry hb 2 1]
  let a := Real.sqrt (2*A 0 1*A 0 2/A 1 2)
  let b := 2*A 0 1/a
  let c := 2*A 0 2/a
  have ha : 0 < a := by unfold a; positivity
  have hx : 0 < b := by unfold b; positivity
  have hy : 0 < c := by unfold c; positivity
  have hab : a*b = 2*A 0 1 := mul_div_cancel₀ _ ha.ne'
  have hac : a*c = 2*A 0 2 := mul_div_cancel₀ _ ha.ne'
  have hbc : b*c = 2*A 1 2 := by
    have ht : a^2 = 2*A 0 1*A 0 2/A 1 2 := Real.sq_sqrt (by positivity)
    unfold b c
    rw [div_mul_div_comm,← sq,ht]
    field_simp
  refine ⟨Matrix.diagonal ![a,b,c],?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply] <;> positivity
  · ext i j
    erw [gram_apply,pairing_sum]
    fin_cases i <;> fin_cases j <;>
      norm_num [generatorMatrix,Fin.sum_univ_three,Matrix.diagonal_apply,hz,
        symm_entry hb 1 0,symm_entry hb 2 0,symm_entry hb 2 1] <;>
      linarith only [hab,hac,hbc]

end Planar

end
end HollowForms

/-! # The explicit three-direction realization in Heine's theorem -/

@[expose] public section HeineForms
noncomputable section
open Matrix Finset

namespace Planar

variable {B : Mat 3}

theorem ThreeForms.index_one (hb : B.IsSymm) (hn : Nonnegative B)
    (h : IndexOne B) : ThreeForms B := by
  classical
  generalize hd : (positiveDiag B).card = d
  induction d using Nat.strong_induction_on generalizing B with
  | ind d ih =>
    by_cases ht : ∀ i, B i i = 0
    · exact ThreeForms.hollow hb hn ht
    obtain ⟨i,hi⟩ := not_forall.mp ht
    have hi' := lt_of_le_of_ne (hn i i) (Ne.symm hi)
    by_cases he : ∃ j, j ≠ i ∧ 0 < B i j
    · obtain ⟨j,hji,hij⟩ := he
      obtain ⟨a,ha,hz,hpos⟩ := h.null_step hb hn i j hi' hij
      let r (k : Fin 3) := if k = i then a else 0
      let V (k : Fin 3) := unitVec k - r k • unitVec j
      let C := gram B V
      have hc : C.IsSymm := gram_symm hb _
      have htt (k) (hk : k ≠ i) : V k = unitVec k := by simp [V,r,hk]
      have hci : C i i = 0 := by simpa only [C,gram_apply,V,r,↓reduceIte] using hz
      have hic (k) : 0 ≤ C i k := by
        by_cases hk : k = i
        · rw [hk,hci]
        rw [show C i k = B.toBilin'Aux (V i) (V k) by rfl,htt k hk]
        simpa only [V,r,↓reduceIte] using hpos k
      have hc' : Nonnegative C := by
        intro k l
        by_cases hk : k = i
        · rw [hk]; exact hic _
        by_cases hl : l = i
        · rw [hl,symm_entry hc]; exact hic _
        rw [show C k l = B.toBilin'Aux (V k) (V l) by rfl, htt k hk,htt l hl,pairing_unitVec]
        exact hn _ _
      have hlt : positiveDiag C ⊂ positiveDiag B := by
        constructor
        · intro k hk
          have hp := (mem_filter.mp hk).2
          have hki : k ≠ i := fun ht => by rw [ht,hci] at hp; exact lt_irrefl _ hp
          rw [show C k k = B.toBilin'Aux (V k) (V k) by rfl,htt k hki,pairing_unitVec] at hp
          exact mem_filter.mpr ⟨mem_univ _,hp⟩
        · intro hh
          have hp := (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i,hi'⟩))).2
          exact (lt_irrefl _) (hci ▸ hp)
      have hr := ih _ ((card_lt_card hlt).trans_eq hd) hc hc' (h.pullback V) rfl
      apply hr.of_gram (fun k => unitVec k + r k • unitVec j)
      · intro k l
        exact add_nonneg (unitVec_nonneg _ _) (mul_nonneg
          (show 0 ≤ r k by unfold r; split <;> first | exact ha.le | exact le_rfl)
            (unitVec_nonneg _ _))
      · intro k l
        simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
          pairing_unitVec,C,gram_apply,V,show r j = 0 by simp [r,hji],zero_smul,sub_zero,
          map_sub,LinearMap.sub_apply]
        ring
    · exact ThreeForms.isolated h hb hn i hi' fun j hj =>
        le_antisymm (not_lt.mp fun hij => he ⟨j,hj,hij⟩) (hn i j)

variable {n : ℕ} {A : Mat n}

theorem three_forms (hs : n ≤ 3) (hb : A.IsSymm) (hn : Nonnegative A) (h : AtMostOnePositive A) :
    ThreeForms A := by
  by_cases hp : 0 < n
  · let φ (i : Fin 3) : Fin n := if hi : i.val < n then ⟨i.val,hi⟩ else ⟨0,hp⟩
    have hφ (i : Fin n) : φ (Fin.castLE hs i) = i := by simp [φ]
    have hf := ThreeForms.index_one (symm_reindex hb φ) (hn.reindex φ)
      (((indexOne_iff hb).mpr h).reindex φ)
    have hh := hf.reindex (Fin.castLE hs)
    have he : (A.submatrix φ φ).submatrix (Fin.castLE hs) (Fin.castLE hs) = A := by
      ext i j
      simp only [Matrix.submatrix_apply,hφ]
    rw [he] at hh
    exact hh
  · have hz : n = 0 := by omega
    subst n
    exact ⟨0,fun i => Fin.elim0 i,Matrix.ext fun i => Fin.elim0 i⟩

theorem heine_forms (hs : n ≤ 3) (hb : A.IsSymm) (hn : Nonnegative A) :
    IsMixedArea A ↔ ThreeForms A :=
  ⟨fun h => three_forms hs hb hn ((heine hs hb hn).mp h),fun h => h.realized.isMixed⟩

theorem heine_zonotope (hs : n ≤ 3) (hb : A.IsSymm) (hn : Nonnegative A) (h : IsMixedArea A) :
    ∃ V : Matrix (Fin n) (Fin 3) ℝ, (∀ i j, 0 ≤ V i j) ∧
      mixedMatrix (zonotope V) = A ∧ ∀ t, quad A t =
        linearCoeffs V 0 t * linearCoeffs V 1 t + linearCoeffs V 0 t * linearCoeffs V 2 t +
          linearCoeffs V 1 t * linearCoeffs V 2 t := by
  obtain ⟨V,hv,rfl⟩ := (heine_forms hs hb hn).mp h
  exact ⟨V,hv,zonotope_mixed hv,zonotope_quad V⟩

end Planar

end
end HeineForms

end Papers.HeineShephard
