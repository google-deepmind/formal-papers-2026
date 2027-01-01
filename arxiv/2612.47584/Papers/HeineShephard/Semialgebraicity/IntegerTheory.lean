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

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.NumberTheory.Diophantine.DPRM
public import Papers.HeineShephard.Semialgebraicity.Classification

/-!
# The consequence of Corollary 6.2

An integer definition without parameters lets us interpret one fixed
Diophantine equation with one free variable. To test it at an input `e`, we
bind that variable to the numeral for `e`. Only the numeral varies. Its code
and the resulting sentence code are primitive recursive in `e`.
-/

@[expose] public section

namespace Papers.HeineShephard

open FirstOrder FirstOrder.Language MvPolynomial Computability

namespace Predicate

variable {ι : Type} [Fintype ι] (P : Set (ι → ℝ))

/-- The ordered field with this single coefficient predicate has a finite language.
The two relation symbols remain distinct when their arities happen to agree. -/
@[instance_reducible]
noncomputable def effectiveLanguage : ComputableLanguage (language P none) := by
  let f : Fin 4 → Σ n, (language P none).Functions n :=
    ![⟨0, .zero⟩, ⟨0, .one⟩, ⟨2, .add⟩, ⟨2, .mul⟩]
  let r : Fin 2 → Σ n, (language P none).Relations n :=
    ![⟨2, .le⟩, ⟨Fintype.card ι, .locus⟩]
  letI : Finite (Σ n, (language P none).Functions n) := Finite.of_surjective f (by
    rintro ⟨_, a⟩
    cases a with
    | zero => exact ⟨0, rfl⟩
    | one => exact ⟨1, rfl⟩
    | add => exact ⟨2, rfl⟩
    | mul => exact ⟨3, rfl⟩
    | unary h => cases h)
  letI : Finite (Σ n, (language P none).Relations n) := Finite.of_surjective r (by
    rintro ⟨_, a⟩
    cases a with
    | le => exact ⟨0, rfl⟩
    | locus => exact ⟨1, rfl⟩)
  exact ComputableLanguage.ofFinite _

private def numeral : ℕ → (language P none).Term (Empty ⊕ Fin 1)
  | 0 => .func .zero Fin.elim0
  | e + 1 => .func .add ![numeral e, .func .one Fin.elim0]

private theorem numeral_realize (v : Empty ⊕ Fin 1 → ℝ) (e : ℕ) :
    (numeral P e).realize v = (e : ℝ) := by
  induction e with
  | zero => exact Nat.cast_zero.symm
  | succ e ih =>
    change (numeral P e).realize v + 1 = _
    rw [ih, Nat.cast_succ]

/-- A sentence in the original language, with a syntactic numeral in place of
the argument. In particular no named real constants are added. -/
private def atNumber (φ : (language P none).Formula (Fin 1)) (e : ℕ) :
    (language P none).Sentence :=
  (((Term.var (Sum.inr 0)).bdEqual (numeral P e)).imp
    (BoundedFormula.relabel Sum.inr φ)).all

private theorem realize_atNumber (φ : (language P none).Formula (Fin 1)) (e : ℕ) :
    (ℝ ⊨ atNumber P φ e) ↔ φ.Realize (fun _ => (e : ℝ)) := by
  have h (v : Fin 0 → ℝ) (x : ℝ) : Fin.snoc v x = fun _ => x := by
    funext j
    fin_cases j
    rfl
  rw [Sentence.Realize, Formula.Realize]
  simp only [atNumber, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, numeral_realize,
    Formula.realize_relabel_sumInr]
  constructor
  · intro hs
    specialize hs (e : ℝ)
    rw [h] at hs
    exact hs rfl
  · intro hs x
    rw [h]
    intro hx
    change x = (e : ℝ) at hx
    rwa [hx]

variable [ComputableLanguage (language P none)]

private theorem numeral_primrec : Primrec (fun e => encodeTerm (numeral P e)) := by
  let c := encodeTerm (L := language P none)
    (Term.func .one Fin.elim0 : (language P none).Term (Empty ⊕ Fin 1))
  let a := ComputableLanguage.encodeFunc (L := language P none) Op.add
  let next (q : ℕ) := funcCode 2 a (Encodable.encode [q, c])
  have hn : Primrec next := primrec_funcCode.comp
    ((Primrec.const (2, a)).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const [c]))))
  apply (Primrec.nat_rec₁ (f := fun _ q => next q)
    (encodeTerm (numeral P 0)) (hn.comp Primrec.snd).to₂).of_eq
  intro e
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg next ih

private theorem sentence_primrec (φ : (language P none).Formula (Fin 1)) :
    Primrec (fun e => encodeSentence (atNumber P φ e)) := by
  unfold atNumber encodeSentence encodeFormula
  simp only [encodeBoundedFormula_all, encodeBoundedFormula_imp, encodeBoundedFormula_bdEqual]
  exact primrec_allCode.comp (primrec₂_impCode.comp
    (primrec₂_equalCode.comp (Primrec.const _) (numeral_primrec P)) (Primrec.const _))

end Predicate

section IntegerTrace

variable {L : Language} [L.Structure ℝ] [FieldDefs L ∅]

private theorem integral_function {σ : Type} (p : MvPolynomial σ ℤ) :
    (∅ : Set ℝ).DefinableFun L (fun x => eval₂ (Int.castRingHom ℝ) x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval₂_C]
    exact Set.DefinableFun.int c
  | add p q hp hq => simpa only [eval₂_add] using Set.DefinableFun.add hp hq
  | mul_X p i hp =>
    have hi : (∅ : Set ℝ).DefinableFun L (fun x : σ → ℝ => x i) :=
      Set.DefinableFun.proj L
    simpa only [eval₂_mul, eval₂_X] using Set.DefinableFun.mul hp hi

private theorem integral_eval {σ : Type} (p : MvPolynomial σ ℤ) (x : σ → ℤ) :
    eval₂ (Int.castRingHom ℝ) (fun i => (x i : ℝ)) p = (eval x p : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [eval₂_C, eval_C]; rfl
  | add p q hp hq => rw [eval₂_add, map_add, Int.cast_add, hp, hq]
  | mul_X p i hp => rw [eval₂_mul, map_mul, eval₂_X, eval_X, hp, Int.cast_mul]

private theorem integer_trace
    (hz : (∅ : Set ℝ).Definable₁ L (Set.range (Int.cast : ℤ → ℝ)))
    {m : ℕ} (p : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    ∃ φ : L.Formula (Fin 1), ∀ e : ℕ, φ.Realize (fun _ => (e : ℝ)) ↔
      ∃ y : Fin m → ℤ, eval (Sum.elim (fun _ => (e : ℤ)) y) p = 0 := by
  let S : Set ((Fin 1 ⊕ Fin m) → ℝ) := {x |
    (∀ i, x (Sum.inr i) ∈ Set.range (Int.cast : ℤ → ℝ)) ∧ eval₂ (Int.castRingHom ℝ) x p = 0}
  have hs : (∅ : Set ℝ).Definable L S := by
    have hg : (∅ : Set ℝ).Definable L
        {x : (Fin 1 ⊕ Fin m) → ℝ | ∀ i, x (Sum.inr i) ∈ Set.range (Int.cast : ℤ → ℝ)} := by
      rw [Set.ofPred_forall]
      exact Set.definable_iInter_of_finite fun i => hz.preimage_comp (fun _ => Sum.inr i)
    exact hg.inter ((integral_function (L := L) p).ofPred_eq Set.DefinableFun.zero)
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp hs.exists_of_finite
  refine ⟨φ, fun e => ?_⟩
  have he (y : Fin m → ℤ) :
      eval₂ (Int.castRingHom ℝ) (Sum.elim (fun _ : Fin 1 => (e : ℝ)) (fun i => (y i : ℝ))) p = 0 ↔
        eval (Sum.elim (fun _ => (e : ℤ)) y) p = 0 := by
    have hu : Sum.elim (fun _ : Fin 1 => (e : ℝ)) (fun i => (y i : ℝ)) =
        fun i => ((Sum.elim (fun _ => (e : ℤ)) y i : ℤ) : ℝ) := by
      funext i
      cases i <;> simp
    rw [hu, integral_eval, Int.cast_eq_zero]
  change (fun _ => (e : ℝ)) ∈ Set.ofPred φ.Realize ↔ _
  rw [← hφ]
  constructor
  · rintro ⟨u, h, hu⟩
    choose y hy using h
    have h' : (fun i => (y i : ℝ)) = u := funext hy
    exact ⟨y, (he y).mp (by rw [h']; exact hu)⟩
  · rintro ⟨y, hy⟩
    exact ⟨fun i => (y i : ℝ), fun i => ⟨y i, rfl⟩, (he y).mpr hy⟩

end IntegerTrace

/-- Every recursively enumerable predicate on ℕ is a trace of a fixed
parameter-free unary formula in the language of Corollary 6.2. -/
theorem numeral_trace {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}
    (hz : (∅ : Set ℝ).Definable₁ (Predicate.language P none) (Set.range (Int.cast : ℤ → ℝ)))
    {p : ℕ → Prop} (hp : REPred p) :
    ∃ φ : (Predicate.language P none).Formula (Fin 1),
      ∀ e : ℕ, φ.Realize (fun _ => (e : ℝ)) ↔ p e := by
  let T : Set (Fin 1 → ℤ) := {v | p (v 0).natAbs}
  have ht : REPred (· ∈ T) := REPred.of_manyOneReducible ⟨fun v => (v 0).natAbs,
    (primrec_int_natAbs.comp (Primrec.fin_app.comp Primrec.id (Primrec.const 0))).to_comp,
    fun _ => Iff.rfl⟩ hp
  obtain ⟨m, q, hq⟩ := isIntDiophantine_iff.mp (rePred_iff_isIntDiophantine.mp ht)
  obtain ⟨φ, hφ⟩ := integer_trace hz q
  exact ⟨φ, fun e => (hφ e).trans (by simpa [T] using (hq (fun _ => (e : ℤ))).symm)⟩

/-- The ordered field expanded by an integer-defining predicate has
undecidable complete theory for every computable coding of the signature. -/
theorem theory_of_integers {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}
    [ComputableLanguage (Predicate.language P none)]
    (hz : (∅ : Set ℝ).Definable₁ (Predicate.language P none) (Set.range (Int.cast : ℤ → ℝ))) :
    ((Predicate.language P none).completeTheory ℝ).IsUndecidable := by
  let H := {c : Nat.Partrec.Code | (c.eval 0).Dom}
  have h : REPred (· ∈ toNat H) :=
    REPred.of_manyOneReducible toNat_manyOneReducible (ComputablePred.halting_problem_re 0)
  obtain ⟨φ, hφ⟩ := numeral_trace hz h
  intro hdec
  have hcodes := (Theory.completeTheory_isDeductivelyClosed ℝ).isDecidable_iff.mp hdec
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_of_manyOneReducible (manyOneReducible_toNat (p := H))
  refine ComputablePred.computable_of_manyOneReducible
    ⟨_, (Predicate.sentence_primrec P φ).to_comp, fun e => ?_⟩ hcodes
  rw [theoryCodes_encodeSentence_iff, mem_completeTheory, Predicate.realize_atNumber, hφ]

/-- The assertion following Corollary 6.2 for the standard real structure. -/
theorem undecidable_theory {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) :
    let P := VolumePolynomials.VolumeLocus n d
    letI := Predicate.effectiveLanguage P
    ((Predicate.language P none).completeTheory ℝ).IsUndecidable := by
  let := Predicate.effectiveLanguage (VolumePolynomials.VolumeLocus n d)
  exact theory_of_integers (predicate_defines_integers hn hd)

end Papers.HeineShephard
