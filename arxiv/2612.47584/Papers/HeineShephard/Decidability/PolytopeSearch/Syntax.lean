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

public import PaperLib.ModelTheory.Algebra.IsRealClosed.Decidability

/-!
# Uniform families of ordered-ring formulas

The number of bound variables depends on the discrete input, which includes
a bound on the number of vertices. The formula codes must be computable
*uniformly* in this bound. We use PaperLib's ordered-ring syntax, sentence
encoding and decidability theorem for real closed fields.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.PolytopeSearch
open FirstOrder FirstOrder.Language FirstOrder.OrderedRing

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing Language.orderStructure

/-- A primitive recursive bound-variable count over a discrete input type. -/
structure Context where
  /-- Discrete inputs. -/
  α : Type
  /-- Encoding of the inputs. -/
  [code : Primcodable α]
  /-- Number of available real variables. -/
  count : α → ℕ
  /-- Uniformity in the discrete input. -/
  prim : Primrec count

attribute [instance] Context.code

/-- A discrete input and an assignment of real values to all available variables. -/
structure Point (W : Context) where
  /-- Discrete part. -/
  key : W.α
  /-- Real part. -/
  val : Fin (W.count key) → ℝ

variable {U V W : Context}

/-- Change of discrete parameters together with restriction to the original real variables. -/
def Restriction (f : Point V → Point W) : Prop :=
  ∃ g : V.α → W.α, Primrec g ∧ ∃ h : ∀ a, W.count (g a) ≤ V.count a,
    ∀ a v, f ⟨a, v⟩ = ⟨g a, v ∘ Fin.castLE (h a)⟩

/-- Primitive recursive natural parameter independent of all real variables. -/
def Index (i : Point W → ℕ) : Prop :=
  ∃ g : W.α → ℕ, Primrec g ∧ i = fun p => g p.key

local notation "L" => Language.ring.sum Language.order
local notation "inc" => LHom.onFunction (LHom.sumInl : Language.ring →ᴸ L)
local notation "LE₂" => LHom.onRelation (LHom.sumInr : Language.order →ᴸ L)
  (leSymb : Language.order.Relations 2)

/-- The zero term, with variable scope explicit for computing its code. -/
def zeroTerm {k} : (L).Term (Empty ⊕ Fin k) := .func (inc FirstOrder.Ring.zeroFunc) ![]

/-- Sum constructor at arbitrary scope. -/
def sumTerm {k} (x y : (L).Term (Empty ⊕ Fin k)) : (L).Term (Empty ⊕ Fin k) :=
  .func (inc FirstOrder.Ring.addFunc) ![x, y]

theorem realize_zeroTerm {k} (v : Fin k → ℝ) :
    zeroTerm.realize (Sum.elim Empty.elim v) = 0 := rfl

theorem realize_sumTerm {k} (v : Fin k → ℝ) (x y : (L).Term (Empty ⊕ Fin k)) :
    (sumTerm x y).realize (Sum.elim Empty.elim v) =
      x.realize (Sum.elim Empty.elim v) + y.realize (Sum.elim Empty.elim v) := rfl

/-- A real-valued expression given uniformly by ordered-ring terms. -/
def Scalar (x : Point W → ℝ) : Prop :=
  ∃ t : ∀ a, (L).Term (Empty ⊕ Fin (W.count a)),
    Primrec (fun a => encodeTerm (t a)) ∧
      ∀ a v, (t a).realize (Sum.elim Empty.elim v) = x ⟨a, v⟩

/-- A test given uniformly by ordered-ring formulas. -/
def Test (P : Point W → Prop) : Prop :=
  ∃ φ : ∀ a, (L).BoundedFormula Empty (W.count a),
    Primrec (fun a => encodeBoundedFormula (φ a)) ∧
      ∀ a v, (φ a).Realize Empty.elim v ↔ P ⟨a, v⟩

theorem Restriction.id (W : Context) : Restriction (id : Point W → Point W) :=
  ⟨_root_.id, Primrec.id, fun _ => le_rfl, fun _ _ => rfl⟩

theorem Restriction.comp {f : Point V → Point W} {g : Point U → Point V}
    (hf : Restriction f) (hg : Restriction g) : Restriction (fun q => f (g q)) := by
  obtain ⟨a, ha, h, h₁⟩ := hf
  obtain ⟨b, hb, k, h₂⟩ := hg
  refine ⟨a ∘ b, ha.comp hb, fun i => (h _).trans (k i), ?_⟩
  intro i v
  simp only [h₂, h₁]
  rfl

theorem Index.comp {i : Point W → ℕ} (hi : Index i) {f : Point V → Point W}
    (hf : Restriction f) : Index (fun p => i (f p)) := by
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, _, h⟩ := hf
  refine ⟨a ∘ b, ha.comp hb, ?_⟩
  funext ⟨j, v⟩
  rw [h]
  rfl

theorem Index.const (n : ℕ) : Index (fun _ : Point W => n) :=
  ⟨_, Primrec.const n, rfl⟩

theorem Index.add {i j : Point W → ℕ} (hi : Index i) (hj : Index j) :
    Index (fun p => i p + j p) := by
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, rfl⟩ := hj
  exact ⟨_, Primrec.nat_add.comp ha hb, rfl⟩

theorem Index.succ {i : Point W → ℕ} (hi : Index i) : Index (fun p => i p + 1) :=
  hi.add (.const 1)

theorem Scalar.comp {x : Point W → ℝ} (hx : Scalar x) {f : Point V → Point W}
    (hf : Restriction f) : Scalar (fun p => x (f p)) := by
  obtain ⟨t, ht, he⟩ := hx
  obtain ⟨g, hg, h, hf⟩ := hf
  refine ⟨fun a => (t (g a)).relabel (Sum.map id (Fin.castLE (h a))),
    (ht.comp hg).of_eq (fun a => (encodeTerm_relabel_castLE _ _).symm), ?_⟩
  intro a v
  simp only [hf, ← he, Term.realize_relabel]
  congr 1
  funext i
  cases i <;> rfl

theorem Scalar.coordinate (i : ∀ p : Point W, Fin (W.count p.key))
    (hi : Index fun p => (i p).val) : Scalar (fun p => p.val (i p)) := by
  obtain ⟨g, hg, he⟩ := hi
  have hb (a) : g a < W.count a :=
    (congrFun he ⟨a, 0⟩) ▸ (i ⟨a, 0⟩).isLt
  refine ⟨fun a => oringVarTerm ⟨g a, hb a⟩,
    (primrec_encode_oringVar.comp hg).of_eq (fun a =>
      (encodeTerm_oringVarTerm_eq ⟨g a, hb a⟩).symm), ?_⟩
  intro a v
  rw [realize_oringVarTerm]
  exact congrArg v (Fin.ext (congrFun he ⟨a, v⟩).symm)

theorem Scalar.zero : Scalar (fun _ : Point W => 0) :=
  ⟨fun _ => zeroTerm, Primrec.const (encodeTerm (zeroTerm (k := 0))),
    fun _ _ => realize_zeroTerm _⟩

private def oneTerm {k} : (L).Term (Empty ⊕ Fin k) := .func (inc FirstOrder.Ring.oneFunc) ![]

theorem Scalar.one : Scalar (fun _ : Point W => 1) :=
  ⟨fun _ => oneTerm, Primrec.const (encodeTerm (oneTerm (k := 0))),
    fun _ _ => rfl⟩

theorem Scalar.of_eq {x y : Point W → ℝ} (hx : Scalar x) (h : ∀ p, x p = y p) :
    Scalar y := (funext h) ▸ hx

private theorem pairCode {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => Encodable.encode [f a, g a]) :=
  Primrec.encode.comp (Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (Primrec.const [])))

/-- Code of a binary sum of ordered-ring terms of any common scope. -/
def plusCode (x y : ℕ) : ℕ :=
  funcCode 2 (ComputableLanguage.encodeFunc
    (inc FirstOrder.Ring.addFunc))
    (Encodable.encode [x, y])

theorem plusCode_prim : Primrec₂ plusCode :=
  (primrec_funcCode.comp ((Primrec.const (2, ComputableLanguage.encodeFunc
    (inc FirstOrder.Ring.addFunc))).pair
      (pairCode Primrec.fst Primrec.snd))).to₂

theorem code_add {k} (x y : (L).Term (Empty ⊕ Fin k)) :
    encodeTerm (sumTerm x y) = plusCode (encodeTerm x) (encodeTerm y) := by
  rfl

variable {x y : Point W → ℝ} {P Q : Point W → Prop}

theorem Scalar.add (hx : Scalar x) (hy : Scalar y) :
    Scalar (fun p => x p + y p) := by
  obtain ⟨t, ht, h₁⟩ := hx
  obtain ⟨s, hs, h₂⟩ := hy
  exact ⟨fun a => sumTerm (t a) (s a),
    (plusCode_prim.comp ht hs).of_eq fun _ => (code_add _ _).symm,
    by intros; rw [realize_sumTerm, h₁, h₂]⟩

theorem Scalar.mul (hx : Scalar x) (hy : Scalar y) :
    Scalar (fun p => x p * y p) := by
  obtain ⟨t, ht, h₁⟩ := hx
  obtain ⟨s, hs, h₂⟩ := hy
  refine ⟨fun a => Term.func (inc FirstOrder.Ring.mulFunc) ![t a, s a], ?_, ?_⟩
  · exact primrec_funcCode.comp ((Primrec.const (2, ComputableLanguage.encodeFunc
    (inc FirstOrder.Ring.mulFunc))).pair (pairCode ht hs))
  · intros; dsimp only; rw [← h₁, ← h₂]; rfl

theorem Scalar.neg (hx : Scalar x) : Scalar (fun p => -x p) := by
  obtain ⟨t, ht, h₁⟩ := hx
  refine ⟨fun a => Term.func (inc FirstOrder.Ring.negFunc) ![t a], ?_, ?_⟩
  · exact primrec_funcCode.comp ((Primrec.const (1, ComputableLanguage.encodeFunc
    (inc FirstOrder.Ring.negFunc))).pair
    (Primrec.encode.comp (Primrec.list_cons.comp ht (Primrec.const []))))
  · intros; dsimp only; rw [← h₁]; rfl

theorem Scalar.sub (hx : Scalar x) (hy : Scalar y) :
    Scalar (fun p => x p - y p) := (hx.add hy.neg).of_eq fun _ => (sub_eq_add_neg ..).symm

theorem Scalar.le (hx : Scalar x) (hy : Scalar y) : Test (fun p => x p ≤ y p) := by
  obtain ⟨t, ht, h₁⟩ := hx
  obtain ⟨s, hs, h₂⟩ := hy
  refine ⟨fun a => BoundedFormula.rel LE₂ ![t a, s a], ?_, ?_⟩
  · exact primrec_relCode.comp ((Primrec.const (2, ComputableLanguage.encodeRel
    LE₂)).pair (pairCode ht hs))
  · intros; dsimp only; rw [← h₁, ← h₂]; rfl

theorem Scalar.eq (hx : Scalar x) (hy : Scalar y) : Test (fun p => x p = y p) := by
  obtain ⟨t, ht, h₁⟩ := hx
  obtain ⟨s, hs, h₂⟩ := hy
  exact ⟨fun a => (t a).bdEqual (s a), primrec₂_equalCode.comp ht hs,
    by intros; rw [BoundedFormula.realize_bdEqual, h₁, h₂]⟩

theorem Test.of_iff (hp : Test P) (h : ∀ p, P p ↔ Q p) : Test Q :=
  (funext fun p => propext (h p)) ▸ hp

theorem Test.top : Test (fun _ : Point W => True) :=
  ⟨fun _ => ⊤, Primrec.const topCode, fun _ _ => BoundedFormula.realize_top⟩

theorem Test.not (hp : Test P) : Test (fun p => ¬P p) := by
  obtain ⟨φ, hφ, h⟩ := hp
  exact ⟨fun a => (φ a).not, primrec_negCode.comp hφ,
    by intros; rw [BoundedFormula.realize_not, h]⟩

theorem Test.and (hp : Test P) (hq : Test Q) : Test (fun p => P p ∧ Q p) := by
  obtain ⟨φ, hφ, h⟩ := hp
  obtain ⟨ψ, hψ, k⟩ := hq
  exact ⟨fun a => φ a ⊓ ψ a, primrec₂_andCode.comp hφ hψ,
    by intros; rw [BoundedFormula.realize_inf, h, k]⟩

theorem Test.or (hp : Test P) (hq : Test Q) : Test (fun p => P p ∨ Q p) := by
  obtain ⟨φ, hφ, h⟩ := hp
  obtain ⟨ψ, hψ, k⟩ := hq
  exact ⟨fun a => φ a ⊔ ψ a, primrec₂_orCode.comp hφ hψ,
    by intros; rw [BoundedFormula.realize_sup, h, k]⟩

theorem Test.imp (hp : Test P) (hq : Test Q) : Test (fun p => P p → Q p) :=
  (hp.not.or hq).of_iff fun _ => imp_iff_not_or.symm

theorem Test.iff (hp : Test P) (hq : Test Q) : Test (fun p => P p ↔ Q p) :=
  ((hp.imp hq).and (hq.imp hp)).of_iff fun _ => iff_iff_implies_and_implies.symm

theorem Scalar.lt (hx : Scalar x) (hy : Scalar y) : Test (fun p => x p < y p) :=
  (hy.le hx).not.of_iff fun _ => not_le

/-- Yield a decision procedure when no real variables remain free. -/
theorem Test.decide {α : Type} [Primcodable α] {P : α → Prop}
    (h : Test (W := ⟨α, fun _ => 0, Primrec.const 0⟩) (fun p => P p.key)) :
    ComputablePred P := by
  obtain ⟨φ, hφ, he⟩ := h
  have h := computablePred_realize_real_of_computable_encode (f := φ) hφ.to_comp
  apply h.of_eq
  intro a
  rw [Sentence.Realize, Formula.Realize]
  refine Iff.trans ?_ (he a default)
  apply iff_of_eq
  congr 1 <;> exact Subsingleton.elim _ _

end Papers.HeineShephard.PolytopeSearch

end
