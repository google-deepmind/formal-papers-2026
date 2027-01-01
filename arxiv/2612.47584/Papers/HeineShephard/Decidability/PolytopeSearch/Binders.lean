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

public import Papers.HeineShephard.Decidability.PolytopeSearch.Ranges
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Quantifying over real arrays

A block of real variables has a primitive recursive size. Existential
quantification over the block appends its entries after the current context,
so earlier coordinates retain their indices.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.PolytopeSearch
open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing Language.orderStructure
local notation "L" => Language.ring.sum Language.order

variable {V W : Context} {m : Point W → ℕ} {ι : Type}

private def bindBlock {k} : (n : ℕ) → (L).BoundedFormula Empty (k + n) →
    (L).BoundedFormula Empty k
  | 0, φ => φ
  | n + 1, φ => bindBlock n φ.ex

private theorem realize_bindBlock {k} (v : Fin k → ℝ) (n)
    (φ : (L).BoundedFormula Empty (k + n)) :
    (bindBlock n φ).Realize Empty.elim v ↔
      ∃ w : Fin n → ℝ, φ.Realize Empty.elim (Fin.append v w) := by
  induction n with
  | zero =>
    rw [bindBlock]
    exact ⟨fun h => ⟨Fin.elim0, by rwa [Fin.append_elim0]⟩,
      by rintro ⟨w, hw⟩; rwa [Fin.append_right_nil _ _ rfl] at hw⟩
  | succ n ih =>
    rw [bindBlock, ih]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨x, hx⟩ := BoundedFormula.realize_ex.mp hw
      exact ⟨Fin.snoc w x, by rwa [Fin.append_snoc]⟩
    · rintro ⟨w, hw⟩
      refine ⟨Fin.init w, BoundedFormula.realize_ex.mpr ⟨w (Fin.last n), ?_⟩⟩
      rwa [← Fin.append_snoc, Fin.snoc_init_self]

private theorem code_bindBlock {k} (n) (φ : (L).BoundedFormula Empty (k + n)) :
    encodeBoundedFormula (bindBlock n φ) =
      Nat.rec (motive := fun _ => ℕ) (encodeBoundedFormula φ) (fun _ q => exCode q) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (x : ℕ) :
        Nat.rec (motive := fun _ => ℕ) (exCode x) (fun _ q => exCode q) n =
          exCode (Nat.rec (motive := fun _ => ℕ) x (fun _ q => exCode q) n) := by
      clear φ ih
      induction n with
      | zero => rfl
      | succ _ e => exact congrArg exCode e
    rw [bindBlock, ih, encodeBoundedFormula_ex, h]

/-- Coordinates that remain available under any extension of the input. -/
def Block (x : ∀ p : Point W, Fin (m p) → ℝ) : Prop :=
  ∀ {V} {f : Point V → Point W}, Restriction f → ∀ i : ∀ p, Fin (m (f p)),
    Index (fun p => (i p).val) → Scalar (fun p => x (f p) (i p))

/-- A fixed collection of blocks of a common input-dependent size. -/
def Grid (x : ∀ p : Point W, Fin (m p) → ι → ℝ) : Prop :=
  ∀ i, Block (fun p j => x p j i)

/-- Coordinatewise ordered-ring terms. -/
def Coordinates (x : Point W → ι → ℝ) : Prop := ∀ i, Scalar (fun p => x p i)

theorem Block.comp {x : ∀ p : Point W, Fin (m p) → ℝ} (hx : Block x)
    {f : Point V → Point W} (hf : Restriction f) : Block (fun p => x (f p)) := by
  intro U g hg
  exact hx (hf.comp hg)

theorem Block.get {x : ∀ p : Point W, Fin (m p) → ℝ} (hx : Block x)
    (i : ∀ p : Point W, Fin (m p)) (hi : Index (fun p => (i p).val)) :
    Scalar (fun p => x p (i p)) := hx (.id W) i hi

theorem Grid.comp {x : ∀ p : Point W, Fin (m p) → ι → ℝ} (hx : Grid x)
    {f : Point V → Point W} (hf : Restriction f) : Grid (fun p => x (f p)) :=
  fun i {_ _} hg j hj => hx i (hf.comp hg) j hj

theorem Grid.get {x : ∀ p : Point W, Fin (m p) → ι → ℝ} (hx : Grid x)
    (i : ∀ p : Point W, Fin (m p)) (hi : Index (fun p => (i p).val)) :
    Coordinates (fun p => x p (i p)) := fun j => hx j (.id W) i hi

theorem Coordinates.comp {x : Point W → ι → ℝ} (hx : Coordinates x)
    {f : Point V → Point W} (hf : Restriction f) : Coordinates (fun p => x (f p)) :=
  fun i => (hx i).comp hf

theorem Index.mul {i j : Point W → ℕ} (hi : Index i) (hj : Index j) :
    Index (fun p => i p * j p) := by
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, rfl⟩ := hj
  exact ⟨_, Primrec.nat_mul.comp ha hb, rfl⟩

theorem Test.existsBlock (hm : Index m) {P : ∀ p : Point W, (Fin (m p) → ℝ) → Prop}
    (h : ∀ {V} {f : Point V → Point W}, Restriction f →
      ∀ (x : ∀ p, Fin (m (f p)) → ℝ), Block x → Test (fun p => P (f p) (x p))) :
    Test (fun p => ∃ x, P p x) := by
  obtain ⟨n, hn, rfl⟩ := hm
  let V : Context := ⟨W.α, fun a => W.count a + n a, Primrec.nat_add.comp W.prim hn⟩
  let f : Point V → Point W := fun p => ⟨p.key, p.val ∘ Fin.castAdd (n p.key)⟩
  have hf : Restriction f := ⟨id, Primrec.id, fun _ => Nat.le_add_right .., fun _ _ => rfl⟩
  let x := fun p : Point V => fun i : Fin (n p.key) => p.val (Fin.natAdd (W.count p.key) i)
  have hx : Block x := by
    intro U g hg j hj
    obtain ⟨b, hb, hh, hg⟩ := hg
    have ht (p : Point U) : W.count (g p).key + (j p).val < U.count p.key := by
      rcases p with ⟨a, v⟩
      have he := (j ⟨a,v⟩).isLt
      dsimp [f] at he
      simp only [hg] at he ⊢
      exact (Nat.add_lt_add_left he _).trans_le (hh a)
    have hi : Index (fun q : Point U => W.count (g q).key) := by
      refine ⟨W.count ∘ b, W.prim.comp hb, ?_⟩
      funext ⟨a, v⟩
      rw [hg]
      rfl
    refine (Scalar.coordinate (fun p => ⟨_, ht p⟩) (hi.add hj)).of_eq ?_
    rintro ⟨a, v⟩
    have access (q : Point V) (he : q = ⟨b a, v ∘ Fin.castLE (hh a)⟩)
        (i : Fin (n q.key)) (h : W.count q.key + i.val < U.count a) :
        v ⟨W.count q.key + i.val, h⟩ = x q i := by
      subst q
      rfl
    exact access _ (hg a v) _ _
  obtain ⟨φ, hφ, hP⟩ := h hf x hx
  refine ⟨fun a => bindBlock (n a) (φ a), ?_, ?_⟩
  · exact (Primrec.nat_rec' hn hφ (primrec_exCode.comp (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun a => (code_bindBlock (n a) (φ a)).symm
  · intro a v
    rw [realize_bindBlock]
    refine exists_congr fun w => ?_
    have hval : (fun i : Fin (W.count a) => Fin.append v w (Fin.castAdd (n a) i)) = v :=
      funext (Fin.append_left v w)
    refine (hP a (Fin.append v w)).trans ?_
    have hw : x ⟨a, Fin.append v w⟩ = w := funext (Fin.append_right v w)
    exact iff_of_eq ((congrArg (P (f ⟨a, Fin.append v w⟩)) hw).trans
      (congrArg (fun u => P ⟨a,u⟩ w) hval))

theorem Test.existsGrid [Finite ι] (hm : Index m)
    {P : ∀ p : Point W, (Fin (m p) → ι → ℝ) → Prop}
    (h : ∀ {V} {f : Point V → Point W}, Restriction f →
      ∀ (x : ∀ p, Fin (m (f p)) → ι → ℝ), Grid x → Test (fun p => P (f p) (x p))) :
    Test (fun p => ∃ x, P p x) := by
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let q (p : Point W) (x : Fin (m p * Fintype.card ι) → ℝ) (i : Fin (m p)) (j : ι) :=
    x (finProdFinEquiv (i, e j))
  refine (Test.existsBlock (hm.mul (.const (Fintype.card ι)))
    (P := fun p x => P p (q p x)) ?_).of_iff ?_
  · intro V f hf x hx
    apply h hf (fun p => q (f p) (x p))
    intro j U g hg i hi
    exact hx hg (fun p => finProdFinEquiv (i p, e j))
      ((Index.const (e j).val).add ((Index.const (Fintype.card ι)).mul hi))
  · intro p
    refine ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, ?_⟩
    rintro ⟨x, hx⟩
    refine ⟨fun i => x (finProdFinEquiv.symm i).1 (e.symm (finProdFinEquiv.symm i).2), ?_⟩
    simpa only [q, Equiv.symm_apply_apply] using hx

theorem Test.existsCoords [Finite ι] {P : Point W → (ι → ℝ) → Prop}
    (h : ∀ {V} {f : Point V → Point W}, Restriction f →
      ∀ x, Coordinates x → Test (fun p => P (f p) (x p))) :
    Test (fun p => ∃ x, P p x) := by
  refine (Test.existsGrid (Index.const 1) (P := fun p x => P p (x 0)) ?_).of_iff ?_
  · intro V f hf x hx
    exact h hf _ (hx.get (fun _ => 0) (.const 0))
  · exact fun _ => ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

theorem Test.allCoords [Finite ι] {P : Point W → (ι → ℝ) → Prop}
    (h : ∀ {V} {f : Point V → Point W}, Restriction f →
      ∀ x, Coordinates x → Test (fun p => P (f p) (x p))) :
    Test (fun p => ∀ x, P p x) := by
  refine (Test.existsCoords (P := fun p x => ¬P p x) ?_).not.of_iff (fun _ => by simp)
  intro V f hf x hx
  exact (h hf x hx).not

theorem Test.existsScalar {P : Point W → ℝ → Prop}
    (h : ∀ {V} {f : Point V → Point W}, Restriction f →
      ∀ x, Scalar x → Test (fun p => P (f p) (x p))) :
    Test (fun p => ∃ x, P p x) := by
  refine (Test.existsBlock (Index.const 1) (P := fun p x => P p (x 0)) ?_).of_iff ?_
  · intro V f hf x hx
    exact h hf _ (hx.get (fun _ => 0) (.const 0))
  · exact fun _ => ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

end Papers.HeineShephard.PolytopeSearch

end
