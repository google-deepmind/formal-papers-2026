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

public import Papers.HeineShephard.Decidability.PolytopeSearch.Syntax
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Bounded loops in a family of formulas

With a primitive recursive bound we may form conjunctions and sums over all
faces or all vertices. The same expressions work for every finite bound.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.PolytopeSearch
open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing Language.orderStructure
local notation "L" => Language.ring.sum Language.order

variable {W : Context} {m : Point W → ℕ}

private def foldCode {α : Type} (z : ℕ) (g : ℕ → ℕ → ℕ) (f : α × ℕ → ℕ) (a : α) : ℕ → ℕ
  | 0 => z
  | n + 1 => g (foldCode z g f a n) (f (a, n))

private theorem foldCode_prim {α : Type} [Primcodable α] (z : ℕ)
    {g : ℕ → ℕ → ℕ} (hg : Primrec₂ g) {f : α × ℕ → ℕ} (hf : Primrec f)
    {n : α → ℕ} (hn : Primrec n) :
    Primrec (fun a => foldCode z g f a (n a)) := by
  apply (Primrec.nat_rec' hn (Primrec.const z)
    (hg.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))).to₂).of_eq
  intro a
  induction n a with
  | zero => rfl
  | succ k ih => exact congrArg (fun c => g c (f (a, k))) ih

private def sumRange {k} (t : ℕ → (L).Term (Empty ⊕ Fin k)) :
    ℕ → (L).Term (Empty ⊕ Fin k)
  | 0 => zeroTerm
  | n + 1 => sumTerm (sumRange t n) (t n)

private def allRange {k} (φ : ℕ → (L).BoundedFormula Empty k) :
    ℕ → (L).BoundedFormula Empty k
  | 0 => ⊤
  | n + 1 => allRange φ n ⊓ φ n

private abbrev indexed (W : Context) : Context :=
  ⟨W.α × ℕ, fun a => W.count a.1, W.prim.comp Primrec.fst⟩

private abbrev forget (p : Point (indexed W)) : Point W := ⟨p.key.1, p.val⟩

private theorem restrict_forget : Restriction (forget (W := W)) :=
  ⟨Prod.fst, Primrec.fst, fun _ => le_rfl, fun _ _ => rfl⟩

private theorem index_snd : Index (fun p : Point (indexed W) => p.key.2) :=
  ⟨Prod.snd, Primrec.snd, rfl⟩

theorem Scalar.sum_range (hm : Index m) {x : Point W → ℕ → ℝ}
    (h : ∀ {V} {f : Point V → Point W}, Restriction f →
      ∀ {j}, Index j → Scalar (fun p => x (f p) (j p))) :
    Scalar (fun p => ∑ j ∈ Finset.range (m p), x p j) := by
  obtain ⟨t, ht, he⟩ := h restrict_forget index_snd
  obtain ⟨n, hn, rfl⟩ := hm
  let z := encodeTerm (zeroTerm (k := 0))
  refine ⟨fun a => sumRange (fun j => t (a, j)) (n a),
    (foldCode_prim z plusCode_prim ht hn).of_eq ?_, ?_⟩
  · intro a
    dsimp only
    induction n a with
    | zero => rfl
    | succ k ih =>
      change plusCode (foldCode z _ _ a k) _ = encodeTerm (sumTerm _ _)
      rw [code_add, ih]
  · intro a v
    dsimp only
    induction n a with
    | zero => simp [sumRange, realize_zeroTerm]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact congrArg₂ (· + ·) ih (he (a, k) v)

theorem Test.all_lt (hm : Index m) {P : Point W → ℕ → Prop}
    (h : ∀ {V} {f : Point V → Point W}, Restriction f →
      ∀ {j}, Index j → Test (fun p => P (f p) (j p))) :
    Test (fun p => ∀ j < m p, P p j) := by
  obtain ⟨φ, hφ, he⟩ := h restrict_forget index_snd
  obtain ⟨n, hn, rfl⟩ := hm
  refine ⟨fun a => allRange (fun j => φ (a, j)) (n a),
    (foldCode_prim topCode primrec₂_andCode hφ hn).of_eq ?_, ?_⟩
  · intro a
    dsimp only
    induction n a with
    | zero => rfl
    | succ k ih =>
      change andCode (foldCode topCode _ _ a k) _ = encodeBoundedFormula (_ ⊓ _)
      rw [encodeBoundedFormula_inf, ih]
  · intro a v
    dsimp only
    induction n a with
    | zero => simp [allRange]
    | succ k ih =>
      rw [Nat.forall_lt_succ_right]
      exact BoundedFormula.realize_inf.trans (and_congr ih (he (a, k) v))

theorem Test.exists_le (hm : Index m) {P : Point W → ℕ → Prop}
    (h : ∀ {V} {f : Point V → Point W}, Restriction f →
      ∀ {j}, Index j → Test (fun p => P (f p) (j p))) :
    Test (fun p => ∃ j ≤ m p, P p j) := by
  refine (Test.all_lt hm.succ (P := fun p j => ¬P p j)
    (fun {_ _} hf {_} hj => (h hf hj).not)).not.of_iff (fun p => ?_)
  simp

theorem Index.mod {i : Point W → ℕ} (hi : Index i) (hm : Index m) :
    Index (fun p => i p % m p) := by
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, rfl⟩ := hm
  exact ⟨_, Primrec.nat_mod.comp ha hb, rfl⟩

theorem Test.all_fin (hm : Index m) {P : ∀ p : Point W, Fin (m p + 1) → Prop}
    (h : ∀ {V} {f : Point V → Point W}, Restriction f →
      ∀ (i : ∀ p, Fin (m (f p) + 1)), Index (fun p => (i p).val) →
        Test (fun p => P (f p) (i p))) :
    Test (fun p => ∀ i, P p i) := by
  refine (Test.all_lt hm.succ (P := fun p j => P p (Fin.ofNat (m p + 1) j))
    (fun {_ _} hf {_} hj => h hf _ (hj.mod (hm.succ.comp hf)))).of_iff (fun p => ⟨?_, ?_⟩)
  · intro u i
    exact (show Fin.ofNat (m p + 1) i.val = i from
      Fin.ext (Nat.mod_eq_of_lt i.isLt)) ▸ u _ i.isLt
  · exact fun u _ _ => u _

theorem Scalar.sum_fin (hm : Index m) {x : ∀ p : Point W, Fin (m p + 1) → ℝ}
    (h : ∀ {V} {f : Point V → Point W}, Restriction f →
      ∀ (i : ∀ p, Fin (m (f p) + 1)), Index (fun p => (i p).val) →
        Scalar (fun p => x (f p) (i p))) :
    Scalar (fun p => ∑ i, x p i) := by
  refine (Scalar.sum_range hm.succ (x := fun p j => x p (Fin.ofNat (m p + 1) j))
    (fun {_ _} hf {_} hj => h hf _ (hj.mod (hm.succ.comp hf)))).of_eq (fun p => ?_)
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => congrArg (x p) (Fin.ext ?_)
  exact Nat.mod_eq_of_lt i.isLt

theorem Index.cast (hm : Index m) : Scalar (fun p => (m p : ℝ)) :=
  (Scalar.sum_range hm (x := fun _ _ => 1) fun {_ _} _ {_} _ => .one).of_eq fun _ => by simp

theorem Scalar.nat (n : ℕ) : Scalar (fun _ : Point W => (n : ℝ)) :=
  (Index.const n).cast

theorem Scalar.sum {ι : Type} [Fintype ι] {x : Point W → ι → ℝ}
    (h : ∀ i, Scalar (fun p => x p i)) : Scalar (fun p => ∑ i, x p i) := by
  classical
  suffices ∀ s : Finset ι, Scalar (fun p => ∑ i ∈ s, x p i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Scalar.zero (W := W))
  | @insert i s hi ih => exact ((h i).add ih).of_eq fun _ => (Finset.sum_insert hi).symm

theorem Test.all {ι : Type} [Finite ι] {P : Point W → ι → Prop}
    (h : ∀ i, Test (fun p => P p i)) : Test (fun p => ∀ i, P p i) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Test (fun p => ∀ i ∈ s, P p i) from
    (this .univ).of_iff fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Test.top (W := W))
  | @insert i s hi ih => exact ((h i).and ih).of_iff fun _ => by simp

theorem Test.ex {ι : Type} [Finite ι] {P : Point W → ι → Prop}
    (h : ∀ i, Test (fun p => P p i)) : Test (fun p => ∃ i, P p i) :=
  (Test.all (P := fun p i => ¬P p i) fun i => (h i).not).not.of_iff fun _ => by simp

end Papers.HeineShephard.PolytopeSearch

end
