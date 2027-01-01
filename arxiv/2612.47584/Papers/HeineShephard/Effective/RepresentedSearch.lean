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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Sublists
public import Papers.HeineShephard.Decidability.Input.RationalPrimrec
public import Papers.HeineShephard.Effective.Represented
public import TauCeti.Computability.Partrec.List

namespace Papers.HeineShephard

section RepresentedLists

@[expose] public section
open scoped BigOperators

namespace MixedVolume.Represented

/-- The predicate pulled back to representing codes is primitive recursive. -/
def PrimitivePred {α : Type} [Representation α] (p : α → Prop) : Prop :=
  PrimrecPred (fun c : Code α => p (decode c))

namespace PrimitivePred

variable {α β : Type} [Representation α] [Representation β]

theorem of_eq {p q : α → Prop} (hp : PrimitivePred p) (h : ∀ x, p x ↔ q x) :
    PrimitivePred q := _root_.PrimrecPred.of_eq hp (fun c => h (decode c))

theorem comp {p : β → Prop} {f : α → β} (hp : PrimitivePred p) (hf : Primitive f) :
    PrimitivePred (fun x => p (f x)) := by
  obtain ⟨F,hF,he⟩ := hf
  exact _root_.PrimrecPred.of_eq (_root_.PrimrecPred.comp hp hF) (fun c => by rw [he])

theorem not {p : α → Prop} (hp : PrimitivePred p) : PrimitivePred (fun x => ¬p x) :=
  PrimrecPred.not hp

theorem and {p q : α → Prop} (hp : PrimitivePred p) (hq : PrimitivePred q) :
    PrimitivePred (fun x => p x ∧ q x) := PrimrecPred.and hp hq

theorem or {p q : α → Prop} (hp : PrimitivePred p) (hq : PrimitivePred q) :
    PrimitivePred (fun x => p x ∨ q x) := PrimrecPred.or hp hq

theorem nat_le {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    PrimitivePred (fun x => f x ≤ g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact (Primrec.nat_le.comp hF hG).of_eq (fun c => by
    change Nat.le (F c) (G c) ↔ f (decode c) ≤ g (decode c)
    rw [←heF c,←heG c]; rfl)

theorem nat_lt {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    PrimitivePred (fun x => f x < g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact (Primrec.nat_lt.comp hF hG).of_eq (fun c => by
    change Nat.lt (F c) (G c) ↔ f (decode c) < g (decode c)
    rw [←heF c,←heG c]; rfl)

theorem rat_nonnegative : PrimitivePred (fun q : ℚ => 0 ≤ q) := by
  apply (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).of_eq
  intro c
  change c.2.1 ≤ c.1 ↔ 0 ≤ RationalCode.eval c
  have hd : 0 < (RationalCode.denominator c : ℚ) := by
    exact_mod_cast RationalCode.denominator_pos c
  rw [RationalCode.eval,le_div_iff₀ hd,zero_mul,sub_nonneg]
  exact_mod_cast (Iff.rfl : c.2.1 ≤ c.1 ↔ c.2.1 ≤ c.1)

theorem le {f g : α → ℚ} (hf : Primitive f) (hg : Primitive g) :
    PrimitivePred (fun x => f x ≤ g x) :=
  (rat_nonnegative.comp (hg.sub hf)).of_eq fun _ => sub_nonneg

theorem lt {f g : α → ℚ} (hf : Primitive f) (hg : Primitive g) :
    PrimitivePred (fun x => f x < g x) :=
  (le hg hf).not.of_eq fun _ => not_le

theorem eq {f g : α → ℚ} (hf : Primitive f) (hg : Primitive g) :
    PrimitivePred (fun x => f x = g x) :=
  ((le hf hg).and (le hg hf)).of_eq fun _ => le_antisymm_iff.symm

theorem forall_mem {p : α × β → Prop} {f : α → List β}
    (hp : PrimitivePred p) (hf : Primitive f) :
    PrimitivePred (fun x => ∀ y ∈ f x, p (x,y)) := by
  obtain ⟨F,hF,heF⟩ := hf
  change PrimrecPred (fun q : Code α × Code β => p (decode q.1,decode q.2)) at hp
  have hs : Primrec (fun q : Code β × Code α => (q.2,q.1)) :=
    Primrec.pair Primrec.snd Primrec.fst
  have hp' : PrimrecPred (fun q : Code β × Code α => p (decode q.2,decode q.1)) :=
    _root_.PrimrecPred.comp
      (p := fun q : Code α × Code β => p (decode q.1,decode q.2))
      (f := fun q : Code β × Code α => (q.2,q.1)) hp hs
  have h := (PrimrecRel.forall_mem_list (R := fun d c => p (decode c,decode d))
    hp').comp
    hF Primrec.id
  apply h.of_eq
  intro c
  change (∀ y, List.Mem y (F c) → p (decode c,decode y)) ↔
    ∀ y ∈ f (decode c), p (decode c,y)
  rw [←heF c]
  change (∀ y, List.Mem y (F c) → p (decode c,decode y)) ↔
    ∀ y ∈ (F c).map decode, p (decode c,y)
  simp; rfl

end PrimitivePred

namespace Primitive

variable {α β γ δ : Type} [Representation α] [Representation β]
  [Representation γ] [Representation δ]

theorem ite {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PrimitivePred p) (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => if p x then f x else g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  refine ⟨fun c => if p (decode c) then F c else G c,Primrec.ite hp hF hG,?_⟩
  intro c
  by_cases h : p (decode c) <;> simp only [h,ite_true,ite_false,heF,heG]

theorem nat_add {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x + g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => Nat.add (F c) (G c),Primrec.nat_add.comp hF hG,
    fun c => by
      change Nat.add (F c) (G c) = f (decode c) + g (decode c)
      exact congrArg₂ Nat.add (heF c) (heG c)⟩

theorem nat_sub {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x - g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => Nat.sub (F c) (G c),Primrec.nat_sub.comp hF hG,
    fun c => by
      change Nat.sub (F c) (G c) = f (decode c) - g (decode c)
      exact congrArg₂ Nat.sub (heF c) (heG c)⟩

theorem nat_mul {f g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x * g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => Nat.mul (F c) (G c),Primrec.nat_mul.comp hF hG,
    fun c => by
      change Nat.mul (F c) (G c) = f (decode c) * g (decode c)
      exact congrArg₂ Nat.mul (heF c) (heG c)⟩

theorem list_cons {f : α → β} {g : α → List β} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x :: g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => F c :: G c,Primrec.list_cons.comp hF hG,
    fun c => by
      change decode (F c) :: (G c).map decode = f (decode c) :: g (decode c)
      rw [heF]; exact congrArg _ (heG c)⟩

theorem list_append {f g : α → List β} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x ++ g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => List.append (F c) (G c),Primrec.list_append.comp hF hG,
    fun c => by
      change (List.append (F c) (G c)).map decode =
        f (decode c) ++ g (decode c)
      exact (List.map_append (f := decode) (l₁ := F c) (l₂ := G c)).trans
        (congrArg₂ List.append (heF c) (heG c))⟩

theorem list_length {f : α → List β} (hf : Primitive f) :
    Primitive (fun x => (f x).length) := by
  obtain ⟨F,hF,heF⟩ := hf
  exact ⟨fun c => (F c).length,Primrec.list_length.comp hF,
    fun c => by
      change (F c).length = (f (decode c)).length
      rw [←heF c]; exact (List.length_map _).symm⟩

theorem list_range {f : α → ℕ} (hf : Primitive f) :
    Primitive (fun x => List.range (f x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  exact ⟨fun c => List.range (F c),Primrec.list_range.comp hF,
    fun c => by
      change (List.range (F c)).map _root_.id = List.range (f (decode c))
      have hn : (F c : ℕ) = f (decode c) := heF c
      simpa only [List.map_id] using congrArg List.range hn⟩

theorem list_getD (b : β) {f : α → List β} {g : α → ℕ}
    (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => (f x).getD (g x) b) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  obtain ⟨d,hd⟩ := Representation.onto b
  refine ⟨fun c => (F c).getD (G c) d,(Primrec.list_getD d).comp hF hG,?_⟩
  intro c
  change decode ((F c).getD (G c) d) = (f (decode c)).getD (g (decode c)) b
  rw [←heF c,←heG c,←hd]
  exact (List.getD_map (F c) d decode).symm

theorem list_foldr {f : α → List β} {g : α → γ} {h : α × (β × γ) → γ}
    (hf : Primitive f) (hg : Primitive g) (hh : Primitive h) :
    Primitive (fun x => (f x).foldr (fun b c => h (x,(b,c))) (g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  obtain ⟨H,hH,heH⟩ := hh
  refine ⟨fun c => (F c).foldr (fun b d => H (c,(b,d))) (G c),
    Primrec.list_foldr (h := fun c p => H (c,p)) hF hG (Primrec₂.mk hH),?_⟩
  intro c
  change decode ((F c).foldr (fun b d => H (c,(b,d))) (G c)) =
    (f (decode c)).foldr (fun b d => h (decode c,(b,d))) (g (decode c))
  rw [←heF c,←heG c]
  change decode ((F c).foldr _ (G c)) = ((F c).map decode).foldr _ (decode (G c))
  generalize F c = l
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons,List.map_cons,heH]
    exact congrArg (fun z => h (decode c,(decode b,z))) ih

theorem list_flatMap {f : α → List β} {g : α × β → List γ}
    (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => (f x).flatMap (fun y => g (x,y))) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  refine ⟨fun c => (F c).flatMap (fun d => G (c,d)),
    Primrec.list_flatMap hF (Primrec₂.mk hG),?_⟩
  intro c
  change ((F c).flatMap (fun d => G (c,d))).map decode =
    (f (decode c)).flatMap (fun y => g (decode c,y))
  rw [List.map_flatMap,←heF c]
  change (F c).flatMap (fun d => (G (c,d)).map decode) =
    ((F c).map decode).flatMap (fun y => g (decode c,y))
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro d hd
  exact heG (c,d)

theorem list_filter {f : α → List β} {p : α × β → Prop} [DecidablePred p]
    (hf : Primitive f) (hp : PrimitivePred p) :
    Primitive (fun x => (f x).filter (fun y => p (x,y))) := by
  obtain ⟨F,hF,heF⟩ := hf
  change PrimrecPred (fun q : Code α × Code β => p (decode q.1,decode q.2)) at hp
  have hs : Primrec (fun q : Code β × Code α => (q.2,q.1)) :=
    Primrec.pair Primrec.snd Primrec.fst
  have hp' : PrimrecPred (fun q : Code β × Code α => p (decode q.2,decode q.1)) :=
    _root_.PrimrecPred.comp
      (p := fun q : Code α × Code β => p (decode q.1,decode q.2))
      (f := fun q : Code β × Code α => (q.2,q.1)) hp hs
  refine ⟨fun c => (F c).filter (fun d => p (decode c,decode d)),
    (PrimrecRel.listFilter (R := fun d c => p (decode c,decode d))
      hp').comp hF Primrec.id,?_⟩
  intro c
  change ((F c).filter (fun d => p (decode c,decode d))).map decode =
    (f (decode c)).filter (fun y => p (decode c,y))
  rw [←heF c]
  change ((F c).filter _).map decode = ((F c).map decode).filter _
  simp only [List.filter_map]; rfl

theorem nat_rec {f : α → ℕ} {g : α → β} {h : α × (ℕ × β) → β}
    (hf : Primitive f) (hg : Primitive g) (hh : Primitive h) :
    Primitive (fun x => Nat.rec (motive := fun _ => β) (g x)
      (fun n z => h (x,(n,z))) (f x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  obtain ⟨H,hH,heH⟩ := hh
  refine ⟨fun c => Nat.rec (motive := fun _ => Code β) (G c)
      (fun n z => H (c,(n,z))) (F c),
    Primrec.nat_rec' (h := fun c p => H (c,p)) hF hG (Primrec₂.mk hH),?_⟩
  intro c
  change decode (Nat.rec (motive := fun _ => Code β) (G c)
    (fun n z => H (c,(n,z))) (F c)) =
    Nat.rec (motive := fun _ => β) (g (decode c))
      (fun n z => h (decode c,(n,z))) (f (decode c))
  rw [←heF c]
  change decode (Nat.rec (motive := fun _ => Code β) (G c)
    (fun n z => H (c,(n,z))) (F c)) =
    Nat.rec (motive := fun _ => β) (g (decode c))
      (fun n z => h (decode c,(n,z))) (F c)
  induction F c with
  | zero => exact heG c
  | succ n ih =>
    simp only [heH]
    exact congrArg (fun z => h (decode c,(n,z))) ih

theorem list_take {f : α → List β} {g : α → ℕ}
    (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => (f x).take (g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  refine ⟨fun c => (F c).take (G c),Primrec.list_take.comp hG hF,?_⟩
  intro c
  change ((F c).take (G c)).map decode = (f (decode c)).take (g (decode c))
  rw [←heF c,←heG c]
  change ((F c).take (G c)).map decode = ((F c).map decode).take (G c)
  exact List.map_take

theorem list_ofFn {n : ℕ} {f : α → Fin n → β}
    (hf : ∀ i, Primitive (fun x => f x i)) :
    Primitive (fun x => List.ofFn (f x)) := by
  classical
  choose F hF he using hf
  refine ⟨fun c => List.ofFn (fun i => F i c),Primrec.list_ofFn hF,?_⟩
  intro c
  change (List.ofFn (fun i => F i c)).map decode = List.ofFn (f (decode c))
  rw [List.map_ofFn]
  congr 1
  exact funext fun i => he i c

theorem list_sum {f : α → List ℚ} (hf : Primitive f) :
    Primitive (fun x => (f x).sum) := by
  have h := list_foldr hf (const (0 : ℚ))
    ((fst.comp snd).add (snd.comp snd))
  exact h.of_eq fun _ => rfl

/-- The exponent is an ordinary natural-number input, without a fixed bound. -/
theorem pow_nat {f : α → ℚ} {g : α → ℕ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x ^ g x) := by
  have h := nat_rec hg (const (1 : ℚ))
    ((snd.comp snd).mul (hf.comp fst))
  apply h.of_eq
  intro x
  induction g x with
  | zero => simp
  | succ n ih => simp only [pow_succ, ih]

theorem finset_sum {ι : Type} (s : Finset ι) {f : α → ι → ℚ}
    (hf : ∀ i ∈ s, Primitive (fun x => f x i)) :
    Primitive (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α := α) (0 : ℚ))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self _ _)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem finite_sum {ι : Type} [Fintype ι] {f : α → ι → ℚ}
    (hf : ∀ i, Primitive (fun x => f x i)) :
    Primitive (fun x => ∑ i, f x i) :=
  finset_sum Finset.univ (fun i _ => hf i)

theorem list_sublists {f : α → List β} (hf : Primitive f) :
    Primitive (fun x => (f x).sublists) := by
  have hstep : Primitive (fun x : α × (β × List (List β)) =>
      x.2.2.flatMap (fun l => [l,x.2.1 :: l])) := by
    apply list_flatMap (g := fun p : (α × (β × List (List β))) × List β =>
      [p.2,p.1.2.1 :: p.2]) (snd.comp snd)
    exact list_cons snd
      (list_cons (list_cons (fst.comp (snd.comp fst)) snd) (const []))
  have h := list_foldr hf (const ([[]] : List (List β))) hstep
  apply h.of_eq
  intro x
  induction f x with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons,List.sublists_cons,ih,List.bind_eq_flatMap]

end Primitive

end MixedVolume.Represented

end

end RepresentedLists

section RepresentedSearch

/-! Total unbounded search and list traversal for represented computation.
A termination proof lets us apply the standard partial recursive search theorem.
-/

@[expose] public section
open scoped BigOperators

namespace MixedVolume.Represented

/-- The predicate pulled back to representing codes is computable. -/
def EffectivePred {α : Type} [Representation α] (p : α → Prop) : Prop :=
  ComputablePred (fun c : Code α => p (decode c))

namespace Effective
variable {α β γ : Type} [Representation α] [Representation β] [Representation γ]

theorem of_eq {f g : α → β} (hf : Effective f) (h : ∀ x, f x = g x) : Effective g := by
  obtain ⟨F,hF,he⟩ := hf
  exact ⟨F,hF,fun c => (he c).trans (h _)⟩

theorem comp {f : β → γ} {g : α → β} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f (g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨F ∘ G,hF.comp hG,fun c => by rw [Function.comp_apply,heF,heG]⟩

theorem id : Effective (_root_.id : α → α) := Primitive.id.effective
theorem const (b : β) : Effective (fun _ : α => b) := (Primitive.const b).effective
theorem fst : Effective (Prod.fst : α × β → α) := Primitive.fst.effective
theorem snd : Effective (Prod.snd : α × β → β) := Primitive.snd.effective

theorem pair {f : α → β} {g : α → γ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => (f x,g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => (F c,G c),Computable.pair hF hG,fun c => Prod.ext (heF c) (heG c)⟩

theorem add {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f x+g x) :=
  (Primitive.add Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem mul {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f x*g x) :=
  (Primitive.mul Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem sub {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f x-g x) :=
  (Primitive.sub Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem div {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    Effective (fun x => f x/g x) :=
  (Primitive.div Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem nat {f : α → ℕ} (hf : Effective f) : Effective (fun x => (f x : ℚ)) :=
  (Primitive.nat Primitive.id).effective.comp hf

theorem fin_function {n : ℕ} {f : α → Fin n → β}
    (hf : ∀ i, Effective (fun x => f x i)) : Effective f := by
  classical
  choose F hF he using hf
  refine ⟨fun c i => F i c,?_,fun c => funext (fun i => he i c)⟩
  exact (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn hF)).of_eq
    fun _ => by funext i; simp

theorem list_map {f : α → List β} {g : α × β → γ}
    (hf : Effective f) (hg : Effective g) :
    Effective (fun x => (f x).map (fun y => g (x,y))) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  refine ⟨fun c => (F c).map (fun d => G (c,d)),Computable.list_map hF hG.to₂,?_⟩
  intro c
  change ((F c).map (fun d => G (c,d))).map decode =
    (f (decode c)).map (fun y => g (decode c,y))
  rw [List.map_map,←heF c]
  change (F c).map _ = ((F c).map decode).map _
  rw [List.map_map]
  congr 1
  exact funext fun d => heG (c,d)

theorem list_range {f : α → ℕ} (hf : Effective f) :
    Effective (fun x => List.range (f x)) :=
  (Primitive.list_range Primitive.id).effective.comp hf

theorem finite_sum {ι : Type} [Fintype ι] {f : α → ι → ℚ}
    (hf : ∀ i, Effective (fun x => f x i)) :
    Effective (fun x => ∑ i, f x i) := by
  classical
  have h (s : Finset ι) : Effective (fun x => ∑ i ∈ s, f x i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (α := α) (0 : ℚ))
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih
  exact h Finset.univ

end Effective

theorem PrimitivePred.effective {α : Type} [Representation α] {p : α → Prop}
    (hp : PrimitivePred p) : EffectivePred p := hp.computablePred

namespace EffectivePred
variable {α β : Type} [Representation α] [Representation β]

theorem of_eq {p q : α → Prop} (hp : EffectivePred p) (h : ∀ x, p x ↔ q x) :
    EffectivePred q := _root_.ComputablePred.of_eq hp (fun c => h (decode c))

theorem comp {p : β → Prop} {f : α → β} (hp : EffectivePred p) (hf : Effective f) :
    EffectivePred (fun x => p (f x)) := by
  classical
  obtain ⟨F,hF,he⟩ := hf
  exact _root_.ComputablePred.of_eq ((hp.decide.comp hF).computablePred) (fun c => by rw [he])

theorem not {p : α → Prop} (hp : EffectivePred p) : EffectivePred (fun x => ¬p x) :=
  ComputablePred.not hp

theorem and {p q : α → Prop} (hp : EffectivePred p) (hq : EffectivePred q) :
    EffectivePred (fun x => p x ∧ q x) := by
  classical
  exact ((Primrec.and.to_comp.comp hp.decide hq.decide).of_eq
    (fun _ => by simp)).computablePred

theorem or {p q : α → Prop} (hp : EffectivePred p) (hq : EffectivePred q) :
    EffectivePred (fun x => p x ∨ q x) := by
  classical
  exact ((Primrec.or.to_comp.comp hp.decide hq.decide).of_eq
    (fun _ => by simp)).computablePred

theorem le {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    EffectivePred (fun x => f x ≤ g x) :=
  (PrimitivePred.le Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem lt {f g : α → ℚ} (hf : Effective f) (hg : Effective g) :
    EffectivePred (fun x => f x < g x) :=
  (PrimitivePred.lt Primitive.fst Primitive.snd).effective.comp (hf.pair hg)

theorem forall_mem {p : α × β → Prop} {f : α → List β}
    (hp : PrimitivePred p) (hf : Effective f) :
    EffectivePred (fun x => ∀ y ∈ f x, p (x,y)) := by
  have h : PrimitivePred (fun x : α × List β => ∀ y ∈ x.2, p (x.1,y)) :=
    PrimitivePred.forall_mem
      (hp.comp ((Primitive.fst.comp Primitive.fst).pair Primitive.snd)) Primitive.snd
  exact h.effective.comp (Effective.id.pair hf)

end EffectivePred

namespace Effective

theorem find {α : Type} [Representation α] {P : α × ℕ → Prop} [DecidablePred P]
    (hp : EffectivePred P) (he : ∀ x, ∃ k, P (x, k)) :
    Effective (fun x => Nat.find (he x)) := by
  change ComputablePred (fun p : Code α × ℕ => P (decode p.1,p.2)) at hp
  refine ⟨fun c => Nat.find (he (decode c)),?_,fun _ => rfl⟩
  exact Computable.find (P := fun c n => P (decode c,n)) hp (fun c => he (decode c))

end Effective

theorem effective_exists_re {α β : Type} [Representation α] [Representation β]
    {P : α × β → Prop} (hp : EffectivePred P) :
    REPred (fun c : Code α => ∃ b : β, P (decode c,b)) := by
  classical
  let test (c : Code α) (n : ℕ) : Bool :=
    match Encodable.decode (α := Code β) n with
    | none => false
    | some d => decide (P (decode c,decode d))
  have ht : Computable₂ test := by
    have hc : Computable (fun p : Code α × ℕ =>
      Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := Code β) p.2) false
        (fun d => decide (P (decode p.1,decode d)))) := by
      apply Computable.option_casesOn
        (g := fun p d => decide (P (decode p.1,decode d)))
        (Computable.decode.comp Computable.snd) (Computable.const false)
      exact (hp.decide.comp (Computable.pair (Computable.fst.comp Computable.fst)
        Computable.snd)).to₂
    apply Computable₂.mk
    exact hc.of_eq fun p => by
      cases he : Encodable.decode (α := Code β) p.2 <;> simp [test,he]
  have hs : Partrec (fun c => Nat.rfind (fun n => Part.some (test c n))) :=
    Partrec.rfind ht.partrec₂
  apply hs.dom_re.of_eq
  intro c
  refine Nat.rfind_dom.trans ?_
  simp only [Part.mem_some_iff,Part.some_dom,implies_true,and_true]
  constructor
  · rintro ⟨n,hn⟩
    cases hd : Encodable.decode (α := Code β) n with
    | none => simp [test,hd] at hn
    | some d => exact ⟨decode d,by simpa [test,hd] using hn⟩
  · rintro ⟨b,hb⟩
    obtain ⟨d,hd⟩ := Representation.onto b
    exact ⟨Encodable.encode d,by simp [test,Encodable.encodek,hd,hb]⟩

end MixedVolume.Represented

end

end RepresentedSearch

end Papers.HeineShephard
