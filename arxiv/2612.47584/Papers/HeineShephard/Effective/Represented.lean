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

public import Mathlib.Computability.RE
public import Papers.HeineShephard.Decidability.Input.RationalCode

namespace Papers.HeineShephard

section Represented

/-! Exact computability through explicit surjective data representations.

Rational numbers use the already checked denominator-positive integer codes.
Lists and finite vectors retain their ordinary mathematical meaning: their
representations are simply lists and vectors of the corresponding codes.
The closure lemmas below prove actual Mathlib `Primrec` or `Computable`
programs, rather than identifying executable Lean code with computability.
-/

@[expose] public section

namespace MixedVolume.Represented

/-- Representation by a primitive-codable type with a surjective decoding function. -/
class Representation (α : Type) where
  /-- Type of codes representing elements of the given type. -/
  Code : Type
  instPrimcodable : Primcodable Code
  /-- Interpret each code as a value of the represented type. -/
  decode : Code → α
  onto : Function.Surjective decode

attribute [instance_reducible, instance] Representation.instPrimcodable

/-- Code type supplied by the chosen representation. -/
abbrev Code (α : Type) [Representation α] := Representation.Code α
/-- Decoding map supplied by the chosen representation. -/
abbrev decode {α : Type} [Representation α] : Code α → α := Representation.decode

@[reducible] instance (priority := 10) identityRepresentation (α : Type) [Primcodable α] :
    Representation α where
  Code := α
  instPrimcodable := inferInstance
  decode := id
  onto := Function.surjective_id

@[reducible] instance (priority := 2000) rationalRepresentation : Representation ℚ where
  Code := RationalCode.Code
  instPrimcodable := inferInstance
  decode := RationalCode.eval
  onto := RationalCode.eval_surjective

@[reducible] instance (priority := 1000) pairRepresentation (α β : Type)
    [Representation α] [Representation β] : Representation (α × β) where
  Code := Code α × Code β
  instPrimcodable := inferInstance
  decode x := (decode x.1, decode x.2)
  onto := by
    rintro ⟨a,b⟩
    obtain ⟨c,hc⟩ := Representation.onto a
    obtain ⟨d,hd⟩ := Representation.onto b
    exact ⟨(c,d),by simp [hc,hd]⟩

@[reducible] instance (priority := 1000) listRepresentation (α : Type) [Representation α] :
    Representation (List α) where
  Code := List (Code α)
  instPrimcodable := inferInstance
  decode x := x.map decode
  onto := by
    intro l
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons a l ih =>
      obtain ⟨c,hc⟩ := Representation.onto a
      obtain ⟨d,hd⟩ := ih
      exact ⟨c::d,by simp [hc,hd]⟩

@[reducible] instance (priority := 1000) functionRepresentation (n : ℕ) (α : Type)
    [Representation α] : Representation (Fin n → α) where
  Code := Fin n → Code α
  instPrimcodable := inferInstance
  decode x i := decode (x i)
  onto := by
    intro f
    classical
    choose c hc using fun i => Representation.onto (f i)
    exact ⟨c,funext hc⟩

/-- The function admits a primitive recursive implementation on codes. -/
def Primitive {α β : Type} [Representation α] [Representation β]
    (f : α → β) : Prop :=
  ∃ F : Code α → Code β, Primrec F ∧ ∀ c, decode (F c) = f (decode c)

/-- The function admits a computable implementation on codes. -/
def Effective {α β : Type} [Representation α] [Representation β]
    (f : α → β) : Prop :=
  ∃ F : Code α → Code β, Computable F ∧ ∀ c, decode (F c) = f (decode c)

namespace Primitive

variable {α β γ δ : Type} [Representation α] [Representation β]
  [Representation γ] [Representation δ]

theorem effective {f : α → β} (h : Primitive f) : Effective f := by
  obtain ⟨F,hF,he⟩ := h
  exact ⟨F,hF.to_comp,he⟩

theorem of_eq {f g : α → β} (hf : Primitive f) (h : ∀ x, f x = g x) :
    Primitive g := by
  obtain ⟨F,hF,he⟩ := hf
  exact ⟨F,hF,fun c => (he c).trans (h _)⟩

theorem comp {f : β → γ} {g : α → β} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f (g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨F ∘ G,hF.comp hG,fun c => by rw [Function.comp_apply,heF,heG]⟩

theorem id : Primitive (_root_.id : α → α) := ⟨_root_.id,Primrec.id,fun _ => rfl⟩

theorem const (b : β) : Primitive (fun _ : α => b) := by
  obtain ⟨c,hc⟩ := Representation.onto b
  exact ⟨fun _ => c,Primrec.const c,fun _ => hc⟩

theorem fst : Primitive (Prod.fst : α × β → α) :=
  ⟨Prod.fst,Primrec.fst,fun _ => rfl⟩

theorem snd : Primitive (Prod.snd : α × β → β) :=
  ⟨Prod.snd,Primrec.snd,fun _ => rfl⟩

theorem pair {f : α → β} {g : α → γ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => (f x,g x)) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  refine ⟨fun c => (F c,G c),Primrec.pair hF hG,?_⟩
  intro c
  exact Prod.ext (heF c) (heG c)

theorem nat {f : α → ℕ} (hf : Primitive f) :
    Primitive (fun x => (f x : ℚ)) := by
  obtain ⟨F,hF,he⟩ := hf
  exact ⟨fun c => RationalCode.nat (F c),RationalCode.nat_primrec.comp hF,
    fun c => by
      change RationalCode.eval (RationalCode.nat (F c)) = (f (decode c) : ℚ)
      rw [RationalCode.eval_nat]
      exact congrArg (fun n : ℕ => (n : ℚ)) (he c)⟩

theorem add {f g : α → ℚ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x + g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => RationalCode.add (F c) (G c),RationalCode.add_primrec.comp hF hG,
    fun c => (RationalCode.eval_add _ _).trans (congrArg₂ (·+·) (heF c) (heG c))⟩

theorem mul {f g : α → ℚ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x * g x) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  exact ⟨fun c => RationalCode.mul (F c) (G c),RationalCode.mul_primrec.comp hF hG,
    fun c => (RationalCode.eval_mul _ _).trans (congrArg₂ (·*·) (heF c) (heG c))⟩

theorem neg {f : α → ℚ} (hf : Primitive f) : Primitive (fun x => -f x) := by
  obtain ⟨F,hF,he⟩ := hf
  exact ⟨fun c => RationalCode.neg (F c),RationalCode.neg_primrec.comp hF,
    fun c => (RationalCode.eval_neg _).trans (congrArg Neg.neg (he c))⟩

theorem inv {f : α → ℚ} (hf : Primitive f) : Primitive (fun x => (f x)⁻¹) := by
  obtain ⟨F,hF,he⟩ := hf
  exact ⟨fun c => RationalCode.inv (F c),RationalCode.inv_primrec.comp hF,
    fun c => (RationalCode.eval_inv _).trans (congrArg Inv.inv (he c))⟩

theorem abs {f : α → ℚ} (hf : Primitive f) : Primitive (fun x => |f x|) := by
  obtain ⟨F,hF,he⟩ := hf
  exact ⟨fun c => RationalCode.abs (F c),RationalCode.abs_primrec.comp hF,
    fun c => (RationalCode.eval_abs _).trans (congrArg (fun q : ℚ => |q|) (he c))⟩

theorem sub {f g : α → ℚ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x - g x) :=
  (hf.add hg.neg).of_eq fun _ => (sub_eq_add_neg _ _).symm

theorem div {f g : α → ℚ} (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => f x / g x) :=
  (hf.mul hg.inv).of_eq fun _ => (div_eq_mul_inv _ _).symm

theorem pow {f : α → ℚ} (hf : Primitive f) (n : ℕ) :
    Primitive (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (α := α) (1 : ℚ))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem fin_app {n : ℕ} : Primitive (fun p : (Fin n → β) × Fin n => p.1 p.2) :=
  ⟨fun p => p.1 p.2,Primrec.fin_app,fun _ => rfl⟩

theorem fin_function {n : ℕ} {f : α → Fin n → β}
    (hf : ∀ i, Primitive (fun x => f x i)) : Primitive f := by
  classical
  choose F hF he using hf
  refine ⟨fun c i => F i c,Machines.Primrec.fin_function hF,?_⟩
  intro c
  exact funext fun i => he i c

theorem list_map {f : α → List β} {g : α × β → γ}
    (hf : Primitive f) (hg : Primitive g) :
    Primitive (fun x => (f x).map (fun y => g (x,y))) := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  refine ⟨fun c => (F c).map (fun d => G (c,d)),
    Primrec.list_map hF (Primrec₂.mk hG),?_⟩
  intro c
  change ((F c).map (fun d => G (c,d))).map decode =
    (f (decode c)).map (fun y => g (decode c,y))
  rw [List.map_map,←heF c]
  change (F c).map _ = ((F c).map decode).map _
  rw [List.map_map]
  congr 1
  funext d
  exact heG (c,d)

end Primitive

end MixedVolume.Represented

end

end Represented

end Papers.HeineShephard
