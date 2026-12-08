/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraNativeProbes
public import Papers.pisot.Pisot.AlgebraPatchPacking

public section

/-! The complete set of positioned starts determines a native suspension
point. Large exact windows give uniform closeness in every compatible metric. -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Papers.pisot.Pisot.Geometry

omit [AlphabetSize alphabetCard] in
private theorem integer_enumeration_unique (x y : ℤ → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hr : Set.range x = Set.range y) (h0 : x 0 = y 0) : x = y := by
  classical
  have hxy (k : ℤ) : ∃ j : ℤ, y j = x k := by
    change x k ∈ Set.range y
    rw [← hr]
    exact ⟨k,rfl⟩
  choose f hf using hxy
  have hmono : StrictMono f := fun a b hab ↦ hy.lt_iff_lt.mp (by simpa only [hf] using hx hab)
  have hsur : Function.Surjective f := by
    intro j
    obtain ⟨k,hk⟩ : y j ∈ Set.range x := hr.symm ▸ show y j ∈ Set.range y from ⟨j,rfl⟩
    exact ⟨k,hy.injective ((hf k).trans hk)⟩
  have hsucc (k : ℤ) : f (k+1)=f k+1 := by
    have hlt := hmono (show k<k+1 by omega)
    obtain ⟨j,hj⟩ := hsur (f k+1)
    by_contra! he
    have ha : k < j := hmono.lt_iff_lt.mp (by omega)
    have hb : j < k+1 := hmono.lt_iff_lt.mp (by omega)
    omega
  have hid (k : ℤ) : f k=k := by
    induction k using Int.induction_on with
    | zero => exact hy.injective ((hf 0).trans h0)
    | succ n ih => rw [hsucc,ih]
    | pred n ih =>
      have h := hsucc (-(n:ℤ)-1)
      rw [sub_add_cancel,ih] at h
      omega
  exact funext fun j ↦ by simpa only [hid] using (hf j).symm

theorem native_starts_ext (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (z w : Suspension σ ℓ)
    (h : ∀ i s, nativeTileAt σ ℓ z s i ↔ nativeTileAt σ ℓ w s i) : z = w := by
  obtain ⟨p,hp⟩ : ∃ p : CoverRow σ, Quot.mk (roofRelation σ ℓ) p = z := Quot.exists_rep _
  have htile : nativeTileAt σ ℓ z (-p.2) (p.1.val 0) := ⟨p,hp,rfl,rfl⟩
  obtain ⟨q,hq,hs,_⟩ := (h _ _).mp htile
  have h0 : nativeVertex σ ℓ p 0 = nativeVertex σ ℓ q 0 := by
    simpa [nativeVertex] using hs.symm
  have htr (a b : CoverRow σ) (hab : ∀ i s, nativeTileAt σ ℓ (Quot.mk (roofRelation σ ℓ) a) s i →
      nativeTileAt σ ℓ (Quot.mk (roofRelation σ ℓ) b) s i) (k : ℤ) :
      ∃ j : ℤ, nativeVertex σ ℓ b j = nativeVertex σ ℓ a k ∧ nativeVertexLabel σ ℓ b j =
          nativeVertexLabel σ ℓ a k := by
    have ha := (nativeTileAt_iff_integer_return σ ℓ a (nativeVertex σ ℓ a k) (nativeVertexLabel σ
        ℓ a k)).mpr
      ⟨k,rfl,rfl⟩
    exact (nativeTileAt_iff_integer_return σ ℓ b _ _).mp (hab _ _ ha)
  have hpq (i s) : nativeTileAt σ ℓ (Quot.mk (roofRelation σ ℓ) p) s i ↔
      nativeTileAt σ ℓ (Quot.mk (roofRelation σ ℓ) q) s i := by rw [hp,hq]; exact h i s
  have h₁ := htr p q (fun i s ↦ (hpq i s).mp)
  have h₂ := htr q p (fun i s ↦ (hpq i s).mpr)
  have hr : Set.range (nativeVertex σ ℓ p) = Set.range (nativeVertex σ ℓ q) := by
    ext s
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨j,hj,_⟩ := h₁ k
      exact ⟨j,hj⟩
    · rintro ⟨k,rfl⟩
      obtain ⟨j,hj,_⟩ := h₂ k
      exact ⟨j,hj⟩
  have he := integer_enumeration_unique _ _ (strictMono_nativeVertex σ ℓ hℓ p)
    (strictMono_nativeVertex σ ℓ hℓ q) hr h0
  have hrow : p.1 = q.1 := by
    apply Subtype.ext
    funext k
    obtain ⟨j,hj,hi⟩ := h₁ k
    have hjk := (strictMono_nativeVertex σ ℓ hℓ q).injective (hj.trans (congrFun he k))
    rw [hjk, nativeVertexLabel_eq_symbol, nativeVertexLabel_eq_symbol] at hi
    exact hi.symm
  exact hp.symm.trans ((congrArg (Quot.mk (roofRelation σ ℓ)) (Prod.ext hrow
      (by linarith))).trans hq)

theorem agreeOnStarts_all_ext (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (z w : Suspension σ ℓ) (h : ∀ R : ℝ, agreeOnStarts σ ℓ z w R) : z = w :=
  native_starts_ext σ ℓ hℓ z w (fun i s ↦ h |s| i s le_rfl)

end Papers.pisot.Pisot.Native
