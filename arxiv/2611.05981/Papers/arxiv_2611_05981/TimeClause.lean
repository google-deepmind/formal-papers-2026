module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PolyChoice

/-!
# Assignments and clause tests
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open BooleanFunction

/-- A clause stores its scope followed by a full sign table. -/
instance {n : ℕ} : Store (Clause n) := ⟨fun c ↦ code (c.vars, c.sign)⟩

instance {n : ℕ} : Separates (Clause n) where
  inj := by
    rintro ⟨s, x⟩ ⟨t, y⟩ h
    change code (s, x) = code (t, y) at h
    rw [Separates.inj.eq_iff, Prod.mk.injEq] at h
    exact congrArg₂ Clause.mk h.1 h.2

variable {Γ : World} {n k m : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {I : ∀ i, Finset (Fin (m i))} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, Clause (n i)} {v : ∀ i, Fin (n i)}

theorem Small.assignment (hn : Small Γ n) (x : ∀ i, Assignment (n i)) : Fits Γ x :=
  Fits.array hn fun _ _ ↦ Fits.bool _

theorem Small.clause (hn : Small Γ n) (c : ∀ i, Clause (n i)) : Fits Γ c :=
  (hn.setFin (fun i ↦ (c i).vars)).pair (hn.assignment fun i ↦ (c i).sign)

theorem Small.formula (hn : Small Γ n) (hm : Small Γ m) (F : ∀ i, Formula (n i) (m i)) :
    Fits Γ F :=
  Fits.array hm fun ρ a ↦ (hn.along ρ).clause (fun i ↦ F (ρ i) (a i))

theorem Fast.vars (hc : Fast Γ c) : Fast Γ (fun i ↦ (c i).vars) := hc.raw.head

theorem Fast.sign (hc : Fast Γ c) : Fast Γ (fun i ↦ (c i).sign) := hc.raw.tail

theorem Fast.notBit {b : Γ → Bool} (hb : Fast Γ b) : Fast Γ (fun i ↦ !(b i)) :=
  (hb.isTrue.ite (Fast.bit Γ false) (.bit Γ true)).congr fun i ↦ by
    cases b i <;> rfl

theorem Fast.satVars (hc : Fast Γ c) (hx : Fast Γ x) :
    Fast Γ (fun i ↦ sat (c i) (x i)) := by
  unfold sat
  exact hc.vars.filterSet _ fun ρ a ha _ ↦
    ((hx.along ρ).lookup ha).eq ((hc.sign.along ρ).lookup ha)

theorem Fast.forces (hc : Fast Γ c) (hx : Fast Γ x) (hv : Fast Γ v) :
    Test Γ (fun i ↦ Forces (c i) (x i) (v i)) :=
  (hc.satVars hx).eq hv.single

theorem Fast.satisfies (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) :
    Test Γ (fun i ↦ Satisfies (F i) (I i) (x i)) := by
  unfold Satisfies
  exact hI.ball _ fun ρ j hj _ ↦
    (((hF.along ρ).lookup hj).satVars (hx.along ρ)).nonempty

theorem Fast.fullSat (hF : Fast Γ F) (hx : Fast Γ x) :
    Test Γ (fun i ↦ Satisfies (F i) univ (x i)) :=
  hF.satisfies hF.dim.univFin hx

theorem Fast.deltaSet (hx : Fast Γ x) (hz : Fast Γ z) :
    Fast Γ (fun i ↦ delta (x i) (z i)) := by
  unfold delta
  exact hx.dim.univFin.filterSet _ fun ρ a ha _ ↦
    ((hx.along ρ).lookup ha).ne ((hz.along ρ).lookup ha)

theorem Fast.distance (hx : Fast Γ x) (hz : Fast Γ z) :
    Fast Γ (fun i ↦ hammingDist (x i) (z i)) :=
  (hx.deltaSet hz).card

theorem Fast.flip (hv : Fast Γ v) (hx : Fast Γ x) :
    Fast Γ (fun i ↦ flipCoord (v i) (x i)) := by
  refine hx.dim.array _ ?_
  intro Δ ρ a ha
  have hu := hx.along ρ
  have hb := (hx.lookup hv).notBit.along ρ
  exact ((ha.eq (hv.along ρ)).ite hb (hu.lookup ha)).congr fun i ↦ by
    simp only [flipCoord_def, Function.update_apply]

end

end

end Papers.arxiv_2611_05981.Time
