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

public import Papers.arxiv_2611_05981.TimeFuel

/-!
# Uniform running-time bound for the complete repair loop
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open LocalRepair

variable {Γ : World} {n k m : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {I : ∀ i, Finset (Fin (m i))} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, Clause (n i)} {v : ∀ i, Fin (n i)}
variable {t : ∀ i, TreeCode (n i) (m i)} {j : ∀ i, Fin (m i)} {b : Γ → ℕ}
variable {s : ∀ i, State (F i) (I i) (x i)} {p : ∀ i, Piece (F i) (I i) (x i)}
variable {curs : ∀ i, Cursor (F i) (I i) (x i)} {W : ∀ i, Finset (Fin (n i))}

theorem Fits.option {A : Γ → Type} [∀ i, Store (A i)] {o : ∀ i, Option (A i)}
    (h : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), (∀ i, o (ρ i) = Option.some (a i)) →
      Fits Δ a) : Fits Γ o := by
  let J := (i : Γ) × {a : A i // o i = Option.some a}
  let ρ := Access.index Γ (J := J) Sigma.fst
  obtain ⟨d, hd⟩ := h ρ (fun j ↦ j.2.val) (fun j ↦ j.2.property)
  apply ((Small.pow_scale Γ d).add (.const Γ 2)).mono
  intro i
  cases he : o i with
  | none => simp [code_none, Word.size]
  | some a =>
    have hb : (code a).size ≤ Γ.scale i ^ d := hd ⟨i, a, he⟩
    rw [code_some, Word.size, Word.size]
    omega

theorem Small.cursor (hn : Small Γ n) (hm : Small Γ m)
    (h : Small Γ (fun i ↦ forestSize (curs i))) : Fits Γ curs := by
  refine Fits.option ?_
  intro Δ ρ a he
  refine (Fits.bool (fun i ↦ (a i).1)).pair ?_
  apply (hn.along ρ).state (hm.along ρ)
  exact (h.along ρ).mono fun i ↦ by rw [he]; exact le_rfl

theorem Fast.tick (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x)
    (hc : Fast Γ curs) (hb : Fast Γ b) (hw : ∀ i j, (F i j).vars.card ≤ k i)
    (hk : Small Γ (fun i ↦ (k i + 1) ^ b i)) :
    Fast Γ (fun i ↦ Time.tick (b i) (curs i)) := by
  unfold Time.tick
  refine hc.bindOption _ ?_
  intro Δ ρ a ha _
  exact ha.fst.isTrue.ite ha.some ((hF.along ρ).inspect (hI.along ρ) (hx.along ρ)
    ha.snd (hb.along ρ) (fun i ↦ hw (ρ i)) (hk.along ρ))

theorem Fast.finish (hc : Fast Γ curs) : Fast Γ (fun i ↦ Time.finish (curs i)) := by
  unfold Time.finish
  exact hc.bindOption _ fun _ _ ha _ ↦ ha.fst.isTrue.ite ha.snd.some (Fast.none _ _)

theorem Fast.repairLoop (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x)
    (hW : Fast Γ W) (hb : Fast Γ b) (hw : ∀ i j, (F i j).vars.card ≤ k i)
    (hk : Small Γ (fun i ↦ (k i + 1) ^ b i)) {r : Γ → ℕ} (hr : Fast Γ r) :
    Fast Γ (fun i ↦ LocalRepair.loop (search (b i)) (r i)
      (LocalRepair.initial (F i) (I i) (x i) (W i))) := by
  let a (i : Γ) := Option.some (false, LocalRepair.initial (F i) (I i) (x i) (W i))
  have ha : Fast Γ a := ((Fast.bit Γ false).pair (hF.initial hW)).some
  have hc : Fast Γ (fun i ↦ (Time.tick (b i))^[r i] (a i)) := by
    refine hr.loop (fun i q ↦ (Time.tick (b i))^[q] (a i)) ha ?_ ?_
    · intro Δ ρ j hj
      apply (hx.dim.small.along ρ).cursor (hF.dim.small.along ρ)
      exact (hr.small.along ρ).mono fun i ↦ (forest_size _ _ _).trans (hj i)
    · intro Δ ρ j _ _ hv
      exact ((hF.along ρ).tick (hI.along ρ) (hx.along ρ) hv (hb.along ρ)
        (fun i ↦ hw (ρ i)) (hk.along ρ)).congr fun _ ↦ (Function.iterate_succ_apply' ..).symm
  exact hc.finish.congr fun _ ↦ loop_eq ..

theorem Fast.repairRun (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x)
    (hW : Fast Γ W) (hb : Fast Γ b) (hw : ∀ i j, (F i j).vars.card ≤ k i)
    (hk : Small Γ (fun i ↦ (k i + 1) ^ b i)) :
    Fast Γ (fun i ↦ LocalRepair.run (F := F i) (I := I i) (x := x i) (search (b i)) (W i)) := by
  have hr := (hx.dim.add (hx.dim.div (Fast.nat Γ 2))).succ
  have hu := hF.repairLoop hI hx hW hb hw hk hr
  unfold LocalRepair.run
  exact hu.mapOption _ fun ρ _ hs _ ↦
    hs.affected.pair ((hF.along ρ).target (hx.along ρ) hs)

end

end

end Papers.arxiv_2611_05981.Time
