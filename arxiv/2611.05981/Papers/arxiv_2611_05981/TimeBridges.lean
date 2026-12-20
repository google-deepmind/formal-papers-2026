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

public import Papers.arxiv_2611_05981.TimeRoute
public import Papers.arxiv_2611_05981.Connect

/-!
# Bounded construction of the connecting segments
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

theorem bridges_length {n m b : ℕ} {F : Formula n m} {I : Finset (Fin m)}
    {x y : ℕ → Assignment n} {w : List (Fin n)} (h : connectBridges F I x y b = some w) :
    w.length ≤ b * (2 * n) := by
  induction b generalizing w with
  | zero =>
    rw [connectBridges] at h
    obtain rfl := Option.some.inj h
    simp
  | succ b ih =>
    rw [connectBridges] at h
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, he⟩ := Option.bind_eq_some_iff.mp hb
    obtain rfl := Option.some.inj he
    rw [List.length_append, Nat.succ_mul]
    exact Nat.add_le_add (ih ha) (path_length hc)

variable {Γ : World} {n m b : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {I : ∀ i, Finset (Fin (m i))} {x y t : ∀ i, ℕ → Assignment (n i)}
  {U : ∀ i, ℕ → Finset (Fin (n i))} {left right : ∀ i, List (Fin (n i))}

theorem Sequence.bridge (hx : Sequence Γ x) (hU : Sequence Γ U) :
    Sequence Γ (fun i ↦ bridgeSet (x i) (U i)) := by
  intro Δ ρ j hj
  exact ((hU ρ _ hj).union (hU ρ _ hj.succ)).union
    ((hx ρ _ hj).deltaSet (hx ρ _ hj.succ))

theorem Fast.bridges (hn : Fast Γ n) (hF : Fast Γ F) (hI : Fast Γ I) (hb : Fast Γ b)
    (hy : Sequence Γ y) (ht : Sequence Γ t) :
    Fast Γ (fun i ↦ connectBridges (F i) (I i) (y i) (t i) (b i)) := by
  refine hb.loop (fun i ↦ connectBridges (F i) (I i) (y i) (t i))
    (Fast.nil _ _).some ?_ ?_
  · intro Δ ρ j hj
    refine Fits.option ?_
    intro Θ σ w hw
    have hu := hn.small.along (ρ.comp σ)
    have hj' := ((hb.small.along ρ).mono hj).along σ
    exact hu.indices ((hj'.mul ((Small.const Θ 2).mul hu)).mono fun i ↦ bridges_length (hw i))
  · intro Δ ρ j _ hj hv
    simp only [connectBridges]
    have he := (hF.along ρ).findPath (hI.along ρ) (hy ρ j hj) (hy ρ _ hj.succ) (ht ρ j hj)
    refine hv.bindOption _ ?_
    intro Θ σ a ha _
    exact (he.along σ).bindOption _ fun τ _ hu _ ↦ ((ha.along τ).append hu).some

theorem Fast.assemble (hn : Fast Γ n) (hF : Fast Γ F) (hI : Fast Γ I) (hb : Fast Γ b)
    (hy : Sequence Γ y) (ht : Sequence Γ t) (hl : Fast Γ left) (hr : Fast Γ right) :
    Fast Γ (fun i ↦ assemblePath (F i) (I i) (y i) (t i) (b i) (left i) (right i)) := by
  unfold assemblePath
  exact (hn.bridges hF hI hb hy ht).mapOption _ fun ρ _ hp _ ↦
    ((hl.along ρ).append hp).append (hr.reverse.along ρ)

end

end

end Papers.arxiv_2611_05981.Time
