/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionShiftedEdge
public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.Tactic

/-! # A lower bound on the increments of the shifted population edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set

/-- The critical point for the smaller parameter remains an admissible trial point
for the larger parameter. The integral in the edge map can only increase there. -/
theorem companionShiftedEdge_increment {γx γy x y a b : ℝ} (hγx : 0 < γx) (hγy : 0 < γy)
    (hy : 0 < y) (ha : 0 < a) (hab : a ≤ b) (hbH : b^2 < companionHatEdge γy y) :
    x*(b-a) ≤ companionShiftedEdge γx γy x y b - companionShiftedEdge γx γy x y a := by
  let H := companionHatEdge γy y
  let μ := companionHatLaw γy y
  let u := companionSchurCriticalPoint γx γy y a
  have hb := ha.trans_le hab
  have hsq := pow_le_pow_left₀ ha.le hab 2
  have haH : a^2 < H := hsq.trans_lt hbH
  have hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H := ridgeHatLaw_ae_mem (sq_nonneg _) hy
    (companionMarchenkoPastur_ae_mem _ hγy)
  have hua : u ∈ Ioo 0 (a/(H-a^2)) := (companionSchurCriticalPoint_spec hγx hγy hy ha haH).1
  have hpole : a/(H-a^2) ≤ b/(H-b^2) := calc
    _ ≤ a/(H-b^2) := div_le_div_of_nonneg_left ha.le (sub_pos.mpr hbH) (sub_le_sub_left hsq H)
    _ ≤ _ := div_le_div_of_nonneg_right hab (sub_pos.mpr hbH).le
  have hub : u ∈ Ioo 0 (b/(H-b^2)) := ⟨hua.1, hua.2.trans_le hpole⟩
  have hmap : hatLimitMap μ γx a u ≤ hatLimitMap μ γx b u := by
    unfold hatLimitMap
    apply add_le_add_right
    apply integral_mono_ae (hatMapKernel_integrable μ hs ha haH hua)
      (hatMapKernel_integrable μ hs hb hbH hub)
    filter_upwards [hs] with s h
    have hr : a-s/a ≤ b-s/b := sub_le_sub hab (div_le_div_of_nonneg_left h.1 ha hab)
    apply (div_le_div_iff₀ (hatDen_pos ha haH hua h.2) (hatDen_pos hb hbH hub h.2)).mpr
    linarith only [hr]
  have htop := companionHatMap_le_at_criticalPoint hγx hγy hy hb hbH hub
  change x*(b-a) ≤ (b*x + hatLimitMap μ γx b (companionSchurCriticalPoint γx γy y b)) -
    (a*x + hatLimitMap μ γx a u)
  linarith only [hmap.trans htop]

/-- For a positive first-view penalty, the shifted population edge is strictly increasing
on the entire positive interval before the hat endpoint. -/
theorem companionShiftedEdge_strictMonoOn {γx γy x y : ℝ} (hγx : 0 < γx) (hγy : 0 < γy)
    (hx : 0 < x) (hy : 0 < y) :
    StrictMonoOn (companionShiftedEdge γx γy x y) (Ioo 0 (Real.sqrt (companionHatEdge γy y))) := by
  intro a ha b hb hab
  have hinc := companionShiftedEdge_increment (x := x) hγx hγy hy ha.1 hab.le
    ((Real.lt_sqrt hb.1.le).mp hb.2)
  exact sub_pos.mp ((mul_pos hx (sub_pos.mpr hab)).trans_le hinc)

end Papers.arxiv_2612_50207
