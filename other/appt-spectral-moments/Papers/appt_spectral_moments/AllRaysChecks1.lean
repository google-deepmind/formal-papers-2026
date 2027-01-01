module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Sharp Spectral Moments for Absolutely PPT Qutrit-Qudit States",
Hexagon 2612.05292v1 (2026), https://hexagonmath.org/2612.05292v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/appt-spectral-moments/tree/dbaa12c30323a2c845c8b9e7432143196b185ff9
-/

public import Papers.appt_spectral_moments.ConeGen
public import Papers.appt_spectral_moments.AllRaysEngine
public import Papers.appt_spectral_moments.AllRaysData

/-!
# AllRaysChecks1

Kernel `decide` certificate checks (part 1: basic ray checks, small dimensions,
Groups 2A/2B, and Group-3 rays 38–53) for `other/appt-spectral-moments`
(Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open ConeGenData AllRaysData

instance : Inhabited Z9 := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Predicate checking whether a ray is either `RAY1` or passes small-dimension bounds. -/
def checkSmallOrRay1 (z : Z9) : Bool :=
  (z == ⟨2, 0, 0, 0, 0, 0, 0, 0, 1⟩) || checkSmallDims z

theorem rays6_all_basic_ok : rays6.all checkRayBasic = true := by decide

theorem rays6_all_smallDims_ok : rays6.all checkSmallOrRay1 = true := by decide

theorem group2A_all_ok :
    group2ACerts.all (fun p =>
      match rays6[p.1]? with
      | some z => checkGroup2A z p.2
      | none => false) = true := by decide

theorem group2B_all_ok :
    group2BIdxs.all (fun idx =>
      match rays6[idx]? with
      | some z => checkGroup2B z
      | none => false) = true := by decide

theorem g3_38_ok : checkG3Bpos
  (rays6[38]!) g3R38Rule g3R38Kge g3R38Dstart g3R38L0 g3R38CertD0 g3R38Subs g3R38Small =
  true := by decide

theorem g3_47_ok : checkG3Bpos
  (rays6[47]!) g3R47Rule g3R47Kge g3R47Dstart g3R47L0 g3R47CertD0 g3R47Subs g3R47Small =
  true := by decide

theorem g3_51_ok : checkG3Bpos
  (rays6[51]!) g3R51Rule g3R51Kge g3R51Dstart g3R51L0 g3R51CertD0 g3R51Subs g3R51Small =
  true := by decide

theorem g3_52_ok : checkG3Bpos
  (rays6[52]!) g3R52Rule g3R52Kge g3R52Dstart g3R52L0 g3R52CertD0 g3R52Subs g3R52Small =
  true := by decide

theorem g3_53_ok : checkG3Bpos
  (rays6[53]!) g3R53Rule g3R53Kge g3R53Dstart g3R53L0 g3R53CertD0 g3R53Subs g3R53Small =
  true := by decide

end APPTAllP

end

end Papers.appt_spectral_moments
