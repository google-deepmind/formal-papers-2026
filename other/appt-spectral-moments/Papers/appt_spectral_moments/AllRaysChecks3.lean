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
# AllRaysChecks3

Kernel `decide` certificate checks (part 3: Group-3 rays 108–130) for
`other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open ConeGenData AllRaysData

/-- Local default `Inhabited Z9` instance for `rays6[idx]!` lookups in part 3. -/
local instance instInhabitedZ9Checks3 : Inhabited Z9 := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

theorem g3_108_27_ok : checkG3B0Fixed
  (rays6[108]!) g3R108Rule 27 g3R108CertD0R27 g3R108Subs27 = true := by decide

theorem g3_108_30_ok : checkG3B0Fixed
  (rays6[108]!) g3R108Rule 30 g3R108CertD0R30 g3R108Subs30 = true := by decide

theorem g3_108_33_ok : checkG3B0Fixed
  (rays6[108]!) g3R108Rule 33 g3R108CertD0R33 g3R108Subs33 = true := by decide

theorem g3_108_36_ok : checkG3B0
  (rays6[108]!) g3R108Rule 36 g3R108CertD0R36 g3R108Subs36 = true := by decide

theorem g3_113_ok : checkG3Bpos
  (rays6[113]!) g3R113Rule g3R113Kge g3R113Dstart g3R113L0 g3R113CertD0 g3R113Subs g3R113Small =
  true := by decide

theorem g3_114_ok : checkG3Bpos
  (rays6[114]!) g3R114Rule g3R114Kge g3R114Dstart g3R114L0 g3R114CertD0 g3R114Subs g3R114Small =
  true := by decide

theorem g3_116_ok : checkG3B0
  (rays6[116]!) g3R116Rule g3R116Dim0 g3R116CertD0 g3R116Subs = true := by decide

theorem g3_118_ok : checkG3Bpos
  (rays6[118]!) g3R118Rule g3R118Kge g3R118Dstart g3R118L0 g3R118CertD0 g3R118Subs g3R118Small =
  true := by decide

theorem g3_119_ok : checkG3Bpos
  (rays6[119]!) g3R119Rule g3R119Kge g3R119Dstart g3R119L0 g3R119CertD0 g3R119Subs g3R119Small =
  true := by decide

theorem g3_122_ok : checkG3Bpos
  (rays6[122]!) g3R122Rule g3R122Kge g3R122Dstart g3R122L0 g3R122CertD0 g3R122Subs g3R122Small =
  true := by decide

theorem g3_124_ok : checkG3Bpos
  (rays6[124]!) g3R124Rule g3R124Kge g3R124Dstart g3R124L0 g3R124CertD0 g3R124Subs g3R124Small =
  true := by decide

theorem g3_126_ok : checkG3Bpos
  (rays6[126]!) g3R126Rule g3R126Kge g3R126Dstart g3R126L0 g3R126CertD0 g3R126Subs g3R126Small =
  true := by decide

theorem g3_128_ok : checkG3Bpos
  (rays6[128]!) g3R128Rule g3R128Kge g3R128Dstart g3R128L0 g3R128CertD0 g3R128Subs g3R128Small =
  true := by decide

theorem g3_129_ok : checkG3Bpos
  (rays6[129]!) g3R129Rule g3R129Kge g3R129Dstart g3R129L0 g3R129CertD0 g3R129Subs g3R129Small =
  true := by decide

theorem g3_130_ok : checkG3Bpos
  (rays6[130]!) g3R130Rule g3R130Kge g3R130Dstart g3R130L0 g3R130CertD0 g3R130Subs g3R130Small =
  true := by decide

end APPTAllP

end

end Papers.appt_spectral_moments
