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
# AllRaysChecks2

Kernel `decide` certificate checks (part 2: Group-3 rays 54–107) for
`other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open ConeGenData AllRaysData

/-- Local default `Inhabited Z9` instance for `rays6[idx]!` lookups in part 2. -/
local instance instInhabitedZ9Checks2 : Inhabited Z9 := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

theorem g3_54_ok : checkG3Bpos
  (rays6[54]!) g3R54Rule g3R54Kge g3R54Dstart g3R54L0 g3R54CertD0 g3R54Subs g3R54Small =
  true := by decide

theorem g3_60_ok : checkG3Bpos
  (rays6[60]!) g3R60Rule g3R60Kge g3R60Dstart g3R60L0 g3R60CertD0 g3R60Subs g3R60Small =
  true := by decide

theorem g3_61_ok : checkG3Bpos
  (rays6[61]!) g3R61Rule g3R61Kge g3R61Dstart g3R61L0 g3R61CertD0 g3R61Subs g3R61Small =
  true := by decide

theorem g3_70_ok : checkG3Ray70
  (rays6[70]!) g3R70Rule g3R70CertD0 g3R70Subs g3R70S4sub g3R70Small = true := by decide

theorem g3_73_ok : checkG3Bpos
  (rays6[73]!) g3R73Rule g3R73Kge g3R73Dstart g3R73L0 g3R73CertD0 g3R73Subs g3R73Small =
  true := by decide

theorem g3_74_ok : checkG3Bpos
  (rays6[74]!) g3R74Rule g3R74Kge g3R74Dstart g3R74L0 g3R74CertD0 g3R74Subs g3R74Small =
  true := by decide

theorem g3_84_ok : checkG3B0 (rays6[84]!) g3R84Rule g3R84Dim0 g3R84CertD0 g3R84Subs =
  true := by decide

theorem g3_96_ok : checkG3Bpos
  (rays6[96]!) g3R96Rule g3R96Kge g3R96Dstart g3R96L0 g3R96CertD0 g3R96Subs g3R96Small =
  true := by decide

theorem g3_97_ok : checkG3Bpos
  (rays6[97]!) g3R97Rule g3R97Kge g3R97Dstart g3R97L0 g3R97CertD0 g3R97Subs g3R97Small =
  true := by decide

theorem g3_107_ok : checkG3Bpos
  (rays6[107]!) g3R107Rule g3R107Kge g3R107Dstart g3R107L0 g3R107CertD0 g3R107Subs g3R107Small =
  true := by decide

end APPTAllP

end

end Papers.appt_spectral_moments
