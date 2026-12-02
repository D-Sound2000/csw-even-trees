import Dary.LeafTernaryAssembly
import Dary.TernarySeedAll
import Dary.TernarySmallAll
import Dary.TernaryCompactAll

namespace Dary.Root.Coverage

/-- Source-level ternary extremality for every seed through width 15; all
finite premises are furnished by kernel-checked source-count certificates. -/
theorem ternary_base_verified : TernaryBase :=
  TernaryEndpoint.seed_base (fun _ _ sl sh gap near=>Triple.FiniteSeed.cells sl sh gap near)
    (fun lo hi ps sh gap near=>TernaryEndpoint.Small.rows lo hi ps sh gap near)

/-- The complete finite-width/compact-capacity ternary box, uniform in the
middle branch, has a verified transfer for every specified root. -/
theorem ternary_low_verified : TernaryLow :=
  TernaryEndpoint.compact_low TernaryEndpoint.Compact.rows

end Dary.Root.Coverage
