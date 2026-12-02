import Dary.RootCoverage
import Dary.CertLowRoot

namespace Dary.Root.Coverage

/-- The certified finite root comparison supplies the full nonternary
low-width case of the universal root induction. -/
theorem other_low_verified : OtherLow := by
  intro d k s x hd hi hp high hlt prior mid reg sh
  obtain ⟨len,gap,range,ps,_⟩:=reg
  exact CertLow.Room.low_root hd hi prior hlt hp high mid len range ps sh gap

end Dary.Root.Coverage
