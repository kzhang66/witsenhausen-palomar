module
public import WitsBounds.FewK5G0P0Base
public import WitsBounds.C3Few5
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Verify all integer movements and adjacent-link prices. -/
namespace ContactsV3.Row.FewK5G0P0
open ContactsV3.Few.K5
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768

theorem feq : grid.fees = ContactsV3.Thirds.moveRows grid.n grid.r 1 A B p0N wN := by
  decide +kernel

theorem leq : ContactsV3.Row.linksOK grid links p0N wN = true := by
  decide +kernel

theorem fees : Fees grid links w p0 coef stepSize 0 :=
  ContactsV3.Thirds.fees_of_rows (g := grid) (links := links) (w := wN)
    (by decide +kernel) valid0 feq leq

end ContactsV3.Row.FewK5G0P0
#print axioms ContactsV3.Row.FewK5G0P0.fees
