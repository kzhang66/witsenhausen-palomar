module
public import WitsBounds.FewK4G1P12Base
public import WitsBounds.C3Few4
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Verify all integer movements and adjacent-link prices. -/
namespace ContactsV3.Row.FewK4G1P12
open ContactsV3.Few.K4
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768

theorem feq : grid.fees = ContactsV3.Row.moveRows grid.n grid.r 3 A B p12N vN := by
  decide +kernel

theorem leq : ContactsV3.Row.linksOK grid links p12N vN = true := by
  decide +kernel

theorem fees : Fees grid links v p12 coef stepSize (1/2) :=
  ContactsV3.Row.fees_of_rows (g := grid) (links := links) (w := vN)
    (by decide +kernel) valid12 feq leq

end ContactsV3.Row.FewK4G1P12
#print axioms ContactsV3.Row.FewK4G1P12.fees
