module
public import WitsBounds.FewK5G0PM13Base
public import WitsBounds.C3Few5
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Verify all integer movements and adjacent-link prices. -/
namespace ContactsV3.Row.FewK5G0PM13
open ContactsV3.Few.K5
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768

theorem feq : grid.fees = ContactsV3.Thirds.moveRows grid.n grid.r 0 A B pm13N wN := by
  decide +kernel

theorem leq : ContactsV3.Row.linksOK grid links pm13N wN = true := by
  decide +kernel

theorem fees : Fees grid links w pm13 coef stepSize (-1/3) :=
  ContactsV3.Thirds.fees_of_rows (g := grid) (links := links) (w := wN)
    (by decide +kernel) validm13 feq leq

end ContactsV3.Row.FewK5G0PM13
#print axioms ContactsV3.Row.FewK5G0PM13.fees
