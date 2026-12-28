module
public import WitsBounds.FewAbove5
public import WitsBounds.JointK5G0Top
public import WitsBounds.JointK5G1Top
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Close the strict Gaussian bound from the two joint root modules. -/
namespace WitsBounds

theorem k5 : above (5/10) 0.6353741076769 :=
  fromFew5
    ContactsV3.Row.FewK5G0P0.Fleet.compactRoot
    ContactsV3.Row.FewK5G0P13.Fleet.compactRoot
    ContactsV3.Row.FewK5G0PM13.Fleet.compactRoot
    ContactsV3.Row.FewK5G1P0.Fleet.compactRoot
    ContactsV3.Row.FewK5G1P13.Fleet.compactRoot
    ContactsV3.Row.FewK5G1PM13.Fleet.compactRoot

end WitsBounds
#check WitsBounds.k5
#print axioms WitsBounds.k5
