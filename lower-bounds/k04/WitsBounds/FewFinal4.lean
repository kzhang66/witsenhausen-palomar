module
public import WitsBounds.FewAbove4
public import WitsBounds.JointK4G0Top
public import WitsBounds.JointK4G1Top
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Close the strict Gaussian bound from the two joint root modules. -/
namespace WitsBounds

theorem k4 : above (4/10) 0.4739682537791 :=
  fromFew4
    ContactsV3.Row.FewK4G0P0.Fleet.compactRoot
    ContactsV3.Row.FewK4G0P12.Fleet.compactRoot
    ContactsV3.Row.FewK4G1P0.Fleet.compactRoot
    ContactsV3.Row.FewK4G1P12.Fleet.compactRoot

end WitsBounds
#check WitsBounds.k4
#print axioms WitsBounds.k4
