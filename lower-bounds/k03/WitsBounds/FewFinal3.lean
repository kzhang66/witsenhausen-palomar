module
public import WitsBounds.FewAbove3
public import WitsBounds.JointK3G0Top
public import WitsBounds.JointK3G1Top
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Close the strict Gaussian bound from the two joint root modules. -/
namespace WitsBounds

theorem k3 : above (3/10) 0.3127834805198 :=
  fromFew3
    ContactsV3.Row.FewK3G0P0.Fleet.compactRoot
    ContactsV3.Row.FewK3G1P0.Fleet.compactRoot

end WitsBounds
#check WitsBounds.k3
#print axioms WitsBounds.k3
