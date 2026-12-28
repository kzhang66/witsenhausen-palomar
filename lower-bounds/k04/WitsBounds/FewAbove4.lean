module
public import WitsBounds.Conversion
public import WitsBounds.FewK4G0P0Table
public import WitsBounds.FewK4G0P12Table
public import WitsBounds.FewK4G1P0Table
public import WitsBounds.FewK4G1P12Table
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Only the integer roots for k = 4/10 are needed. -/
namespace WitsBounds

theorem fromFew4
    (r0_0 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK4G0P0.grid 0 [] xs → 47678365796 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK4G0P0.grid ContactsV3.Row.FewK4G0P0.links 0 [] xs)
    (r0_12 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK4G0P12.grid 0 [] xs → 47657259730 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK4G0P12.grid ContactsV3.Row.FewK4G0P12.links 0 [] xs)
    (r1_0 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK4G1P0.grid 0 [] xs → 45785894141 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK4G1P0.grid ContactsV3.Row.FewK4G1P0.links 0 [] xs)
    (r1_12 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK4G1P12.grid 0 [] xs → 45753557200 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK4G1P12.grid ContactsV3.Row.FewK4G1P12.links 0 [] xs) :
    above (4/10) 0.4739682537791 :=
  transfer (by norm_num) (ContactsV3.Few.K4.bound
    (ContactsV3.Row.FewK4G0P0.fromRoot r0_0)
    (ContactsV3.Row.FewK4G0P12.fromRoot r0_12)
    (ContactsV3.Row.FewK4G1P0.fromRoot r1_0)
    (ContactsV3.Row.FewK4G1P12.fromRoot r1_12))

end WitsBounds
#print axioms WitsBounds.fromFew4
