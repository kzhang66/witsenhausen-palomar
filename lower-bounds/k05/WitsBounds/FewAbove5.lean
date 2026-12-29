module
public import WitsBounds.Conversion
public import WitsBounds.FewK5G0P0Table
public import WitsBounds.FewK5G0P13Table
public import WitsBounds.FewK5G0PM13Table
public import WitsBounds.FewK5G1P0Table
public import WitsBounds.FewK5G1P13Table
public import WitsBounds.FewK5G1PM13Table
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Only the integer roots for k = 5/10 are needed. -/
namespace WitsBounds

theorem fromFew5
    (r0_0 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK5G0P0.grid 0 [] xs → 63765900056 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK5G0P0.grid ContactsV3.Row.FewK5G0P0.links 0 [] xs)
    (r0_13 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK5G0P13.grid 0 [] xs → 63781511176 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK5G0P13.grid ContactsV3.Row.FewK5G0P13.links 0 [] xs)
    (r0_m13 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK5G0PM13.grid 0 [] xs → 63781497342 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK5G0PM13.grid ContactsV3.Row.FewK5G0PM13.links 0 [] xs)
    (r1_0 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK5G1P0.grid 0 [] xs → 62969246981 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK5G1P0.grid ContactsV3.Row.FewK5G1P0.links 0 [] xs)
    (r1_13 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK5G1P13.grid 0 [] xs → 62986642462 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK5G1P13.grid ContactsV3.Row.FewK5G1P13.links 0 [] xs)
    (r1_m13 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK5G1PM13.grid 0 [] xs → 62988904390 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK5G1PM13.grid ContactsV3.Row.FewK5G1PM13.links 0 [] xs) :
    above (5/10) 0.6353741076769 :=
  transfer (by norm_num) (ContactsV3.Few.K5.bound
    (ContactsV3.Row.FewK5G0P0.fromRoot r0_0)
    (ContactsV3.Row.FewK5G0P13.fromRoot r0_13)
    (ContactsV3.Row.FewK5G0PM13.fromRoot r0_m13)
    (ContactsV3.Row.FewK5G1P0.fromRoot r1_0)
    (ContactsV3.Row.FewK5G1P13.fromRoot r1_13)
    (ContactsV3.Row.FewK5G1PM13.fromRoot r1_m13))

end WitsBounds
#print axioms WitsBounds.fromFew5
