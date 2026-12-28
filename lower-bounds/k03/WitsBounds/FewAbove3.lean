module
public import WitsBounds.Conversion
public import WitsBounds.FewK3G0P0Table
public import WitsBounds.FewK3G1P0Table
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Only the integer roots for k = 3/10 are needed. -/
namespace WitsBounds

theorem fromFew3
    (r0_0 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK3G0P0.grid 0 [] xs → 31521022988 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK3G0P0.grid ContactsV3.Row.FewK3G0P0.links 0 [] xs)
    (r1_0 : ∀ xs, Four.Row.Legal ContactsV3.Row.FewK3G1P0.grid 0 [] xs → 31262246407 ≤ ContactsV3.Row.cost ContactsV3.Row.FewK3G1P0.grid ContactsV3.Row.FewK3G1P0.links 0 [] xs) :
    above (3/10) 0.3127834805198 :=
  transfer (by norm_num) (ContactsV3.Few.K3.bound
    (ContactsV3.Row.FewK3G0P0.fromRoot r0_0)
    (ContactsV3.Row.FewK3G1P0.fromRoot r1_0))

end WitsBounds
#print axioms WitsBounds.fromFew3
