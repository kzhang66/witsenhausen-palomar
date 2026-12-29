module
public import WitsBounds.FewK5G0P13Fee
public import WitsBounds.FewK5G0P13Mass
public import WitsBounds.C3FewEnd
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Use the exact input grid for the finite root. -/
namespace ContactsV3.Row.FewK5G0P13
open ContactsV3.Few.K5

theorem fromRoot (root : ∀ xs, Four.Row.Legal grid 0 [] xs → 63781511176 ≤ ContactsV3.Row.cost grid links 0 [] xs) :
    ContactsV3.Few.Table 28 4 coef stepSize (1/3) w p13 63781511176 :=
  ⟨⟨grid, links, rfl, rfl, fees, masses, root⟩⟩

end ContactsV3.Row.FewK5G0P13
#print axioms ContactsV3.Row.FewK5G0P13.fromRoot
