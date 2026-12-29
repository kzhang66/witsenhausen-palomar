module
public import WitsBounds.FewK5G0PM13Fee
public import WitsBounds.FewK5G0PM13Mass
public import WitsBounds.C3FewEnd
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Use the exact input grid for the finite root. -/
namespace ContactsV3.Row.FewK5G0PM13
open ContactsV3.Few.K5

theorem fromRoot (root : ∀ xs, Four.Row.Legal grid 0 [] xs → 63781497342 ≤ ContactsV3.Row.cost grid links 0 [] xs) :
    ContactsV3.Few.Table 28 4 coef stepSize (-1/3) w pm13 63781497342 :=
  ⟨⟨grid, links, rfl, rfl, fees, masses, root⟩⟩

end ContactsV3.Row.FewK5G0PM13
#print axioms ContactsV3.Row.FewK5G0PM13.fromRoot
