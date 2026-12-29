module
public import WitsBounds.FewK5G1PM13Fee
public import WitsBounds.FewK5G1PM13Mass
public import WitsBounds.C3FewEnd
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Use the exact input grid for the finite root. -/
namespace ContactsV3.Row.FewK5G1PM13
open ContactsV3.Few.K5

theorem fromRoot (root : ∀ xs, Four.Row.Legal grid 0 [] xs → 62988904390 ≤ ContactsV3.Row.cost grid links 0 [] xs) :
    ContactsV3.Few.Table 28 4 coef stepSize (-1/3) v pm13 62988904390 :=
  ⟨⟨grid, links, rfl, rfl, fees, masses, root⟩⟩

end ContactsV3.Row.FewK5G1PM13
#print axioms ContactsV3.Row.FewK5G1PM13.fromRoot
