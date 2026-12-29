module
public import WitsBounds.FewK5G1P13Fee
public import WitsBounds.FewK5G1P13Mass
public import WitsBounds.C3FewEnd
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Use the exact input grid for the finite root. -/
namespace ContactsV3.Row.FewK5G1P13
open ContactsV3.Few.K5

theorem fromRoot (root : ∀ xs, Four.Row.Legal grid 0 [] xs → 62986642462 ≤ ContactsV3.Row.cost grid links 0 [] xs) :
    ContactsV3.Few.Table 28 4 coef stepSize (1/3) v p13 62986642462 :=
  ⟨⟨grid, links, rfl, rfl, fees, masses, root⟩⟩

end ContactsV3.Row.FewK5G1P13
#print axioms ContactsV3.Row.FewK5G1P13.fromRoot
