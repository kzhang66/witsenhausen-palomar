module
public import WitsBounds.FewK4G0P0Fee
public import WitsBounds.FewK4G0P0Mass
public import WitsBounds.C3FewEnd
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Use the exact input grid for the finite root. -/
namespace ContactsV3.Row.FewK4G0P0
open ContactsV3.Few.K4

theorem fromRoot (root : ∀ xs, Four.Row.Legal grid 0 [] xs → 47671365796 ≤ ContactsV3.Row.cost grid links 0 [] xs) :
    ContactsV3.Few.Table 28 4 coef stepSize 0 w p0 47671365796 :=
  ⟨⟨grid, links, rfl, rfl, fees, masses, root⟩⟩

end ContactsV3.Row.FewK4G0P0
#print axioms ContactsV3.Row.FewK4G0P0.fromRoot
