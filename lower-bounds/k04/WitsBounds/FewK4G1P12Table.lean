module
public import WitsBounds.FewK4G1P12Fee
public import WitsBounds.FewK4G1P12Mass
public import WitsBounds.C3FewEnd
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Use the exact input grid for the finite root. -/
namespace ContactsV3.Row.FewK4G1P12
open ContactsV3.Few.K4

theorem fromRoot (root : ∀ xs, Four.Row.Legal grid 0 [] xs → 44653557200 ≤ ContactsV3.Row.cost grid links 0 [] xs) :
    ContactsV3.Few.Table 28 4 coef stepSize (1/2) v p12 44653557200 :=
  ⟨⟨grid, links, rfl, rfl, fees, masses, root⟩⟩

end ContactsV3.Row.FewK4G1P12
#print axioms ContactsV3.Row.FewK4G1P12.fromRoot
