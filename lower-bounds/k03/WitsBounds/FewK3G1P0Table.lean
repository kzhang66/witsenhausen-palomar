module
public import WitsBounds.FewK3G1P0Fee
public import WitsBounds.FewK3G1P0Mass
public import WitsBounds.C3FewEnd
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Use the exact input grid for the finite root. -/
namespace ContactsV3.Row.FewK3G1P0
open ContactsV3.Few.K3

theorem fromRoot (root : ∀ xs, Four.Row.Legal grid 0 [] xs → 31262246407 ≤ ContactsV3.Row.cost grid links 0 [] xs) :
    ContactsV3.Few.Table 27 5 coef stepSize 0 v p0 31262246407 :=
  ⟨⟨grid, links, rfl, rfl, fees, masses, root⟩⟩

end ContactsV3.Row.FewK3G1P0
#print axioms ContactsV3.Row.FewK3G1P0.fromRoot
