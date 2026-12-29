module
public import WitsBounds.FewK5G0P0Fee
public import WitsBounds.FewK5G0P0Mass
public import WitsBounds.C3FewEnd
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Use the exact input grid for the finite root. -/
namespace ContactsV3.Row.FewK5G0P0
open ContactsV3.Few.K5

theorem fromRoot (root : ∀ xs, Four.Row.Legal grid 0 [] xs → 63765900056 ≤ ContactsV3.Row.cost grid links 0 [] xs) :
    ContactsV3.Few.Table 28 4 coef stepSize 0 w p0 63765900056 :=
  ⟨⟨grid, links, rfl, rfl, fees, masses, root⟩⟩

end ContactsV3.Row.FewK5G0P0
#print axioms ContactsV3.Row.FewK5G0P0.fromRoot
