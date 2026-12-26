/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAdoptEntries
public import WitsBenchmark.V14GeoBareAudit
public import WitsBenchmark.V14GeoBareEntry1079_F
public import WitsBenchmark.WarmReplayGeoExit

@[expose] public section

-- V14GeoAdoptAudit be4ea1d2e66a1f731e3a5c02c0f0f412c1b4b2882d8c6b4593f71120b9d1ced5
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

theorem ledger_audit : Audited (liftLedger Bare.tabLedger) := by
  constructor
  · intro n
    change ticketOK (lockAt (n%4241)) = true
    rw [← adopt_ticket]
    exact Bare.lockProof4241 adopt_locks _ (Nat.mod_lt n (by decide))
  · intro i
    exact (adopt_row _).symm.trans (Bare.supplyProof adopt_seed i)
  · refine ⟨Bare.denseAt,?_,?_⟩
    · intro i hi
      exact (Bare.matchAll i hi).trans (adopt_density i)
    · intro i
      exact (adopt_bill _ _).symm.trans (Bare.tollProof i)
  intro i hi
  exact (adopt_entry i).symm.trans (Bare.throughEntry1086 adopt_earlier i hi)

theorem adopt_good {t : Bare.Tile} {w : ℕ} (hp : p.σ=5)
    (h : Bare.fitTree Bare.tabLedger n t w = true) : Settled p (liftTile t) :=
  fit_tree_sound hp tails_verified sheet_verified ledger_audit ((adopt_tree _ _ _ _).symm.trans h)

end Wits.Gaussian.V14.Geo

end
end
