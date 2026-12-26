/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterLevels
public import WitsBenchmark.V14SavingOuterDebit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving Saving.Near
variable {ρ : ℝ} {i : ℕ}

/-- A sufficient certificate with 60 times 3 plus 64 inequalities.
The longest length and largest posterior radius suffice for the artificial cut. -/
def CutTests (p : Parameters) :=
  ∀ i : ℕ, i < 124 → ∀ q d : ℝ, Regime i q d →
    bill p (centerLo i) (centerHi i) (q-0.025) q (maxLength (centerHi i)) 0 0.46 <
      0.04 * leftEffort p (centerLo i+q) d

theorem cut_box (hi : IncomingData T f r a) (hj : i < 124)
    (ha : a ∈ Icc (centerLo i) (centerHi i)) (ρ : ℝ) :
    Box a (goal a ρ) r (centerLo i) (centerHi i) (goal a ρ-0.025) (goal a ρ)
      (maxLength (centerHi i)) 0 0.46 :=
  ⟨ha,end_values hj,⟨sub_le_self _ (by norm_num),le_rfl⟩,
    ⟨le_trans (by norm_num) (goal_bounds a ρ).1,(goal_bounds a ρ).2⟩,
    hi.length.2.trans (limits_monotone ha.2),⟨le_rfl,by norm_num⟩,Or.inr (Or.inr rfl)⟩

theorem cut_limit (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) (hx : CutTests p) :
    LimitTest T (R (p.fit T)) a := by
  intro ho
  let ρ := R (p.fit T) a
  obtain ⟨j,hj,hg,hh⟩ := center_grid (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨d,hd,hd',hc⟩ := goal_cover hh ρ
  have hb := cut_box hi hj hg ρ
  have hm := test_bill ht hk hp hi ho hb
  have hn := floor_cost hp (add_le_add hg.1 (le_refl (goal a ρ))) hd' hc
  exact not_le.mpr (hx j hj _ _ hd) (hn.trans hm)

theorem forced_exit (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41) (hx : CutTests p) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q :=
  find_exit ht hp (by rw [hk];norm_num) hi (cut_limit ht hk hp hi ha hx)


end Wits.Gaussian.V14.Geo.OuterTrial
