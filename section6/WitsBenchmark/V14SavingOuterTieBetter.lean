/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTieAfter
public import WitsBenchmark.V14SavingRowLower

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


open Saving
variable {i j : ℕ} {D V : ℝ}

def better (v d D : ℝ) (j : ℕ) :=
  if j < 194 then
    second v D (step j)-v+0.04*step j*(2*d+step j)
  else 0

theorem better_bound (hh : SecondData T f r u)
    (hv : f u ≤ v) (hv' : v ≤ 0.35)
    (ho : Opt 0.04 f r u) (hd : 0 ≤ d) (hu : u-r ∈ Icc d D)
    (he : e ∈ Icc (step j) (step (j+1))) :
    better v d D j ≤ C f r u e := by
  unfold better
  split_ifs with hj
  · have hn : (j:ℝ)+1 ≤ 194 := by exact_mod_cast hj
    have ha : step (j+1) ≤ 1.94 := by unfold step; push_cast;linarith only [hn]
    have hl : 0 ≤ step j := by unfold step; positivity
    have hs := hh.grid e ⟨hl.trans he.1,he.2.trans ha⟩
    have hm := second_grid hv hv' (hd.trans hu.1) hu.2 he.1
    have hp := mul_le_mul he.1
      (show 2*d+step j ≤ 2*(u-r)+e by linarith only [hu.1,he.1])
      (by positivity) (hl.trans he.1)
    unfold C
    linarith only [hs,hm,hp]
  exact C_sign ho e

def entryFloor (next : Bool) (v d D t : ℝ) (j : ℕ) :=
  if next then max (savedLower v d t j) (better v d D j) else savedLower v d t j

def savedCeil (next : Bool) (v d : ℝ) (B : ℕ → ℤ) (i : ℕ) :=
  let z := max ((winningScore B i:ℝ)/10^9) (Saving.far v d (Saving.knot i))
  if next ∧ Saving.knot i ≤ d then min z (0.04*0.087*(Saving.knot i)^2) else z

theorem knot_cap (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ho : Opt 0.04 (R (p.fit T)) r u)
    (hv : R (p.fit T) u ≤ v) (hd : 0 ≤ d) (hu : u-r ∈ Icc d D)
    {next : Bool} (hh : next → SecondData T (R (p.fit T)) r u ∧ v ≤ 0.35)
    (B : ℕ → ℤ)
    (hB : ∀ j < 800, ∃ t > 0, (B j:ℝ)/10^9 ≤ entryFloor next v d D t j)
    (hi : i ≤ 320) :
    Saving.A (R (p.fit T)) T r u (Saving.knot i) ≤ savedCeil next v d B i := by
  have hq := (Remote.canonical_policy ht).opt
  rw [hk] at hq
  have h := price_to_knot hi B hq ho (R_nn _) hu.1 hv (by
    intro j hj e he
    obtain ⟨t,ht',hs⟩ := hB j hj
    apply hs.trans
    have hl := c_grid ht ho hv hd hu.1 ht' j he
    unfold entryFloor
    split_ifs with h₀
    · exact max_le hl (better_bound (hh h₀).1 hv (hh h₀).2 ho hd hu he)
    exact hl)
  unfold savedCeil
  split_ifs with h'
  · exact le_min h ((hh h'.1).1.slope _ ⟨by unfold Saving.knot; positivity,h'.2.trans hu.1⟩)
  exact h

end Wits.Gaussian.V14.Geo.OuterTrial
