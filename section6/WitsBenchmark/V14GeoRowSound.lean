/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoRiskFit_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {P : ℕ → ℕ} {A K H w s : ℕ}

theorem step_bound (hs : SheetVerified) (ht : Locks P) (hw : ValidNodes w)
    (ha : a+120 ∈ Icc (H:ℝ) A) (hb : b ∈ Icc (k:ℝ) K)
    (hu : A ≤ 319) (hk : K ≤ 95) (hi : i < 81)
    (hj : j ≤ n) (hn : n ≤ endStep s) (hc : stepTest P w H A k K j s = true) :
    ∃ r < 30, (wordAt w i:ℝ)/1000000 ≤ rowFloor a b n i (rate r) := by
  rw [stepTest,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨r,hr,hv⟩ := risk_accept hs ht ha.2 hb hk hj hn hc.1
  have hh : H ≤ A := by exact_mod_cast ha.1.trans ha.2
  have hc' : stepFee s ≤ 100000000 :=
    (Nat.le_of_lt (Nat.mod_lt (s>>>9) (by decide : 0 < 1048576))).trans (by decide)
  have hg := nodes_fit hw (by omega : 5*H+2*j ≤ 3000) (by omega : 5*A+2*endStep s+7 ≤ 3000)
    hc' hc.2.2 hi
  have he := Nat.cast_le (α:=ℝ) |>.mpr hg
  rw [Nat.cast_add] at he
  have hd := gap_price (i:=i) ha.1 ha.2 hj hn
  refine ⟨r,hr,?_⟩
  rw [rowFloor]
  linarith only [hv,he,hd]

theorem walk_valid (hs : SheetVerified) (ht : Locks P) (hw : ValidNodes w)
    (ha : a+120 ∈ Icc (H:ℝ) A) (hb : b ∈ Icc (k:ℝ) K)
    (hu : A ≤ 319) (hk : K ≤ 95) (hi : i < 81)
    (hj : j ≤ n) (hn : n < 500) (hc : walk P w H A k K m j s = true) :
    ∃ r < 30, (wordAt w i:ℝ)/1000000 ≤ rowFloor a b n i (rate r) := by
  induction m generalizing j s with
  | zero =>
    rw [walk,decide_eq_true_eq] at hc
    omega
  | succ m ih =>
    rw [walk,Bool.and_eq_true] at hc
    rcases le_or_gt n (endStep s) with h|h
    · exact step_bound hs ht hw ha hb hu hk hi hj h hc.1
    exact ih h hc.2

theorem node_ceiling (ha : (H:ℝ) ≤ a+120)
    (h : w ≤ (5*H+1000-(600+20*i))^2) : (w:ℝ)/1000000 ≤ ceilingCost a i := by
  have hq := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_pow] at hq
  have hl : ((5*H+1000-(600+20*i):ℕ):ℝ) ≤ 200*max (a/40+5-i/10) 0 := by
    by_cases ht : 600+20*i ≤ 5*H+1000
    · rw [Nat.cast_sub ht]
      push_cast
      linarith only [ha,le_max_left (a/40+5-i/10) 0]
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge ht),Nat.cast_zero]
    positivity
  rw [ceilingCost]
  linarith only [hq,pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2]

theorem row_sound (hs : SheetVerified) (ht : Locks P) {r : Record}
    (ha : a+120 ∈ Icc (r.H:ℝ) r.A) (hb : b ∈ Icc (r.k:ℝ) r.K)
    (hc : rowTest P r = true) (hi : i < 81) :
    (wordAt r.nodes i:ℝ)/1000000 ≤ certLine a b i := by
  rw [rowTest,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hH,hA,hK,hw,hC⟩,hR⟩ := hc
  exact cert_bound (node_ceiling ha.1 (terminal_fit hw hH hC hi))
    (fun _ hn => walk_valid hs ht hw ha hb hA hK hi (Nat.zero_le _) hn hR)

end Wits.Gaussian.V14.Geo
