/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoRiskCode
public import WitsBenchmark.V14GeoNodeBounds

@[expose] public section

/-! ### V14GeoRiskFit -/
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
variable {A K J c B H tag : ℕ} {P : ℕ → ℕ}

def Locks (P : ℕ → ℕ) := ∀ t, ticketOK (P t) = true

theorem risk_accept (hs : SheetVerified) (ht : Locks P) (ha : a+120 ≤ A)
    (hb : b ∈ Icc (k:ℝ) K) (hk : K ≤ 95) (hj : j ≤ n) (hn : n ≤ J)
    (hc : boundRisk P A k K j J c tag = true) :
    ∃ r < 30, (c:ℝ)/1000000 ≤ riskMin (a/40) ((a+1)/40) (b/100) ((b+1)/100)
      ((n:ℝ)/100) (((n:ℝ)+1)/100) (rate r) := by
  rw [boundRisk] at hc
  split at hc
  · rw [decide_eq_true_eq] at hc
    exact ⟨0,by decide, le_trans (le_of_eq (by rw [hc];norm_num)) ((le_max_left ..).trans (le_max_left ..))⟩
  split at hc
  · rw [decide_eq_true_eq] at hc
    exact ⟨0,by decide,(reverse_cells hc.1 hc.2 ha hb.1 hj hn).trans
      ((le_max_right ..).trans (le_max_left ..))⟩
  split at hc
  · rw [decide_eq_true_eq] at hc
    have hq : k ≤ K := by exact_mod_cast hb.1.trans hb.2
    have h2 : ((n:ℝ)+1)/100 ≤ 1.94 := by
      have h3 : (n:ℝ)+1 ≤ 194 := by exact_mod_cast (by omega : n+1 ≤ 194)
      linarith only [h3]
    refine ⟨0,by decide,?_⟩
    rw [riskMin,if_pos h2]
    exact (angle_price hk hq hj hn hc.1 ha hb hc.2).trans
      ((le_max_right ..).trans (le_max_right ..))
  exact ⟨spanK (P (tag-3)), (bounded_ticket hs (ht (tag-3))).1,
    (pair_cells hs (ht _) hc hb.2 hj hn).trans ((le_max_left ..).trans (le_max_right ..))⟩

theorem gap_price (ha : (H:ℝ) ≤ a+120) (hb : a+120 ≤ A) (hj : j ≤ n) (hn : n ≤ J) :
    (((5*H+2*j-(600+20*i))^2+(600+20*i-(5*A+2*J+7))^2:ℕ):ℝ) ≤
      (max 0 (max (5*a+2*n-20*i) (20*i-(5*a+2*n+7))))^2 := by
  have hl : (j:ℝ) ≤ n := by exact_mod_cast hj
  have hu : (n:ℝ) ≤ J := by exact_mod_cast hn
  have hh : H ≤ A := by exact_mod_cast ha.trans hb
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow]
  by_cases h : 600+20*i ≤ 5*H+2*j
  · rw [Nat.sub_eq_zero_of_le (by omega : 600+20*i ≤ 5*A+2*J+7), Nat.cast_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    apply le_trans _ ((le_max_left ..).trans (le_max_right ..))
    rw [Nat.cast_sub h]
    push_cast
    linarith only [hl,ha]
  rw [Nat.sub_eq_zero_of_le (by omega : 5*H+2*j ≤ 600+20*i),Nat.cast_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  by_cases h' : 5*A+2*J+7 ≤ 600+20*i
  · apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
    rw [Nat.cast_sub h']
    push_cast
    linarith only [hu,hb]
  rw [Nat.sub_eq_zero_of_le (by omega : 600+20*i ≤ 5*A+2*J+7),Nat.cast_zero]
  exact le_max_left ..

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoRowTest -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000



instance choose_admits (w h : ℕ) : Decidable (admitsNodes w h) := by
  unfold admitsNodes
  infer_instance

instance choose_valid_nodes (w : ℕ) : Decidable (ValidNodes w) := by
  unfold ValidNodes
  infer_instance

def endStep (q : ℕ) := q%512
def stepFee (q : ℕ) := (q>>>9)%1048576
def stepMark (q : ℕ) := (q>>>29)%8192

def stepTest (P : ℕ → ℕ) (w H A k K j q : ℕ) :=
  boundRisk P A k K j (endStep q) (stepFee q) (stepMark q) &&
  decide (endStep q < 500 ∧ admitsNodes w (floorWord (5*H+2*j) (5*A+2*endStep q+7) (stepFee q)))

def walk (P : ℕ → ℕ) (w H A k K : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,j,_ => decide (500 ≤ j)
  | m+1,j,q => stepTest P w H A k K j q &&
    walk P w H A k K m (endStep q+1) (q>>>42)

structure Record where
  head : ℕ
  nodes : ℕ
  proof : ℕ

def Record.H (r : Record) := r.head%512
def Record.A (r : Record) := (r.head>>>9)%512
def Record.k (r : Record) := (r.head>>>18)%128
def Record.K (r : Record) := (r.head>>>25)%128
def Record.m (r : Record) := r.head>>>32

def rowTest (P : ℕ → ℕ) (r : Record) :=
  decide (r.H ≤ 319 ∧ r.A ≤ 319 ∧ r.K ≤ 95 ∧
    ValidNodes r.nodes ∧ admitsNodes r.nodes (lowWord (5*r.H+1000))) &&
  walk P r.nodes r.H r.A r.k r.K r.m 0 r.proof

end Wits.Gaussian.V14.Geo
end
end
