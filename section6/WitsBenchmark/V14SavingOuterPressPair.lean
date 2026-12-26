/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterPressLoss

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


open Saving.Near
variable {g N D M L A Q β : ℝ} {E E' : Set ℝ}

theorem pressure_bounds (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-1) (hM : 0 < M)
    (hD : u-a ≤ D) (hd : d ≤ u-a)
    (hc : Opt 0.04 (R (p.fit T)) (a+q) u)
    (hg : 0 < g) (hj : g ≤ u-leftSignal T (a+q))
    (he : MeasurableSet E) (he' : MeasurableSet E')
    (hb : E ⊆ Ico (1-d) 0) (hb' : E' ⊆ Icc (1-d) 0) (hn : 0 < N) :
    (∫ z in E, barrierCost g (baseOdds M (D+β)) z) ≤ R (p.fit T) u ∧
    g^2*(∫ z in E', dualCost N (baseOdds M (D+β)) z)-N*R (p.fit T) u ≤
      Packet.L p.source (Iic (a+q)) T (p.fit T) := by
  have hc' : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk]; exact hc
  have hv (z : ℝ) : 0 < baseOdds M (D+β) z := mul_pos hM (exp_pos _)
  have hu (z : ℝ) (hz : 1-d ≤ z) := odds_estimate ht hp hk hi ho hl hw ha hq hQ hm hM hD
    (show 1 ≤ u-a+z by linarith only [hd,hz])
  exact ⟨barrier_cost ht hc' hg hj he (fun _ hz => (hb hz).2)
    hv (fun z hz => hu z (hb hz).1),
    departure_debit ht hc' hg hj hn he' (l:=1-d) (fun _ hz => (hb' hz).1)
      hv (fun z hz => hu z (hb' hz).1)⟩

theorem relative_barrier (hg : 0 < g) (hG : g ≤ B) (hc : 0 ≤ x) (ha : 0 < a) :
    barrier (g*x) a/g ≤ barrier (B*x) a/B := by
  have hB := hg.trans_le hG
  have hh : max (1-a*(B*x)) 0 ≤ max (1-a*(g*x)) 0 :=
    max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hG hc) ha.le) _) le_rfl
  have hs := pow_le_pow_left₀ (le_max_right _ _) hh 2
  let r := (max (1-a*(g*x)) 0)^2/(0.734*a)
  let s := (max (1-a*(B*x)) 0)^2/(0.734*a)
  have h₁ : s ≤ r := div_le_div_of_nonneg_right hs (by positivity)
  have h₂ : s*g ≤ r*B := mul_le_mul h₁ hG hg.le (by unfold r; positivity)
  rw [div_le_div_iff₀ hg hB,barrier,barrier,
    max_mul_of_nonneg _ _ hB.le,max_mul_of_nonneg _ _ hg.le]
  apply max_le_max _ (by simp)
  change (g*x-r)*B ≤ (B*x-s)*g
  linarith only [h₂]


end Wits.Gaussian.V14.Geo.OuterTrial
