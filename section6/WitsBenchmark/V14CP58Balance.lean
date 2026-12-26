/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP58Exact

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain Gain.Rows60Rapid.FirstGrid
open Gain.Rows60Rapid (radius)
set_option maxHeartbeats 11000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s b j i k l h A B z t n e : ℕ} {a a₀ q r u : ℝ} {H : Early.Band}

/-- Both inequalities keep the very same real risk. -/
def Balanced (p : Parameters) (s b i j k z : ℕ) : Prop :=
  ∃ y w v, Necessary p false s i j k ((width b:ℝ)/40) (span s b)
    ((b:ℝ)/40) (shift b) (pad b) y w ∧
    SavingLimit p false (centerLo s+node j) (centerHi s+(node j+0.025))
      (floorD i j) (floorD i j+0.025) (gapFloor i j) v (floorV k+0.01) y ∧
    (debit b i j z).val-v ≤ w

theorem balanced_of_actual (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hs : s < 40) (ha : a ∈ Icc (centerLo s) (centerHi s))
    (hb : Bands a (a-r) (centerHi s) ((width b:ℝ)/40) (span s b)
      ((b:ℝ)/40) (shift b) (pad b)) (ha' : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hq : 1.2 < q) (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hj : 101 ≤ j) (h₀ : a₀ ≤ a) (hz : 0 < z)
    (hM : Numeric.trial z ≤ tail p (a₀-(width b:ℝ)/40)/tail p (a₀+node j)-1) :
    Balanced p s b i j k z := by
  have hk' : p.k^2=0.04 := by rw [hk]; norm_num
  have hn := necessary ht hp hk hi ho (by omega : s < 124) ha hb
    ⟨fun _ => by linarith only [ha'],fun _ => by omega⟩ hm hq hu hc hh (next:=false) (by simp)
  have hg := (gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap).1
  refine ⟨_,_,R (p.fit T) u,hn,?_,debit_exact ht hp hk' hi ho hb hq hc hh hj h₀ hz hM⟩
  exact saving_limit ht hp hk' hc.chosen ⟨add_le_add ha.1 hh.qCell.1,add_le_add ha.2 hh.qCell.2.le⟩
    (Ico_subset_Icc_self hh.dCell) ⟨le_rfl,hh.vCell.2.le⟩ hg (by simp)

def Budget (s b j A B e : ℕ) : Prop :=
  Admissible s b j A B ∧ Calc.Rebate.Below (offer s b j A B) (Calc.g e)
instance (s b j A B e : ℕ) : Decidable (Budget s b j A B e) := by unfold Budget;infer_instance

def FlatTest (s b j i z e t n : ℕ) (H : Early.Band) : Prop :=
  Calc.Rebate.Cert (radius s j+275) (radius s j+275+(Rows60Rapid.width i j+25)) t n ∧
  ExactBeats (radius s j) (Rows60Rapid.width i j) n H (debit b i j z) (Calc.g e)
instance (s b j i z e t n : ℕ) (H : Early.Band) : Decidable (FlatTest s b j i z e t n H) := by
  unfold FlatTest;infer_instance

def Flat (s b j l h K z : ℕ) : Prop :=
  ∀ {p : Parameters} {i k : ℕ}, p.σ=5 → l ≤ i → i ≤ h → k < K → Balanced p s b i j k z → False

private theorem cancel_risk {v N U X Y Z E P y w : ℝ}
    (h₁ : v + 0.04*(N + (U - X - Y)) - Z ≤ y)
    (h₂ : 25*(y+w) ≤ E) (h₃ : P - v ≤ w)
    (h₄ : E + X + Y + 25*Z < N + U + 25*P) : False := by
  linarith only [h₁,h₂,h₃,h₄]

theorem flat_band (hl : j+2 ≤ l) (hq : Early.Rows40Advanced.Raised H)
    (hQ : 2000 ≤ H.Q) (h₀ : H.L+j ≤ l) (hr : Budget s b j A B e)
    (h' : ∀ i, l ≤ i → i ≤ h → ∃ t n, FlatTest s b j i z e t n H) :
    Flat s b j l h H.K z := by
  intro p i k hp hi hu hk h
  obtain ⟨_,_,_,hn,hsave,hfee⟩ := h
  obtain ⟨_,_,hc,hc'⟩ := h' i hi hu
  have hv := rebate_exact hp hn hsave hq hQ (by omega) (hl.trans hi) hk
    (by unfold radius;omega : 0 < radius s j) le_rfl hc
  exact cancel_risk hv ((allowance hp hr.1 hn).trans (Calc.Rebate.values hr.2)) hfee (exact_beats hc')

theorem offset_mass (hp : p.σ=5) :
    Numeric.trial 7763 ≤ tail p (10.125-(width 5:ℝ)/40)/tail p (10.125+node 101)-1 := by
  have h := Numeric.reverse hp (by decide : 0 < 8225) (by decide : 8225 ≤ 12650)
    (by decide +kernel : Numeric.Certified 8225 12650 7763)
  rw [show 10.125-(width 5:ℝ)/40 = Calc.pt 8225 by norm_num [Calc.pt,width],
      show 10.125+node 101 = Calc.pt 12650 by norm_num [Calc.pt,node]]
  unfold Numeric.trial
  linarith only [h]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
