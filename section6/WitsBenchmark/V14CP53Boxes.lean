/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP52Dual
public import WitsBenchmark.V14CP52Ahead

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near GateCount
set_option maxHeartbeats 20000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s b i j k l u h z t d g a x A n K X H B J : ℕ} {y w : ℝ}

/-- A test at a collection of successive source grid points. -/
def Against (a x b t h l u K : ℕ) : Prop :=
  ∀ {p : Parameters} {s i j k M N : ℕ} {y w : ℝ}, p.σ=5 → a ≤ s → x ≤ j → j ≤ h →
    l ≤ i → i ≤ u → K ≤ k → Calc.Quick.Bill s b j M N t →
    Necessary p false s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40) (shift b) (pad b) y w → False

theorem single_box (hl : 101 ≤ l) (ht : Dual a x b t l u h z n K) :
    Against a x b t h l u K :=
  fun hp hs hj hh hi hu hk hb hn => dual_test hp hs hj hl hi hu hh hk ht hb hn

theorem glue_i (ha : Against a x b t h l d K) (hb : Against a x b t h (d+1) u K) :
    Against a x b t h l u K := by
  intro p s i j k M N y w hp hs hj hh hi hu hk hc hn
  rcases le_or_gt i d with he|he
  · exact ha hp hs hj hh hi he hk hc hn
  exact hb hp hs hj hh he hu hk hc hn

def Done (a A b x h K : ℕ) : Prop :=
  ∀ {p : Parameters} {s i j k : ℕ} {y w : ℝ}, p.σ=5 → a ≤ s → s ≤ A → x ≤ j → j ≤ h →
    j+4 ≤ i → K ≤ k →
    Necessary p false s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40) (shift b) (pad b) y w → False

def topRisk (A : ℕ) := if A < 5 then 6400 else if A < 7 then 6800 else 8800

theorem dual_bound (hs : s ≤ A) (hh : j ≤ h) (hi : j+4 ≤ i)
    (hn : Necessary p false s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
        (shift b) (pad b) y w) :
    400*k + (i-j)*(i-j) < topRisk A + (h+1)*(h+1) := by
  have hc := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  rw [show base i j = i-j by unfold base;omega] at hc
  have hh' := Nat.add_le_add_right hh 1
  refine hc.trans_le (Nat.add_le_add ?_ (Nat.mul_le_mul hh' hh'))
  unfold riskUnits topRisk
  apply le_trans (min_le_left _ _)
  split_ifs <;> omega

theorem through (P : Calc.BackProof.Window B J b X H t)
    (hs : B ≤ a) (hS : A ≤ J) (hj : X ≤ x) (hJ : h ≤ H)
    (hw : Against a x b t h (x+4) (h+d) K)
    (hz : t*t ≤ 625*(400*K+(d+1)*(d+1)) ∨ topRisk A+(h+1)*(h+1) ≤ 400*K+(d+1)*(d+1)) :
    Done a A b x h K := by
  intro p s i j k y w hp hs' hS' hj' hJ' hi hk hn
  obtain ⟨_,_,hb⟩ := P s (hs.trans hs') (hS'.trans hS) j (hj.trans hj') (hJ'.trans hJ)
  by_cases hu : i ≤ h+d
  · exact hw hp hs' hj' hJ' (by omega) hu hk hb hn
  have h₁ := dual_bound hS' hJ' hi hn
  have h₂ := bill_gate hp (by omega) hb hn
  have hd : d+1 ≤ i-j := by omega
  have := Nat.mul_le_mul hd hd
  omega

theorem under (P : Calc.BackProof.Window B J b X H t)
    (hs : B ≤ a) (hS : A ≤ J) (hj : X ≤ x) (hJ : h ≤ H)
    (hz : t*t ≤ 625*(400*K+16) ∨ topRisk A+(h+1)*(h+1) ≤ 400*K+16) :
    Done a A b x h K := by
  intro p s i j k y w hp hs' hS' hj' hJ' hi hk hn
  obtain ⟨_,_,hb⟩ := P s (hs.trans hs') (hS'.trans hS) j (hj.trans hj') (hJ'.trans hJ)
  have h₁ := dual_bound hS' hJ' hi hn
  have h₂ := bill_gate hp (by omega) hb hn
  have hd : 4 ≤ i-j := by omega
  have := Nat.mul_le_mul hd hd
  omega

theorem glue_j (ha : Done a A b x d K) (hb : Done a A b (d+1) h K) :
    Done a A b x h K := by
  intro p s i j k y w hp hs hS hj hh hi hk hn
  rcases le_or_gt j d with he|he
  · exact ha hp hs hS hj he hi hk hn
  exact hb hp hs hS he hh hi hk hn

theorem glue_s (ha : Done a d b x h K) (hb : Done (d+1) A b x h K) :
    Done a A b x h K := by
  intro p s i j k y w hp hs hS hj hh hi hk hn
  rcases le_or_gt s d with he|he
  · exact ha hp hs he hj hh hi hk hn
  exact hb hp he hS hj hh hi hk hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
