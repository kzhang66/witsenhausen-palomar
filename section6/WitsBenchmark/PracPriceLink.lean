/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracScaledFee
public import WitsBenchmark.PracCutDecrease_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Route Sites
variable {s i : ℕ} {l : List ℕ} {p q : ℕ}

theorem price_payable (ha : Accurate s l) (hc : checked l = true)
    (h1 : (p:ℝ)/10^11 ≤ m) (h2 : (q:ℝ)/10^11 ≤ n) :
    Payable s m n ((Route.charge l p q:ℝ)/10^11) := by
  rw [Route.charge]
  rcases le_total q p with h|h
  · rw [max_eq_left h,min_eq_right h]
    rcases Nat.eq_zero_or_pos q with hq|hq
    · left;simp [hq,payment]
    obtain ⟨w,k,hu,hv⟩ := payment_bound ha hc h hq h1 h2
    exact Or.inr ⟨_,_,_,hu,Or.inl hv⟩
  rw [max_eq_right h,min_eq_left h]
  rcases Nat.eq_zero_or_pos p with hp|hp
  · left;simp [hp,payment]
  obtain ⟨w,k,hu,hv⟩ := payment_bound ha hc h hp h2 h1
  exact Or.inr ⟨_,_,_,hu,Or.inr hv⟩

theorem downward (hp : Payable s m n c) (h : x ≤ c) : Payable s m n x := by
  rcases hp with hh|⟨j,w,k,h1,h2⟩
  · exact Or.inl (h.trans hh)
  exact Or.inr ⟨j,w,k,h.trans h1,h2⟩

def Paid (s : ℕ) (m n c : ℝ) := ∃ (l : List ℕ) (p q : ℕ), Accurate s l ∧ checked l = true ∧
  (p:ℝ)/10^11 ≤ m ∧ (q:ℝ)/10^11 ≤ n ∧ c ≤ (Route.charge l p q:ℝ)/10^11

theorem Paid.payable (hp : Paid s m n c) : Payable s m n c := by
  obtain ⟨l,p,q,h0,h1,h2,h3,h4⟩ := hp
  exact downward (price_payable h0 h1 h2 h3) h4

theorem average_paid (hs : 88 ≤ s) (hS : s+1 ≤ 200) (hg : knot0 g = gap s)
    (F : ℝ → ℝ) (h1 : Paid s m n (F (gap s))) (h2 : Paid (s+1) m n (F (gap (s+1))))
    (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ)
    (hgap : 4.6 ≤ g) :
    (∫ t, F (move (z+g) t-move z t) ∂uniform) ≤ m*rightPart h z+n*leftPart h (z+g) := by
  have hm := h1
  obtain ⟨l,p,q,_,_,h3,h4,_⟩ := hm
  exact all_knots hs hS hg (le_trans (by positivity) h3) (le_trans (by positivity) h4)
    F h1.payable h2.payable hc hD hh z hgap

end Wits.Gaussian.Local.Table
