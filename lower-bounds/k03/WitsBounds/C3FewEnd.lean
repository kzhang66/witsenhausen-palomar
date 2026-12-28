module
public import WitsBounds.C3Few3
public import WitsBounds.C3Few4
public import WitsBounds.C3Few5
public import WitsBounds.C3LinkPhysical
public import WitsBounds.C3UpperCases
public import WitsBounds.C3UpperFit
public import WitsBounds.C3Slope
public import WitsBounds.C3Opt
@[expose] public section
/- Kaiqing Zhang, AI-assisted. The three bounds, each from its own finite tables
   and without a bound for a smaller k. -/
namespace ContactsV3.Few
open Four Four.Row ContactsV3.Row ContactsV3.Link MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000

/-- Everything needed from one finite table. -/
structure Table (N d : ℕ) (c h δ : ℝ) (w : ℕ → ℝ) (p : ℤ → ℝ) (target : ℕ) : Prop where
  ok : ∃ (g : Grid) (links : Links), g.n = 2*N+1 ∧ g.d = d ∧ Fees g links w p c h δ ∧
    Masses g w h ∧ ∀ xs, Legal g 0 [] xs → target ≤ cost g links 0 [] xs

theorem Table.both {N d target : ℕ} {c h δ W : ℝ} {w : ℕ → ℝ} {p : ℤ → ℝ}
    (t : Table N d c h δ w p target) {G : ℝ → ℝ} (hg : Continuous G)
    (hl : ∃ C, ∀ y, |G y| ≤ C*(1+|y|))
    (hw : ∀ i ∈ Finset.range (2*N+1), 0 < w i) (hs : (∑ i ∈ Finset.range (2*N+1), w i) = W) :
    BothTest N d c h δ w p (gaussianRisk G) W target := by
  obtain ⟨g,links,hn,rfl,fees,ms,root⟩ := t.ok
  exact row_both hg hl hn hw hs fees ms root

theorem win {k : ℝ} {hk : 0 < k} (w : Winner k hk) :
    Upper.Moments w.s w.g (deriv w.g) (riskTerm w.s w.g) :=
  Upper.fitted (s := w.s) (g := w.g) (d := deriv w.g)
    w.slope w.slope_cont w.slope_bound w.Vsq w.zv

theorem risk_nn (s g : ℝ → ℝ) : 0 ≤ riskTerm s g := by
  unfold riskTerm
  exact MeasureTheory.integral_nonneg fun p => sq_nonneg _

namespace K3
theorem bound
    (t0_0 : Table 27 5 coef stepSize 0 w p0 31521022988)
    (t1_0 : Table 27 5 coef stepSize 0 v p0 31262246407) :
    0.3127834805198 < (optimum (3/10)).toReal := by
  obtain ⟨w⟩ := existsWinner (show (0:ℝ) < 3/10 by norm_num)
  have e := w.attained
  rw [show (3/10:ℝ)^2 = 9/100 by norm_num] at e
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,_,_,_,_,h7,h8⟩ := parameters
  obtain ⟨hy,hv,hw,_,_⟩ := conditions
  have hf : Upper.Floor floorRows ((9/100)*PhaseLift.eta stepSize dilation 9) dilation stepSize :=
    fun G hG hC => floor_bound (regular_gaussian hG hC)
      (t0_0.both hG hC (fun i hi => (certificates i hi).2.1) sums.1)
      (t1_0.both hG hC (fun i hi => (certificates i hi).2.2) sums.2)
  have b := Upper.test hf ⟨h0,h1.le,h2,h3,h4,h5,h7,h8⟩ (mul_pos (by norm_num) h6) hy hv hw
    (win w) w.ready.effort w.growth center
  change floorRows ≤ mainScale*(9/100*effort w.s+riskTerm w.s w.g)-penalty*riskTerm w.s w.g+shiftCost at b
  rw [← e] at b
  rw [show (0.3127834805198 : ℝ) = target by norm_num [target]]
  exact (combine (risk_nn _ _) b).trans_le (original (by norm_num))
end K3
#print axioms K3.bound

namespace K4
theorem bound
    (t0_0 : Table 28 4 coef stepSize 0 w p0 47678365796)
    (t0_12 : Table 28 4 coef stepSize (1/2) w p12 47657259730)
    (t1_0 : Table 28 4 coef stepSize 0 v p0 45785894141)
    (t1_12 : Table 28 4 coef stepSize (1/2) v p12 45753557200) :
    0.4739682537791 < (optimum (4/10)).toReal := by
  obtain ⟨w⟩ := existsWinner (show (0:ℝ) < 4/10 by norm_num)
  have e := w.attained
  rw [show (4/10:ℝ)^2 = 16/100 by norm_num] at e
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,_,_,_,_,h7,h8⟩ := parameters
  obtain ⟨hy,hv,hw,_,_⟩ := conditions
  have hf : Upper.Floor floorRows ((16/100)*PhaseLift.eta stepSize dilation 7) dilation stepSize :=
    fun G hG hC => floor_bound (regular_gaussian hG hC)
      (t0_0.both hG hC (fun i hi => (certificates i hi).2.1) sums.1)
      (t0_12.both hG hC (fun i hi => (certificates i hi).2.1) sums.1)
      (t1_0.both hG hC (fun i hi => (certificates i hi).2.2) sums.2)
      (t1_12.both hG hC (fun i hi => (certificates i hi).2.2) sums.2)
  have b := Upper.test hf ⟨h0,h1.le,h2,h3,h4,h5,h7,h8⟩ (mul_pos (by norm_num) h6) hy hv hw
    (win w) w.ready.effort w.growth center
  change floorRows ≤ mainScale*(16/100*effort w.s+riskTerm w.s w.g)-penalty*riskTerm w.s w.g+shiftCost at b
  rw [← e] at b
  rw [show (0.4739682537791 : ℝ) = target by norm_num [target]]
  exact (combine (risk_nn _ _) b).trans_le (original (by norm_num))
end K4
#print axioms K4.bound

namespace K5
theorem bound
    (t0_0 : Table 28 4 coef stepSize 0 w p0 63766700056)
    (t0_13 : Table 28 4 coef stepSize (1/3) w p13 63782311176)
    (t0_m13 : Table 28 4 coef stepSize (-1/3) w pm13 63782297342)
    (t1_0 : Table 28 4 coef stepSize 0 v p0 63059246981)
    (t1_13 : Table 28 4 coef stepSize (1/3) v p13 63076642462)
    (t1_m13 : Table 28 4 coef stepSize (-1/3) v pm13 63078904390) :
    0.6353741076769 < (optimum (5/10)).toReal := by
  obtain ⟨w⟩ := existsWinner (show (0:ℝ) < 5/10 by norm_num)
  have e := w.attained
  rw [show (5/10:ℝ)^2 = 25/100 by norm_num] at e
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,_,_,_,_,h7,h8⟩ := parameters
  obtain ⟨hy,hv,hw,_,_⟩ := conditions
  have hf : Upper.Floor floorRows ((25/100)*PhaseLift.eta stepSize dilation 5) dilation stepSize :=
    fun G hG hC => floor_bound (regular_gaussian hG hC)
      (t0_0.both hG hC (fun i hi => (certificates i hi).2.1) sums.1)
      (t0_13.both hG hC (fun i hi => (certificates i hi).2.1) sums.1)
      (t0_m13.both hG hC (fun i hi => (certificates i hi).2.1) sums.1)
      (t1_0.both hG hC (fun i hi => (certificates i hi).2.2) sums.2)
      (t1_13.both hG hC (fun i hi => (certificates i hi).2.2) sums.2)
      (t1_m13.both hG hC (fun i hi => (certificates i hi).2.2) sums.2)
  have b := Upper.test hf ⟨h0,h1.le,h2,h3,h4,h5,h7,h8⟩ (mul_pos (by norm_num) h6) hy hv hw
    (win w) w.ready.effort w.growth center
  change floorRows ≤ mainScale*(25/100*effort w.s+riskTerm w.s w.g)-penalty*riskTerm w.s w.g+shiftCost at b
  rw [← e] at b
  rw [show (0.6353741076769 : ℝ) = target by norm_num [target]]
  exact (combine (risk_nn _ _) b).trans_le (original (by norm_num))
end K5
#print axioms K5.bound

end
end ContactsV3.Few
