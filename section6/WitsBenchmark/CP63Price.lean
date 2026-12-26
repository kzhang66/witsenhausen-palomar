/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP62Trial

@[expose] public section

/-! Terminal-price subdivisions. The cuts are unrestricted within
the respective length bands. Integer tests use 245 noise intervals each. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Central Parameters Gap
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 40000000
set_option Elab.async false
variable {p : Parameters} {T f h : ℝ → ℝ} {a c u d : ℝ}

theorem TrialData.ratio0 (w : TrialData p T f h a c u d)
    (hl : 5.8 ≤ c-a) : 3401*Q p c ≤ Source.mass p a c := by
  have he := exp_floor 16003360 2985964479272917495 (by decide +kernel)
  refine trial_ratio (k:=1.14) (X:=(2985964479272917495:ℝ)/1000000000000000)
    w.sigma w.loc.1 (by linarith only [hl]) (by linarith only [w.length.2,w.loc.2])
    (by linarith only [hl,w.loc.2]) (by norm_num) ?_ (by norm_num)
  refine he.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hl (by linarith only [w.loc.1] : 0 ≤ a)
  have h₂ := pow_le_pow_left₀ (by norm_num) hl 2
  linarith only [h₁,h₂,w.loc.1]

theorem TrialData.separated (w : TrialData p T f h a c u d) : 7.28 ≤ d := by
  have hb := w.ratio0 w.length.1.le
  have h460 := w.jump
  have h677 := w.above hb 450 677 2259 220000000000000 (by decide +kernel)
    (by norm_num [tick] at h460 ⊢; linarith only [h460])
    (by norm_num [val,unit])
  have h721 := w.above hb 667 721 3144 220000000000000 (by decide +kernel)
    (by norm_num [tick] at h677 ⊢; linarith only [h677])
    (by norm_num [val,unit])
  have h728 := w.above hb 711 728 3319 220000000000000 (by decide +kernel)
    (by norm_num [tick] at h721 ⊢; linarith only [h721])
    (by norm_num [val,unit])
  norm_num [tick] at h728 ⊢
  linarith only [h728]

theorem TrialData.band0 (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    (hl : 5.8 ≤ c-a) (hr : c-a ≤ 7.4) : False := by
  have hB := w.ratio0 hl
  have hH : c-a-3.819 ≤ 3.581 := by linarith only [hr]
  have h728 := w.separated
  have h801 := w.advance ht hB h728 (by norm_num [tick]) hH (by norm_num)
    718 801 3046 53669900000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  exact w.reject ht h801 (by norm_num [tick]) hH (by norm_num) (by norm_num [tick,balance])

theorem TrialData.ratio1 (w : TrialData p T f h a c u d)
    (hl : 7.4 ≤ c-a) : 40934*Q p c ≤ Source.mass p a c := by
  have he := exp_floor 20891680 34400856047662934012 (by decide +kernel)
  refine trial_ratio (k:=1.19) (X:=(34400856047662934012:ℝ)/1000000000000000)
    w.sigma w.loc.1 (by linarith only [hl]) (by linarith only [w.length.2,w.loc.2])
    (by linarith only [hl,w.loc.2]) (by norm_num) ?_ (by norm_num)
  refine he.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hl (by linarith only [w.loc.1] : 0 ≤ a)
  have h₂ := pow_le_pow_left₀ (by norm_num) hl 2
  linarith only [h₁,h₂,w.loc.1]

theorem TrialData.band1 (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    (hl : 7.4 ≤ c-a) (hr : c-a ≤ 7.9) : False := by
  have hB := w.ratio1 hl
  have hH : c-a-3.819 ≤ 4.081 := by linarith only [hr]
  have h460 := w.jump
  have h729 := w.advance ht hB h460 (by norm_num [tick]) hH (by norm_num)
    450 729 25252 221306100000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h779 := w.advance ht hB h729 (by norm_num [tick]) hH (by norm_num)
    719 779 37758 223172900000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h792 := w.advance ht hB h779 (by norm_num [tick]) hH (by norm_num)
    769 792 39721 197951000000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h804 := w.advance ht hB h792 (by norm_num [tick]) hH (by norm_num)
    782 804 39790 161111200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h819 := w.advance ht hB h804 (by norm_num [tick]) hH (by norm_num)
    794 819 39660 122386300000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h845 := w.advance ht hB h819 (by norm_num [tick]) hH (by norm_num)
    809 845 39166 73637500000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  exact w.reject ht h845 (by norm_num [tick]) hH (by norm_num) (by norm_num [tick,balance])

theorem TrialData.ratio2 (w : TrialData p T f h a c u d)
    (hl : 7.9 ≤ c-a) : 91238*Q p c ≤ Source.mass p a c := by
  have he := exp_floor 22461280 75405554886353917950 (by decide +kernel)
  refine trial_ratio (k:=1.21) (X:=(75405554886353917950:ℝ)/1000000000000000)
    w.sigma w.loc.1 (by linarith only [hl]) (by linarith only [w.length.2,w.loc.2])
    (by linarith only [hl,w.loc.2]) (by norm_num) ?_ (by norm_num)
  refine he.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hl (by linarith only [w.loc.1] : 0 ≤ a)
  have h₂ := pow_le_pow_left₀ (by norm_num) hl 2
  linarith only [h₁,h₂,w.loc.1]

theorem TrialData.band2 (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    (hl : 7.9 ≤ c-a) (hr : c-a ≤ 8.03) : False := by
  have hB := w.ratio2 hl
  have hH : c-a-3.819 ≤ 4.211 := by linarith only [hr]
  have h460 := w.jump
  have h745 := w.advance ht hB h460 (by norm_num [tick]) hH (by norm_num)
    450 745 55077 220021200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h797 := w.advance ht hB h745 (by norm_num [tick]) hH (by norm_num)
    735 797 84089 220495900000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h804 := w.advance ht hB h797 (by norm_num [tick]) hH (by norm_num)
    787 804 89255 220236200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h808 := w.advance ht hB h804 (by norm_num [tick]) hH (by norm_num)
    794 808 89603 206970200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h812 := w.advance ht hB h808 (by norm_num [tick]) hH (by norm_num)
    798 812 89611 192925800000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h816 := w.advance ht hB h812 (by norm_num [tick]) hH (by norm_num)
    802 816 89618 179786300000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h820 := w.advance ht hB h816 (by norm_num [tick]) hH (by norm_num)
    806 820 89626 167408700000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h824 := w.advance ht hB h820 (by norm_num [tick]) hH (by norm_num)
    810 824 89634 155799600000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h829 := w.advance ht hB h824 (by norm_num [tick]) hH (by norm_num)
    814 829 89533 141985200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h836 := w.advance ht hB h829 (by norm_num [tick]) hH (by norm_num)
    819 836 89329 124299800000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h846 := w.advance ht hB h836 (by norm_num [tick]) hH (by norm_num)
    826 846 89027 102497800000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h866 := w.advance ht hB h846 (by norm_num [tick]) hH (by norm_num)
    836 866 88024 68333400000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  exact w.reject ht h866 (by norm_num [tick]) hH (by norm_num) (by norm_num [tick,balance])

theorem TrialData.ratio3 (w : TrialData p T f h a c u d)
    (hl : 8.03 ≤ c-a) : 112075*Q p c ≤ Source.mass p a c := by
  have he := exp_floor 22872652 92625714748067427169 (by decide +kernel)
  refine trial_ratio (k:=1.21) (X:=(92625714748067427169:ℝ)/1000000000000000)
    w.sigma w.loc.1 (by linarith only [hl]) (by linarith only [w.length.2,w.loc.2])
    (by linarith only [hl,w.loc.2]) (by norm_num) ?_ (by norm_num)
  refine he.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hl (by linarith only [w.loc.1] : 0 ≤ a)
  have h₂ := pow_le_pow_left₀ (by norm_num) hl 2
  linarith only [h₁,h₂,w.loc.1]

theorem TrialData.band3 (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    (hl : 8.03 ≤ c-a) (hr : c-a ≤ 8.06) : False := by
  have hB := w.ratio3 hl
  have hH : c-a-3.819 ≤ 4.241 := by linarith only [hr]
  have h460 := w.jump
  have h748 := w.advance ht hB h460 (by norm_num [tick]) hH (by norm_num)
    450 748 67384 223711100000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h801 := w.advance ht hB h748 (by norm_num [tick]) hH (by norm_num)
    738 801 103198 221503900000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h808 := w.advance ht hB h801 (by norm_num [tick]) hH (by norm_num)
    791 808 109651 221537400000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h811 := w.advance ht hB h808 (by norm_num [tick]) hH (by norm_num)
    798 811 110212 212361400000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h814 := w.advance ht hB h811 (by norm_num [tick]) hH (by norm_num)
    801 814 110218 201461100000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h816 := w.advance ht hB h814 (by norm_num [tick]) hH (by norm_num)
    804 816 110360 194977400000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h818 := w.advance ht hB h816 (by norm_num [tick]) hH (by norm_num)
    806 818 110364 188205600000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h820 := w.advance ht hB h818 (by norm_num [tick]) hH (by norm_num)
    808 820 110368 181597000000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h822 := w.advance ht hB h820 (by norm_num [tick]) hH (by norm_num)
    810 822 110372 175243700000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h824 := w.advance ht hB h822 (by norm_num [tick]) hH (by norm_num)
    812 824 110376 169089200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h827 := w.advance ht hB h824 (by norm_num [tick]) hH (by norm_num)
    814 827 110247 159806800000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h830 := w.advance ht hB h827 (by norm_num [tick]) hH (by norm_num)
    817 830 110253 151360500000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h833 := w.advance ht hB h830 (by norm_num [tick]) hH (by norm_num)
    820 833 110259 143317300000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h837 := w.advance ht hB h833 (by norm_num [tick]) hH (by norm_num)
    823 837 110134 132857300000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h843 := w.advance ht hB h837 (by norm_num [tick]) hH (by norm_num)
    827 843 109881 118336500000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h852 := w.advance ht hB h843 (by norm_num [tick]) hH (by norm_num)
    833 852 109509 99258200000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h871 := w.advance ht hB h852 (by norm_num [tick]) hH (by norm_num)
    842 871 108278 67302600000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  have h880 := w.advance ht hB h871 (by norm_num [tick]) hH (by norm_num)
    861 880 109589 57706100000000 (by decide +kernel)
    (by norm_num [tick]) (by norm_num [tick,val,unit,balance])
  exact w.reject ht h880 (by norm_num [tick]) hH (by norm_num) (by norm_num [tick,balance])

theorem TrialData.price (w : TrialData p T f h a c u d) :
    0.13 < R h (intervalMean p f a c+0.15) := by
  by_contra! ht
  rcases le_total (c-a) 7.4 with h₁|h₁
  · exact w.band0 ht w.length.1.le h₁
  rcases le_total (c-a) 7.9 with h₂|h₂
  · exact w.band1 ht h₁ h₂
  rcases le_total (c-a) 8.03 with h₃|h₃
  · exact w.band2 ht h₂ h₃
  exact w.band3 ht h₃ w.length.2

end Wits.Gaussian.V14.Outer.Debit.Late

end
