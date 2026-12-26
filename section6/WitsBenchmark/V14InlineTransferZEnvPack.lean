/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZEnvSixth_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
variable {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
variable {V W V' W' : ℝ → ℝ} {a b e l u r s m p q y z t d j : ℝ}

def upper (q e l r s z : ℝ) :=
  if z < 44.59 then r-(r-35.96)*P z/(P z+B q e l z)
  else if z ≤ 47 then r else s

theorem sixth (h₆ : PacketData ν V W (-0.119) 0.591 (packetError b 5.55e-16 3.378e-16))
    (h : Row6 ν W) (hr : Valid b e l u r s)
    (hm : m ∈ Icc p q) (hp : 0 ≤ p)
    (h₀ : 38 ≤ a) (hy : y ∈ Icc a z) (hz : z ≤ 53) :
    let g := density ν (fun x => 44.609 + V x) m y
    let k := posterior ν V 44.609 y
    0 ≤ g ∧ D p e l u a z ≤ g ∧
    (z < 44.59 → g ≤ B q e l z) ∧ (z ≤ 47 → k ≤ r) ∧ k ≤ s := by
  intro g k
  obtain ⟨ht,hc,h₁,h₂⟩ := row_6 h₆ h hr.check
  have hd := sixth_D h₆.moments.1 hm hp hr.error ht hc hy
  have hu := sixth_B h₆.moments.1 hm hp hr.min hr.max ht hc
    (h₆.range.mono fun _ h' => h'.1.1) (h₀.trans hy.1) hy.2
  have hnn : 0 ≤ D p e l u a z := mul_nonneg
    (mul_nonneg (mul_nonneg hp (by linarith only [hr.error])) norm_pos.le)
    (le_min (Wpos _ _).le (Wpos _ _).le)
  have ha := posterior_mono (ν:=ν) h₆.v 44.609
  exact ⟨hnn.trans hd,hd,hu,fun h' => (ha (hy.2.trans h')).trans h₁,(ha (hy.2.trans hz)).trans h₂⟩

theorem combine
    (h₅ : PacketData μ V' W' (-0.60) 0.60 (packetError 0 1.05e-10 8.05e-11))
    (h₆ : PacketData ν V W (-0.119) 0.591 (packetError b 5.55e-16 3.378e-16))
    (h₁ : Row5 μ W') (h₂ : Row6 ν W) (hr : Valid b e l u r s)
    (hd : 8.05e-11 ≤ d) (hm : m ∈ Icc p q) (hp : 0 ≤ p)
    (h₀ : 38 ≤ a) (hy : y ∈ Icc a z) (hz : z ≤ 53) (ht : 0 ≤ t) (hj : j ≤ 35.96) :
    let f := density μ (fun x => 35.9 + V' x) d y
    let g := density ν (fun x => 44.609 + V x) m y
    let i := posterior μ V' 35.9 y
    let k := posterior ν V 44.609 y
    D p e l u a z + P z ≤ f+g+t ∧
      (f*i+g*k+t*j)/(f+g+t) ≤ upper q e l r s z := by
  intro f g i k
  obtain ⟨_,hf,hP,hi,hi'⟩ := fifth h₅ h₁ hd (h₀.trans hy.1) hy.2
  obtain ⟨hg,hD,hB,hk,hk'⟩ := sixth h₆ h₂ hr hm hp h₀ hy hz
  constructor
  · change P z ≤ f at hP
    change D p e l u a z ≤ g at hD
    linarith only [ht,hP,hD]
  unfold upper
  split_ifs with h h'
  · have he : z ≤ 47 := by linarith only [h]
    exact mixture (P_pos he) hP hg ht (hB h) (hi' h) hj (hk he)
      (by linarith only [hr.mean₁])
  · exact mixture_simple hf hg ht (hi.trans hr.mean₁) (by linarith only [hj,hr.mean₁]) (hk h')
  exact mixture_simple hf hg ht (hi.trans hr.mean₂) (by linarith only [hj,hr.mean₂]) hk'

theorem upper_density (hr : Valid b e l u r s) (hl : l ≤ u) (hy : 47 ≤ y) :
    D p e l u y y + P y ≥ p*(1-(0.01704+e)^2/2)*unitFactor*Gaussian.W y l := by
  have hg : Gaussian.W y l ≤ Gaussian.W y u := by
    unfold Gaussian.W
    apply exp_le_exp.mpr
    linarith only [pow_le_pow_left₀ (show 0 ≤ y-u by linarith only [hr.max,hy])
      (sub_le_sub le_rfl hl) 2]
  rw [D,min_eq_right hg]
  apply le_add_of_nonneg_right
  unfold P
  split
  · exact mul_nonneg (mul_nonneg (by norm_num) norm_pos.le) (Wpos _ _).le
  exact le_rfl

end Envelope
end Wits.Gaussian.V14.InlineTransfer
