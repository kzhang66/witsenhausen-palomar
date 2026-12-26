/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP57Band

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid.FirstGrid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc (pt)
set_option maxHeartbeats 32000000
set_option maxRecDepth 64000
set_option Elab.async false
variable {p : Parameters} {s i j k r t n : ℕ} {b : Early.Band}
variable {m L β ξ c y w v : ℝ}

theorem full_exact (hp : p.σ=5) (hn : Necessary p false s i j k m L β ξ c y w)
    (hsave : SavingLimit p false (centerLo s+node j) (centerHi s+(node j+0.025))
      (floorD i j) (floorD i j+0.025) (gapFloor i j) v (floorV k+0.01) y)
    (hb : Early.Rows40Advanced.Raised b) (hq : 2000 ≤ b.Q) (hd : b.L ≤ i-j)
    (hd' : j+2 ≤ i) (hk : k < b.K) (hr : 0 < r) (hR : r ≤ radius s j) :
    v +
      trunk p (pt (radius s j)) (pt (radius s j+275)) (pt (width i j)) (pt (width i j+25))
      - rebate r b ≤ y := by
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 489 := by exact_mod_cast hn.indices.2.2.1
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have he : floorD i j = ((i-j:ℕ):ℝ)/40 := by
    unfold floorD node
    rw [Nat.cast_sub (by omega)]
    ring
  have he' : ((i-j:ℕ):ℝ)/40 = pt (width i j) := by
    unfold pt width
    push_cast
    ring
  have hf : floorV k+0.01 = ((k:ℝ)+1)/100 := by unfold floorV;ring
  have h₁ : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have h₂ : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  have hs := hsave hd₁ hd₂ (by simp)
  rw [he,hf,h₁,h₂] at hs
  have h₃ := (hs _ (Early.Rows40Advanced.raised_valid hb hd hk false _)).1
  have h₄ := Rows40Advanced.raised_uniform hp hr hR hb hq hd (by omega) hk
  have h₅ := (sub_le_sub le_rfl h₄).trans h₃
  have h₆ : pt (width i j+25) = pt (width i j)+0.025 := by
    rw [Calc.sum_val]
    norm_num [pt]
  rw [h₆,← he']
  exact h₅

theorem rebate_exact (hp : p.σ=5) (hn : Necessary p false s i j k m L β ξ c y w)
    (hsave : SavingLimit p false (centerLo s+node j) (centerHi s+(node j+0.025))
      (floorD i j) (floorD i j+0.025) (gapFloor i j) v (floorV k+0.01) y)
    (hb : Early.Rows40Advanced.Raised b) (hq : 2000 ≤ b.Q) (hd : b.L ≤ i-j)
    (hd' : j+2 ≤ i) (hk : k < b.K) (hr : 0 < r) (hR : r ≤ radius s j)
    (hc : Calc.Rebate.Cert (radius s j+275) (radius s j+275+(width i j+25)) t n) :
    let a := radius s j
    let d := width i j
    v + 0.04*(pt n + (25+(pt a+pt d)^2 - (Calc.hiH a).val*(pt a+2*pt d)
      - (Calc.charge a (a+d)).val)) - rebate r b ≤ y := by
  have hy := full_exact hp hn hsave hb hq hd hd' hk hr hR
  have hw := Calc.Rebate.trunk_floor hp (hr.trans_le hR) (by omega) hc (le_refl (width i j))
  exact (sub_le_sub (add_le_add le_rfl hw) le_rfl).trans hy

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Rapid.FirstGrid

namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 8000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {i j k s n : ℕ} {β L c ξ M V D N a₀ : ℝ}

variable {E E' : Set ℝ}
theorem exact_pressure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hb : Bands a (a-r) (centerHi s) m L β ξ c)
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (h₀ : a₀ ≤ a) (hm : M ≤ tail p (a₀-m)/tail p (a₀+node j)-1) (hM : 0 < M)
    (he : MeasurableSet E) (he' : MeasurableSet E')
    (hz : E ⊆ Icc (1.275-baseP i β) (-0.8)) (hz' : E' ⊆ Icc (1.275-baseP i β) 0)
    (hn : 0 < N) :
    let B := baseOdds M (baseP i β+0.05)
    (∫ z in E, barrierCost (gapFloor i j) B z) ≤ R (p.fit T) u ∧
    gapFloor i j ^ 2*(∫ z in E', dualCost N B z)-N*R (p.fit T) u ≤
      Packet.L p.source (Iic (a+q)) T (p.fit T) := by
  obtain ⟨hg,hd,hg'⟩ := gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap
  have hw := (pressure_range hb.weight hh).2.2
  have h := pressure_bounds ht hp hk hi ho hb.range.1 hb.weight h₀ hh.qCell.1
    (by unfold node; positivity) hm hM hd.2.le hd.1 hc.chosen hg' hg he he'
    (fun _ h => ⟨hw.trans (hz h).1,lt_of_le_of_lt (hz h).2 (by norm_num)⟩)
    (fun _ h => ⟨hw.trans (hz' h).1,(hz' h).2⟩) hn
  rw [show node i+0.05+β=baseP i β+0.05 by unfold baseP;ring] at h
  exact h

theorem exact_tables (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hb : Bands a (a-r) (centerHi s) m L β ξ c)
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (h₀ : a₀ ≤ a) (hm : M ≤ tail p (a₀-m)/tail p (a₀+node j)-1) (hM : 0 < M)
    (hz : 1.275-baseP i β ≤ edge (80+n)) (hn : 0 < N) :
    gapFloor i j^2*debitRows M β i n ≤ R (p.fit T) u ∧
    gapFloor i j^2*feeRows M β N i n-N*R (p.fit T) u ≤
      Packet.L p.source (Iic (a+q)) T (p.fit T) := by
  have he : Ioc (edge (80+n)) (edge 80) ⊆ Icc (1.275-baseP i β) (-0.8) :=
    fun _ h => ⟨hz.trans h.1.le,h.2.trans (by norm_num [edge])⟩
  have hf : Ioc (edge (0+(80+n))) (edge 0) ⊆ Icc (1.275-baseP i β) 0 := by
    rw [zero_add]
    exact fun _ h => ⟨hz.trans h.1.le,h.2.trans (by norm_num [edge])⟩
  obtain ⟨h₁,h₂⟩ := exact_pressure ht hp hk hi ho hb hq hc hh h₀ hm hM
    measurableSet_Ioc measurableSet_Ioc he hf hn
  obtain ⟨h₃,h₄,_⟩ := pressure_range hb.weight hh
  have hD : 0 ≤ baseP i β+0.05 := by unfold pressGap at h₃;linarith only [h₃]
  exact ⟨(risk_sum hM hD h₃ h₄ n).trans h₁,
    le_trans (sub_le_sub (mul_le_mul_of_nonneg_left
        (dual_sum hM hD hn (80+n)) (sq_nonneg _)) le_rfl) h₂⟩

end Wits.Gaussian.V14.Geo.OuterTrial

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc (F pt g frac val_times val_g val_plus val_frac val_k)
open Calc.BackRoof (endpoint signal signal_eq endpoint_eq)
open Gain Gain.Rows60Rapid Gain.Rows60Rapid.FirstGrid
open GateCount
set_option maxHeartbeats 46000000
set_option maxRecDepth 50000
set_option Elab.async false

variable {p : Parameters} {s b i j k d t n A B z : ℕ} {y w : ℝ} {H : Early.Band}

section
variable {a a₀ q r u : ℝ} {T : ℝ → ℝ}

theorem debit_exact (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hb : Bands a (a-r) (centerHi s) ((CutBills.width b:ℝ)/40) (span s b)
      ((b:ℝ)/40) (shift b) (pad b))
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hj : 101 ≤ j) (h₀ : a₀ ≤ a) (hz : 0 < z)
    (hm : Numeric.trial z ≤ tail p (a₀-(CutBills.width b:ℝ)/40)/tail p (a₀+node j)-1) :
    (debit b i j z).val - R (p.fit T) u ≤ Packet.L p.source (Iic (a+q)) T (p.fit T) := by
  have his := hh.signal.1
  have he := (exact_tables ht hp hk hi ho hb hq hc hh h₀ hm (Numeric.positive hz)
    (start_point his le_rfl rfl) (by norm_num : (0:ℝ)<1)).2
  have hv := sum_le (β:=((b:ℝ)/40)) (z:=z) his le_rfl le_rfl (b:=b) rfl hz
  let G := 5*i-(j+1)+Affine.extra j
  have hg : (g (5*G)).val ≤ gapFloor i j := by
    rw [←gap_equal his hh.offset.2,val_g]
    have hx : 10*G ≤ exactGap i j := by
      unfold G exactGap Affine.extra
      split_ifs <;> omega
    have hy := Nat.cast_le (α:=ℝ) |>.mpr hx
    push_cast at hy ⊢
    linarith only [hy]
  have hh := mul_le_mul (pow_le_pow_left₀ (Calc.nonneg _) hg 2) hv
    (by unfold Outer.Gap.val;positivity) (sq_nonneg _)
  have hd : (debit b i j z).val = (g (5*G)).val^2 * Outer.Gap.val (sumFee z b i i) := by
    dsimp only [debit]
    rw [val_times,val_times,val_frac _ (by decide),pow_two]
    rfl
  rw [hd]
  rw [one_mul] at he
  exact (sub_le_sub hh le_rfl).trans he

end
section
variable {r : ℕ}
def ExactBeats (r d n : ℕ) (H : Early.Band) (P B : F) :=
  Strict (B + Calc.hiH r * (g r+Calc.k 2*g d) + Calc.charge r (r+d) +
    Calc.k 25*cost r H)
    (g n + Calc.common (r+d) + Calc.k 25*P)

instance (r d n : ℕ) (H : Early.Band) (P B : F) : Decidable (ExactBeats r d n H P B) := by
  unfold ExactBeats
  infer_instance

theorem exact_beats {P W : F} (h : ExactBeats r d n H P W) :
    W.val + (Calc.hiH r).val * (pt r+2*pt d) + (Calc.charge r (r+d)).val +
      25*rebate r H < pt n + (25+(pt r+pt d)^2) + 25*P.val := by
  have he := strict h
  simp only [val_plus,val_times,val_k,cost_eq,Calc.common_value,Calc.sum_val,Nat.cast_ofNat] at he
  rw [show (g r).val = pt r from val_g r,show (g d).val = pt d from val_g d,
    show (g n).val = pt n from val_g n] at he
  linarith only [he]

end
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
