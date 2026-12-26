/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP58North

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open CP50Dense (narrowSpan)
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s i j k J b z S N h U : ℕ} {a q r u m M β ξ c : ℝ}

/-- Avoid rounding the pressure certificate down to an integer number of risk cells. -/
def Dense (S J h b z U N : ℕ) : Prop :=
  width b < origin S ∧ 0 < z ∧
  Numeric.Certified (25*(origin S-width b)) (25*(origin S+J)) z ∧
  ∀ v : Fin N, let i := 161+v.val;
                100*unit*(U+(h+1)^2) ≤
                  (narrowSpan i h)^2*CP50Dense.score z (i+b) + 100*unit*(i-h)^2

instance (S J h b z U N : ℕ) : Decidable (Dense S J h b z U N) := by unfold Dense;infer_instance

private theorem price_cast {G D V : ℕ}
    (hx : 100*unit*(U+(h+1)^2) ≤ G^2*V+100*unit*D^2) :
    (U:ℝ)/(40000:ℝ)+0.04*(((h+1:ℕ):ℝ)/40)^2 ≤ ((G:ℝ)/2000)^2 * val V + 0.04*((D:ℝ)/40)^2 := by
  have h' := Nat.cast_le (α:=ℝ) |>.mpr hx
  push_cast at h' ⊢
  unfold val
  rw [←mul_div_assoc]
  rw [←sub_le_iff_le_add,le_div_iff₀ unit_pos]
  linarith only [h']

theorem exact_floor (hi : 161 ≤ i) (hj : j ≤ h) (hu : h ≤ 119)
    (hd : TieBox i j k q (u-(a+q)) M)
    (hx : 100*unit*(U+(h+1)^2) ≤
      (narrowSpan i h)^2*CP50Dense.score z (i+b)+100*unit*(i-h)^2) :
    (U:ℝ)/(40000:ℝ)+0.04*(node j+0.025)^2 ≤
      (gapFloor i j)^2*val (CP50Dense.score z (i+b)) + 0.04*(u-(a+q))^2 := by
  have hu' : (h:ℝ) ≤ 119 := by exact_mod_cast hu
  have hj' := Nat.cast_le (α:=ℝ) |>.mpr hj
  have hs : (narrowSpan i h:ℝ)/2000 ≤ gapFloor i j := by
    unfold narrowSpan gapFloor slopeEdge Saving.Near.rate node
    have h₃ : (j:ℝ)/40+0.025 ≤ 3 := by linarith only [hu',hj']
    rw [Nat.cast_sub (by omega),if_pos h₃]
    push_cast
    linarith only [hj']
  have hlow : h ≤ i := by omega
  have hD : ((i-h:ℕ):ℝ)/40 ≤ u-(a+q) := by
    apply le_trans _ hd.dCell.1
    unfold floorD node
    rw [Nat.cast_sub hlow]
    linarith only [hj']
  have hu₀ : node j+0.025 ≤ ((h+1:ℕ):ℝ)/40 := by
    unfold node
    push_cast
    linarith only [hj']
  have h₁ := pow_le_pow_left₀ (by unfold node; positivity) hu₀ 2
  have h₂ := pow_le_pow_left₀ (by positivity) hD 2
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2)
    (val_nonneg (CP50Dense.score z (i+b)))
  linarith only [price_cast hx,h₁,h₂,h₃]

theorem reject_dense (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a ∈ Icc (centerLo s) (centerHi s)) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (he : Dense S J h b z U N) (hS : S ≤ s) (hJ : J ≤ j) (hj : j ≤ h) (hu : h ≤ 119)
    (hl : 161 ≤ i) (hI : i < 161+N)
    (hm : (width b:ℝ)/40 ≤ m) (hw : β=(b:ℝ)/40)
    (hr : R (p.fit T) a < (U:ℝ)/(40000:ℝ)) : False := by
  obtain ⟨h₀,hz,hz',hx⟩ := he
  specialize hx ⟨i-161,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hl] at hx
  have hM := (Numeric.mass (p:=p) (s:=S) (j:=J) hp h₀ hm hz').trans
    (north hp hS hJ (lt_of_lt_of_le (by
      have : 0 < width b := by unfold width;split_ifs <;> decide
      positivity) hm))
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have hh' := hh.signal.1
  have hL := (tie_tables ht hp hk' hi ho ha hb hq hc hh hM
    (Numeric.positive hz) (Numeric.usable hh' hw) (by norm_num : (0:ℝ)<1)).1
  have hR := (mul_le_mul_of_nonneg_left (CP50Dense.price hh' hw hz) (sq_nonneg _)).trans hL
  have hU := (price_test hc hh le_rfl).2.1
  have hF := exact_floor hl hj hu hh hx
  exact (not_lt_of_ge (hF.trans ((add_le_add hR le_rfl).trans hU))) (add_lt_add_of_lt_of_le hr le_rfl)
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Reserve
