/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP77Tiles

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Drift
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

variable {E : ℕ}

theorem shift (x M D : ℝ) (hm : 0 ≤ M) (hx : x ≤ 0) (hd : D ≤ 5.6) :
    0.38*baseOdds M (D+0.09) x ≤ baseOdds (M/2) (D+0.125) x := by
  let t := -(D+0.09)*(x+(D+0.09)/2)
  let b := -(D+0.125)*(x+(D+0.125)/2)
  have hh : 0.76 ≤ Real.exp (b-t) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold b t
    linarith only [hx,hd]
  rw [Real.exp_sub] at hh
  have h₀ := (le_div_iff₀ (Real.exp_pos _)).mp hh
  change 0.38*(M*Real.exp t) ≤ M/2*Real.exp b
  linarith only [mul_le_mul_of_nonneg_left h₀ hm]

theorem improve {v M P N g e : ℝ} (hv : 0 ≤ v) (hv' : v ≤ M)
    (hp : v ≤ P) (h₁ : M*e ≤ g) (h₂ : 0 ≤ e) (h₃ : e ≤ 0.15)
    (hn : 0.5*(0.38*v) ≤ N-P*g) :
    (g+e)*(v/(1+v)) ≤ N/(1+P) := by
  have hp' := hv.trans hp
  have he : 0 ≤ g-v*e :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hv' h₂).trans h₁)
  have ht : e*v ≤ N-P*g := by
    linarith only [hn,mul_le_mul_of_nonneg_right h₃ hv,hv]
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hp) he,
    mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 1+v)]

theorem project {xs : List ℕ} (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo 12 ≤ a) (he : a < 20)
    (hr : R (p.fit T) u < 0.29)
    (hcell : Panel J K E z w xs) (hq : node J ≤ q)
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000)
    (hd : (4500+5*(J:ℝ))/1000 ≤ u-a) : (4600+(K:ℝ))/1000 < u-a := by
  by_contra! hn
  obtain ⟨hz,hW,hB,hm₀,hw₀,hK,hE,hG⟩ := hcell
  have hn' : u-a ≤ ((4600+K:ℕ):ℝ)/1000 := by push_cast;exact hn
  obtain ⟨l,h,⟨hl,hI,hU,hZ,hnum⟩,hs⟩ := cover hG (by push_cast;exact hd) hn'
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have hopt : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk'];exact hc.chosen
  have hb : WeightBand a 1.9 0.125 := Or.inl ⟨he,Or.inl ⟨rfl,rfl⟩⟩
  have hm : (width 5:ℝ)/40 ≤ 1.9 := by norm_num [width]
  have hbase : width 5 < origin 12 := by decide
  have hM := Numeric.mass (p:=p) (s:=12) (j:=J) hp hbase hm hm₀
  have hN := Numeric.mass (p:=p) (s:=12) (j:=J) (w:=0) (m:=0)
    hp (by decide) (by norm_num) hw₀
  obtain ⟨hw₁,hw₂⟩ := Weighted.mix_beta (B:=90) hW hB (by norm_num : (0.125:ℝ)=((5:ℕ):ℝ)/40)
  have h₂ : 1 ≤ tail p (centerLo 12-1.9)/tail p (centerLo 12)-1 := by
    have h := Numeric.mass (p:=p) (s:=12) (j:=0) hp hbase hm reserve12
    norm_num [Numeric.trial,floorProb,node] at h ⊢
    exact h
  have h₃ := Flat.reserve (a:=centerLo 12) (q:=node J) hM h₂
  have hg : ((l-K:ℕ):ℝ)/1000 ≤ u-leftSignal T (a+q) := by
    rw [Nat.cast_sub hl]
    linarith only [hs.1,hj]
  have h₄ : (K:ℝ) ≥ 500 := by exact_mod_cast hK
  have h₅ : (h:ℝ)/1000 ≤ 5.6 := by
    have h' : (h:ℝ) ≤ 5600 := by exact_mod_cast hU
    linarith only [h']
  let I := min l (l-K+E+468)
  have hle : (I:ℝ) ≤ l := by exact_mod_cast (min_le_left l (l-K+E+468))
  have hbound : (I:ℝ) ≤ ((l-K+E:ℕ):ℝ)+468 := by
    exact_mod_cast (min_le_right l (l-K+E+468))
  have hpay : (((l-K+E:ℕ):ℝ)/1000)^2 * val (tally z (h+90) I) ≤ R (p.fit T) u := by
    have ht' : 0 < l-K := by omega
    have hg' : 0 < u-leftSignal T (a+q) :=
      lt_of_lt_of_le (by positivity) hg
    have hI' : 4025 ≤ I := hI
    refine Fine.Corrected.posterior_sum ht hopt hg' hI' (by linarith only [hbound]) hz ?_
    intro x hx v hv hv' hv''
    have hx₁ : 1 ≤ u-a+x := by linarith only [hs.1,hx.1,hle]
    have hx₂ := hx.2.le
    have hf := split_odds (B:=0.09) ht hp hk' hi ho (min_incoming hi) hb ha hq
      (by unfold node;positivity) hM hN (by norm_num) (by unfold Numeric.trial;positivity)
      hw₁ (by norm_num at hw₂ ⊢;exact hw₂) hs.2 hx₁
    rw [show ((h+90:ℕ):ℝ)/1000=(h:ℝ)/1000+0.09 by push_cast;ring] at hv''
    rw [Nat.cast_add,add_div]
    apply improve hv hv' (hv''.trans hf)
    · have h₀ := (Nat.cast_le (α:=ℝ)).mpr hZ
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h₀
      unfold Numeric.trial
      linarith only [h₀]
    · positivity
    · have h₀ : (E:ℝ) ≤ 150 := by exact_mod_cast hE
      linarith only [h₀]
    have h₆ := (Numeric.positive hz).le
    have h₇ := moment_credit (K:=0.5) ht hp hk' hi ho (min_incoming hi) hb ha hq
      (by unfold node;positivity) h₃ (by positivity) hs.2 hx₁ hopt hg
      (by rw [Nat.cast_sub hl];linarith only [hs.1,h₄]) (by norm_num)
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hv'' (by norm_num : (0:ℝ) ≤ 0.38)).trans
        (shift _ _ _ h₆ hx₂ h₅)) (by norm_num : (0:ℝ) ≤ 0.5)).trans h₇
  refine not_lt_of_ge (le_trans ?_ hpay) hr
  have h₀ := (Nat.cast_le (α:=ℝ)).mpr hnum
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h₀
  rw [val,←mul_div_assoc,le_div_iff₀ unit_pos]
  unfold I
  linarith only [h₀]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Drift
