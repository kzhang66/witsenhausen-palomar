/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP77Moment

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish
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


variable {G : ℕ}

def Box (z E K V l h : ℕ) : Prop :=
  K ≤ l ∧ 4025 ≤ min l (l-K+E+468) ∧ h ≤ 5220 ∧
  z*E ≤ 1000*(l-K) ∧
  10000*V*unit ≤ (l-K+E)^2*tally z (h+80) (min l (l-K+E+468))

instance (z E K V l h : ℕ) : Decidable (Box z E K V l h) := by
  unfold Box
  infer_instance

def Chain (z E K V D : ℕ) : ℕ → List ℕ → Prop
  | l, [] => D < l
  | l, h::hs => Box z E K V l h ∧ Chain z E K V D h hs

instance (z E K V D l : ℕ) (hs : List ℕ) :
    Decidable (Chain z E K V D l hs) := by
  induction hs generalizing l with
  | nil => rw [Chain];infer_instance
  | cons h hs ih =>
    haveI := ih h
    rw [Chain]
    infer_instance

theorem cover {x : ℝ} {hs : List ℕ} (hw : Chain z E K V D l hs)
    (hx : (l:ℝ)/1000 ≤ x) (hu : x ≤ (D:ℝ)/1000) :
    ∃ i j, Box z E K V i j ∧ x ∈ Icc ((i:ℝ)/1000) ((j:ℝ)/1000) := by
  induction hs generalizing l with
  | nil =>
    rw [Chain] at hw
    have h : (D:ℝ) < l := by exact_mod_cast hw
    linarith only [h,hx,hu]
  | cons h hs ih =>
    rw [Chain] at hw
    rcases le_total x ((h:ℝ)/1000) with h₁|h₁
    · exact ⟨l,h,hw.1,hx,h₁⟩
    exact ih hw.2 h₁

set_option maxHeartbeats 150000000



theorem reserve (h : M ≤ tail p (a-1.9)/tail p (a+q)-1)
    (h' : 1.33 ≤ tail p (a-1.9)/tail p a-1) (hM : M ≤ 17.15) :
    0.60*M ≤ tail p (a-1.9)/tail p (a+q)-tail p a/tail p (a+q) := by
  have h₁ := (le_div_iff₀ (tpos p (a+q))).mp (le_sub_iff_add_le.mp h)
  have h₂ := (le_div_iff₀ (tpos p a)).mp (le_sub_iff_add_le.mp h')
  rw [←sub_div,le_div_iff₀ (tpos p (a+q))]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hM (tpos p (a+q)).le,tpos p (a+q)]

theorem shift (x M D : ℝ) (hm : 0 ≤ M) (hx : x ≤ 0) (hd : D ≤ 5.22) :
    0.47*baseOdds M (D+0.08) x ≤ baseOdds (0.60*M) (D+0.125) x := by
  let t := -(D+0.08)*(x+(D+0.08)/2)
  let b := -(D+0.125)*(x+(D+0.125)/2)
  have hh : 47/60 ≤ Real.exp (b-t) := by
    have ha : (0.97:ℝ) ≤ Real.exp ((b-t)/8) := by
      apply le_trans _ (Real.add_one_le_exp _)
      unfold b t
      linarith only [hx,hd]
    have hw := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.97) ha 8
    rw [← Real.exp_nat_mul, show ((8:ℕ):ℝ)*((b-t)/8)=b-t by push_cast;ring] at hw
    exact le_trans (by norm_num) hw
  rw [Real.exp_sub] at hh
  have h₀ := (le_div_iff₀ (Real.exp_pos _)).mp hh
  change 0.47*(M*Real.exp t) ≤ 0.60*M*Real.exp b
  linarith only [mul_le_mul_of_nonneg_left h₀ hm]

def Band (V G J K E z w : ℕ) (xs : List ℕ) : Prop :=
  0 < z ∧ w ≤ z ∧ (z-w)*25*5 ≤ z*80 ∧
  Numeric.Certified 8234 (10134+25*J) z ∧
  Numeric.Certified 10134 (10134+25*J) w ∧
  Numeric.Certified 8234 10134 1330 ∧
  z ≤ 17150 ∧ 500 ≤ K ∧ 100*E ≤ 47*K ∧ Chain z E K V (G+K) (3970+5*J) xs

instance (V G J K E z w : ℕ) (xs : List ℕ) : Decidable (Band V G J K E z w xs) := by
  unfold Band
  infer_instance

theorem improve {v M P N g e k : ℝ} (hv : 0 ≤ v) (hv' : v ≤ M)
    (hp : v ≤ P) (h₁ : M*e ≤ g) (h₂ : 0 ≤ e) (h₃ : e ≤ 0.47*k)
    (hn : k*(0.47*v) ≤ N-P*g) :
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
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hr : R (p.fit T) u < (V:ℝ)/100)
    (hcell : Band V G J K E z w xs) (hq : node J ≤ q)
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000)
    (hd : (3970+5*(J:ℝ))/1000 ≤ u-a) : ((G:ℝ)+(K:ℝ))/1000 < u-a := by
  by_contra! hn
  obtain ⟨hz,hW,hB,hm₀,hw₀,hreserve,hbound₀,hK,hE,hG⟩ := hcell
  have hn' : u-a ≤ ((G+K:ℕ):ℝ)/1000 := by push_cast;exact hn
  obtain ⟨l,h,⟨hl,hI,hU,hZ,hnum⟩,hs⟩ := cover hG (by push_cast;exact hd) hn'
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have hopt : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk'];exact hc.chosen
  have hb : WeightBand a 1.9 0.125 := Or.inl ⟨he,Or.inl ⟨rfl,rfl⟩⟩
  have ha : (10.134:ℝ) ≤ a := hi.first.le
  have hj' : Calc.pt (10134+25*J) = (10.134:ℝ)+node J := by unfold Calc.pt node;push_cast;ring
  have hbase : Calc.pt 8234 = (10.134:ℝ)-1.9 := by norm_num [Calc.pt]
  have hcenter : Calc.pt 10134 = (10.134:ℝ) := by norm_num [Calc.pt]
  have hM : Numeric.trial z ≤ tail p (10.134-1.9)/tail p (10.134+node J)-1 := by
    have h := Numeric.reverse (p:=p) hp (by decide : 0<8234) (by omega : 8234≤10134+25*J) hm₀
    rw [hj',hbase] at h
    unfold Numeric.trial
    linarith only [h]
  have hN : Numeric.trial w ≤ tail p (10.134-0)/tail p (10.134+node J)-1 := by
    have h := Numeric.reverse (p:=p) hp (by decide : 0<10134) (by omega : 10134≤10134+25*J) hw₀
    rw [hj',hcenter] at h
    rw [sub_zero]
    unfold Numeric.trial
    linarith only [h]
  obtain ⟨hw₁,hw₂⟩ := Weighted.mix_beta (B:=80) hW hB (by norm_num : (0.125:ℝ)=((5:ℕ):ℝ)/40)
  have h₂ : 1.33 ≤ tail p (10.134-1.9)/tail p 10.134-1 := by
    have h := Numeric.reverse (p:=p) hp (by decide : 0<8234) (by decide : 8234≤10134) hreserve
    rw [hbase,hcenter] at h
    push_cast at h
    linarith only [h]
  have h₃ := reserve (a:=10.134) (q:=node J) hM h₂ (by
    have h : (z:ℝ) ≤ 17150 := by exact_mod_cast hbound₀
    unfold Numeric.trial
    linarith only [h])
  have hg : ((l-K:ℕ):ℝ)/1000 ≤ u-leftSignal T (a+q) := by
    rw [Nat.cast_sub hl]
    linarith only [hs.1,hj]
  have h₄ : (K:ℝ) ≥ 500 := by exact_mod_cast hK
  have h₅ : (h:ℝ)/1000 ≤ 5.22 := by
    have h' : (h:ℝ) ≤ 5220 := by exact_mod_cast hU
    linarith only [h']
  let I := min l (l-K+E+468)
  have hle : (I:ℝ) ≤ l := by exact_mod_cast (min_le_left l (l-K+E+468))
  have hbound : (I:ℝ) ≤ ((l-K+E:ℕ):ℝ)+468 := by
    exact_mod_cast (min_le_right l (l-K+E+468))
  have hpay : (((l-K+E:ℕ):ℝ)/1000)^2 * val (tally z (h+80) I) ≤ R (p.fit T) u := by
    have ht' : 0 < l-K := by
      by_contra! hbad
      have hsize : 4025 ≤ l-K+E+468 := hI.trans (min_le_right _ _)
      have hpos : 0 < E := by omega
      have hprod := Nat.mul_pos hz hpos
      omega
    have hg' : 0 < u-leftSignal T (a+q) :=
      lt_of_lt_of_le (by positivity) hg
    have hI' : 4025 ≤ I := hI
    refine Fine.Corrected.posterior_sum ht hopt hg' hI' (by linarith only [hbound]) hz ?_
    intro x hx v hv hv' hv''
    have hx₁ : 1 ≤ u-a+x := by linarith only [hs.1,hx.1,hle]
    have hx₂ := hx.2.le
    have hf := split_odds (B:=0.08) ht hp hk' hi ho (min_incoming hi) hb ha hq
      (by unfold node;positivity) hM hN (by norm_num) (by unfold Numeric.trial;positivity)
      hw₁ (by norm_num at hw₂ ⊢;exact hw₂) hs.2 hx₁
    rw [show ((h+80:ℕ):ℝ)/1000=(h:ℝ)/1000+0.08 by push_cast;ring] at hv''
    rw [Nat.cast_add,add_div]
    apply improve (k:=(K:ℝ)/1000) hv hv' (hv''.trans hf)
    · have h₀ := (Nat.cast_le (α:=ℝ)).mpr hZ
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h₀
      unfold Numeric.trial
      linarith only [h₀]
    · positivity
    · have h₀ : 100*(E:ℝ) ≤ 47*(K:ℝ) := by exact_mod_cast hE
      linarith only [h₀]
    have h₆ := (Numeric.positive hz).le
    have h₇ := moment_credit (K:=(K:ℝ)/1000) ht hp hk' hi ho (min_incoming hi) hb ha hq
      (by unfold node;positivity) h₃ (by positivity) hs.2 hx₁ hopt hg
      (by rw [Nat.cast_sub hl];linarith only [hs.1,h₄]) (by positivity)
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hv'' (by norm_num : (0:ℝ) ≤ 0.47)).trans
        (shift _ _ _ h₆ hx₂ h₅)) (by positivity : (0:ℝ) ≤ (K:ℝ)/1000)).trans h₇
  refine not_lt_of_ge (le_trans ?_ hpay) hr
  have h₀ := (Nat.cast_le (α:=ℝ)).mpr hnum
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₀
  rw [val,←mul_div_assoc,le_div_iff₀ unit_pos]
  unfold I
  linarith only [h₀]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish
