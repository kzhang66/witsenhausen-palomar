/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP77Moment
public import WitsBenchmark.BWCP79LiftTable_M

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

def Pin (J K E z w : ℕ) (xs : List ℕ) : Prop :=
  0 < z ∧ w ≤ z ∧ (z-w)*25*5 ≤ z*90 ∧
  Numeric.Certified (25*(origin 12-width 5)) (25*(origin 12+J)) z ∧
  Numeric.Certified (25*(origin 12-0)) (25*(origin 12+J)) w ∧
  500 ≤ K ∧ E ≤ 150 ∧ Chain z E K 32 (4520+K) (4400+5*J) xs

instance (J K E z w : ℕ) (xs : List ℕ) : Decidable (Pin J K E z w xs) := by
  unfold Pin
  infer_instance
theorem pin32 {xs : List ℕ} (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo 12 ≤ a) (he : a < 20)
    (hr : R (p.fit T) u < 0.32)
    (hcell : Pin J K E z w xs) (hq : node J ≤ q)
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000)
    (hd : (4400+5*(J:ℝ))/1000 ≤ u-a) : (4520+(K:ℝ))/1000 < u-a := by
  by_contra! hn
  obtain ⟨hz,hW,hB,hm₀,hw₀,hK,hE,hG⟩ := hcell
  have hn' : u-a ≤ ((4520+K:ℕ):ℝ)/1000 := by push_cast;exact hn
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

end
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}


theorem jump12v32g4400 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo 12 ≤ a) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < ((32:ℕ):ℝ)/100)
    (hq : node 109 ≤ q) (hu : q < 4.55) :
    4400/1000 < u-a-0.20*q ∧ 4400/1000 < u-leftSignal T (a+q) := by
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {J K D z w B : ℕ} {xs : List ℕ} (h : Panel 12 J K 32 D z w B xs) :=
    cross ht hp hk hi ho hc ha he hd hr h
  have hx : 4400/1000 < u-a-0.20*q := by
    rcases le_total q (node 114) with h|h114
    · have hb' := H jump12v32g4400_109 hq (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 120) with h|h120
    · have hb' := H jump12v32g4400_114 h114 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 128) with h|h128
    · have hb' := H jump12v32g4400_120 h120 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 138) with h|h138
    · have hb' := H jump12v32g4400_128 h128 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 150) with h|h150
    · have hb' := H jump12v32g4400_138 h138 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 164) with h|h164
    · have hb' := H jump12v32g4400_150 h150 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 181) with h|h181
    · have hb' := H jump12v32g4400_164 h164 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 182) with h|h182
    · have hb' := H jump12v32g4400_181 h181 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    norm_num [node] at h182
    linarith only [h182,hu]
  exact ⟨hx,by linarith only [hx,h₁]⟩

theorem gap44 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : a ∈ Ico (13:ℝ) 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.32)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.4 < u-a-0.20*q ∧ 4.4 < u-leftSignal T (a+q) ∧
      1.6 < u-(a+q) := by
  have ha' : centerLo 12 ≤ a := by norm_num [centerLo];linarith only [ha.1]
  have hq' : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  obtain ⟨hg,hs⟩ := jump12v32g4400 ht hp hk hi ho hc ha' ha.2 hd
    (by norm_num;linarith only [hr]) hq' hq.2
  refine ⟨by linarith only [hg],by linarith only [hs],?_⟩
  by_contra! hu
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have h₃ : 0 ≤ 1.6+(u-(a+q)) := by linarith only [hd,hq.2]
  rcases le_total q 3.5 with hl|hl
  · linarith only [hl,hg,hu]
  rcases le_total q 3.64 with hm|hm
  · have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
    simp only [sideValue,if_true] at hb
    rcases le_total q 3.6 with hx|hx
    · have hh : Drift.Pin 140 720 150 26323 8641 [5200,5231,5240,5241] := by decide +kernel
      have h₅ := Drift.pin32 ht hp hk hi ho hc ha' ha.2 hr hh
        (by norm_num [node];linarith only [hl])
        (by norm_num;linarith only [hb.2.2.2.1,hx])
        (by norm_num;linarith only [hg,hl])
      push_cast at h₅
      linarith only [h₅,hx,hu]
    have hh : Drift.Pin 144 730 150 28347 9355 [5227,5251] := by decide +kernel
    have h₅ := Drift.pin32 ht hp hk hi ho hc ha' ha.2 hr hh
      (by norm_num [node];linarith only [hx])
      (by norm_num;linarith only [hb.2.2.2.1,hm])
      (by norm_num;linarith only [hg,hx])
    push_cast at h₅
    linarith only [h₅,hm,hu]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.64 by norm_num) hm 2
  linarith only [hc.low,h₀,hr,h₄,mul_nonneg (sub_nonneg.mpr hu) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
