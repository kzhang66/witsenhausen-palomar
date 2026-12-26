/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee2
public import WitsBenchmark.V14CP86Proof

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

def Course (A V G J K E z w : ℕ) (xs : List ℕ) : Prop :=
  0 < z ∧ w ≤ z ∧ (z-w)*25*5 ≤ z*80 ∧
  Numeric.Certified 8234 (10134+25*J) z ∧
  Numeric.Certified 10134 (10134+25*J) w ∧
  Numeric.Certified 8234 10134 1330 ∧
  z ≤ 17150 ∧ 500 ≤ K ∧ 100*E ≤ 47*K ∧ Chain z E K V (G+K) A xs

instance (A V G J K E z w : ℕ) (xs : List ℕ) : Decidable (Course A V G J K E z w xs) := by
  unfold Course
  infer_instance

theorem advance {xs : List ℕ} (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hr : R (p.fit T) u < (V:ℝ)/100)
    (hcell : Course A V G J K E z w xs) (hq : node J ≤ q)
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000)
    (hd : (A:ℝ)/1000 ≤ u-a) : ((G:ℝ)+(K:ℝ))/1000 < u-a := by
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
theorem anchor38j109 : Course 4110 38 4100 109 536 251 8842 3216 [4424, 4558, 4609, 4627, 4634, 4636, 4637] := by fee_decide [Course,Chain,Box]
theorem anchor38j119 : Course 4110 38 4100 119 540 253 10385 3877 [4489, 4641] := by fee_decide [Course,Chain,Box]
theorem anchor38j120 : Course 4110 38 4100 120 620 291 10553 3950 [4479, 4635, 4693, 4713, 4720, 4721] := by fee_decide [Course,Chain,Box]
theorem anchor38j124 : Course 4110 38 4100 124 650 305 11255 4250 [4499, 4662, 4722, 4743, 4750, 4751] := by fee_decide [Course,Chain,Box]
theorem anchor38j130 : Course 4110 38 4100 130 675 277 12397 4740 [4516, 4687, 4749, 4771, 4776] := by fee_decide [Course,Chain,Box]
theorem anchor38j135 : Course 4110 38 4100 135 700 253 13439 5187 [4527, 4704, 4769, 4792, 4800, 4801] := by fee_decide [Course,Chain,Box]
theorem anchor38j140 : Course 4110 38 4100 140 720 232 14572 5672 [4540, 4724, 4792, 4816, 4821] := by fee_decide [Course,Chain,Box]
theorem anchor38j144 : Course 4110 38 4100 144 740 216 15548 6090 [4546, 4736, 4807, 4832, 4840, 4841] := by fee_decide [Course,Chain,Box]
theorem anchor42j109 : Course 4110 42 4000 109 522 245 8842 3216 [4352, 4457, 4499, 4515, 4521, 4523] := by fee_decide [Course,Chain,Box]
theorem anchor42j116 : Course 4110 42 4000 116 540 253 9895 3668 [4395, 4517, 4541] := by fee_decide [Course,Chain,Box]
theorem anchor42j120 : Course 4110 42 4000 120 610 286 10553 3950 [4407, 4534, 4584, 4602, 4609, 4611] := by fee_decide [Course,Chain,Box]
theorem anchor42j122 : Course 4110 42 4000 122 625 293 10898 4097 [4416, 4548, 4599, 4618, 4625, 4626] := by fee_decide [Course,Chain,Box]
theorem anchor42j125 : Course 4110 42 4000 125 645 302 11437 4329 [4431, 4569, 4622, 4641, 4646] := by fee_decide [Course,Chain,Box]
theorem anchor42j129 : Course 4110 42 4000 129 665 282 12199 4655 [4441, 4584, 4638, 4658, 4665, 4666] := by fee_decide [Course,Chain,Box]
theorem anchor42j133 : Course 4110 42 4000 133 685 263 13012 5003 [4450, 4598, 4654, 4675, 4682, 4685, 4686] := by fee_decide [Course,Chain,Box]
theorem anchor42j137 : Course 4110 42 4000 137 700 245 13881 5376 [4462, 4615, 4673, 4695, 4701] := by fee_decide [Course,Chain,Box]
theorem anchor42j140 : Course 4110 42 4000 140 715 232 14572 5672 [4468, 4625, 4685, 4707, 4715, 4716] := by fee_decide [Course,Chain,Box]
theorem anchor42j143 : Course 4110 42 4000 143 730 220 15298 5983 [4473, 4634, 4696, 4719, 4727, 4730, 4731] := by fee_decide [Course,Chain,Box]
theorem anchor42j146 : Course 4110 42 4000 146 740 209 16061 6310 [4481, 4646, 4711, 4735, 4741] := by fee_decide [Course,Chain,Box]
theorem anchor42j148 : Course 4200 42 4000 148 755 207 16592 6537 [4529, 4671, 4725, 4745, 4753, 4755, 4756] := by fee_decide [Course,Chain,Box]
theorem anchor42j151 : Course 4200 42 4000 151 760 200 17150 6893 [4535, 4681, 4736, 4757, 4761] := by fee_decide [Course,Chain,Box]
theorem anchor44j109 : Course 4110 44 3900 109 536 251 8842 3216 [4313, 4403, 4437] := by fee_decide [Course,Chain,Box]
theorem anchor44j119 : Course 4110 44 3900 119 540 253 10385 3877 [4380, 4441] := by fee_decide [Course,Chain,Box]
theorem anchor44j120 : Course 4110 44 3900 120 645 303 10553 3950 [4364, 4476, 4520, 4537, 4544, 4546] := by fee_decide [Course,Chain,Box]
theorem anchor44j129 : Course 4110 44 3900 129 695 279 12199 4655 [4393, 4517, 4566, 4585, 4592, 4595, 4596] := by fee_decide [Course,Chain,Box]
theorem anchor44j139 : Course 4110 44 3900 139 740 235 14338 5571 [4416, 4554, 4609, 4630, 4638, 4641] := by fee_decide [Course,Chain,Box]
theorem anchor44j148 : Course 4110 44 3900 148 750 202 16592 6537 [4450, 4605, 4651] := by fee_decide [Course,Chain,Box]
theorem anchor44j150 : Course 4200 44 3900 150 770 200 17140 6773 [4495, 4626, 4671] := by fee_decide [Course,Chain,Box]
theorem anchor40j111 : Course 4110 40 4100 111 504 236 9131 3340 [4406, 4532, 4580, 4598, 4605] := by fee_decide [Course,Chain,Box]
theorem anchor40j112 : Course 4110 40 4100 112 513 241 9279 3404 [4411, 4539, 4588, 4606, 4613, 4614] := by fee_decide [Course,Chain,Box]
theorem anchor40j114 : Course 4110 40 4100 114 527 247 9582 3534 [4421, 4554, 4604, 4622, 4628] := by fee_decide [Course,Chain,Box]
theorem anchor40j117 : Course 4110 40 4100 117 540 253 10056 3737 [4438, 4577, 4629, 4641] := by fee_decide [Course,Chain,Box]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish
