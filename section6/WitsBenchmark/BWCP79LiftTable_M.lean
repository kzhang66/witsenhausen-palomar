/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWCP72Bands

@[expose] public section

/-! ### BWCP79LiftTable -/
section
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

theorem jump12v32g4400_109 : Panel 12 109 570 32 4970 14905 4611 87 [4624, 4849, 4930, 4957, 4966, 4969, 4970, 4971] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_114 : Panel 12 114 600 32 5000 16329 5114 86 [4643, 4879, 4963, 4992, 5001] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_120 : Panel 12 120 640 32 5040 18222 5782 86 [4661, 4909, 4998, 5028, 5038, 5041] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_128 : Panel 12 128 690 32 5090 21101 6798 85 [4687, 4951, 5046, 5078, 5088, 5092] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_138 : Panel 12 138 750 32 5150 25368 8303 85 [4716, 5001, 5104, 5138, 5149, 5152] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_150 : Panel 12 150 820 32 5220 31690 10534 84 [4750, 5060, 5172, 5210, 5222] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_164 : Panel 12 164 905 32 5305 41187 13885 83 [4785, 5124, 5248, 5289, 5302, 5306] := by fee_decide [Panel,Chain,Box]
theorem jump12v32g4400_181 : Panel 12 181 910 32 5310 56857 19415 83 [4883, 5259, 5388] := by fee_decide [Panel,Chain,Box]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end

/-! ### BWCP86FloorTable -/
section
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

theorem jump0v35g3970_109 : Panel 0 109 575 35 4545 8628 3162 80 [4348, 4463, 4513, 4534, 4543, 4547] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_115 : Panel 0 115 615 35 4585 9497 3538 79 [4368, 4495, 4550, 4574, 4583, 4587] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_123 : Panel 0 123 665 35 4635 10792 4098 78 [4394, 4536, 4599, 4625, 4636] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_133 : Panel 0 133 730 35 4700 12667 4909 77 [4421, 4582, 4654, 4684, 4696, 4701] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_146 : Panel 0 146 805 35 4775 15614 6183 76 [4458, 4644, 4727, 4762, 4775, 4780] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_161 : Panel 0 161 895 35 4865 19913 8041 75 [4492, 4705, 4802, 4843, 4859, 4865, 4867] := by fee_decide [Panel,Chain,Box]
theorem jump0v35g3970_179 : Panel 0 179 910 35 4880 26753 10999 74 [4586, 4845, 4955] := by fee_decide [Panel,Chain,Box]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end

/-! ### V14CP72Jump -/
section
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


theorem cross {xs : List ℕ} (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo A ≤ a) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < (V:ℝ)/100)
    (hcell : Panel A J K V D z w B xs) (hq : node J ≤ q)
    (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) : (D:ℝ)/1000 < u-a := by
  by_contra! hn
  obtain ⟨hw,hz,hW,hB,hm₀,hw₀,hK,hG⟩ := hcell
  obtain ⟨l,h,⟨hl,hnum⟩,hs⟩ := cover hG (by norm_num;linarith only [hd] : ((4110:ℕ):ℝ)/1000 ≤ u-a) hn
  have hb : WeightBand a 1.9 0.125 := Or.inl ⟨he,Or.inl ⟨rfl,rfl⟩⟩
  have hm : (width 5:ℝ)/40 ≤ 1.9 := by norm_num [width]
  have hM := Numeric.mass (p:=p) (s:=A) (j:=J) hp hw hm hm₀
  have hN := Numeric.mass (p:=p) (s:=A) (j:=J) (w:=0) (m:=0)
    hp (by unfold origin;omega) (by norm_num) hw₀
  obtain ⟨hw₁,hw₂⟩ := Weighted.mix_beta hW hB (by norm_num : (0.125:ℝ)=((5:ℕ):ℝ)/40)
  have hpay := Weighted.free_pressure ht hp hk hi ho ha (min_incoming hi) hb hq hc hl hK
    hs hM hz hN hw₁ hw₂ hj
  have hg : ((l-K:ℕ):ℝ)/1000 ≤ u-leftSignal T (a+q) := by
    rw [Nat.cast_sub (by omega)]
    linarith only [hs.1,hj]
  have hsq := pow_le_pow_left₀ (by positivity) hg 2
  have hpos : 0 ≤ val (tally z (h+B) (l-K+468)) := by
    rw [val]
    exact div_nonneg (Nat.cast_nonneg _) unit_pos.le
  refine not_lt_of_ge (le_trans ?_ ((mul_le_mul_of_nonneg_right hsq hpos).trans hpay)) hr
  have h₀ := (Nat.cast_le (α:=ℝ)).mpr hnum
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₀
  rw [val,←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [h₀]

theorem late_jump (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : a ∈ Ico (18.5:ℝ) 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.32)
    (hq : 2.95 < q) :
    5.4 < u-a ∧ 4.7 < u-leftSignal T (a+q) ∧ 1.9 < u-(a+q) := by
  have hb := ho.slab q ⟨by linarith only [hq],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have h₂ := hb.2.2.1
  have H {J K D z w B : ℕ} {xs : List ℕ} (h : Panel 34 J K 32 D z w B xs) :=
    cross ht hp hk hi ho hc (by norm_num [centerLo];linarith only [ha.1] : centerLo 34 ≤ a)
      ha.2 hd (by norm_num;linarith only [hr] : R (p.fit T) u < ((32:ℕ):ℝ)/100) h
  rcases le_total q 3.5 with h|h
  · have hm := H band700 (by norm_num [node];linarith only [hq]) (by norm_num;linarith only [h₁,h])
    norm_num at hm
    exact ⟨by linarith only [hm],by linarith only [hm,h₁,h],by linarith only [hm,h]⟩
  rcases le_total q 3.7 with h'|h'
  · have hm := H band740 (by norm_num [node];linarith only [h]) (by norm_num;linarith only [h₁,h'])
    norm_num at hm
    constructor
    · linarith only [hm]
    constructor <;> linarith only [hm,h₁,h']
  rcases le_total q 3.78 with h''|h''
  · have hm := H band756 (by norm_num [node];linarith only [h']) (by norm_num;linarith only [h₁,h''])
    norm_num at hm
    constructor
    · linarith only [hm]
    constructor <;> linarith only [hm,h₁,h'']
  rcases le_total q 3.81 with h₃|h₃
  · have hm := H band762 (by norm_num [node];linarith only [h'']) (by norm_num;linarith only [h₁,h₃])
    norm_num at hm
    constructor
    · linarith only [hm]
    constructor <;> linarith only [hm,h₁,h₃]
  have hm := H band900 (by norm_num [node];linarith only [h₃]) (by norm_num;linarith only [h₂])
  norm_num at hm
  refine ⟨by linarith only [hm],by linarith only [hm,h₂],?_⟩
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  by_contra! h₄
  have h₅ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.81 by norm_num) h₃ 2
  have h₆ := mul_nonneg (sub_nonneg.mpr h₄)
    (show 0 ≤ 1.9+(u-(a+q)) by linarith only [hm,ho.upper])
  linarith only [hc.low,h₀,hr,h₅,h₆]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end

/-! ### V14CP76HalfTable -/
section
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

theorem jump12v29g4500_109 : Panel 12 109 570 29 5070 14905 4611 87 [4693, 4944, 5031, 5059, 5068, 5070, 5071] := by decide +kernel
theorem jump12v29g4500_114 : Panel 12 114 600 29 5100 16329 5114 86 [4712, 4973, 5063, 5092, 5101] := by decide +kernel
theorem jump12v29g4500_120 : Panel 12 120 640 29 5140 18222 5782 86 [4730, 5003, 5097, 5128, 5137, 5140, 5141] := by decide +kernel
theorem jump12v29g4500_128 : Panel 12 128 690 29 5190 21101 6798 85 [4754, 5044, 5145, 5177, 5187, 5190, 5191] := by decide +kernel
theorem jump12v29g4500_138 : Panel 12 138 750 29 5250 25368 8303 85 [4783, 5094, 5202, 5236, 5246, 5250, 5251] := by decide +kernel
theorem jump12v29g4500_150 : Panel 12 150 820 29 5320 31690 10534 84 [4816, 5153, 5270, 5307, 5318, 5321] := by decide +kernel
theorem jump12v29g4500_164 : Panel 12 164 900 29 5400 41187 13885 83 [4851, 5218, 5347, 5387, 5399, 5403] := by decide +kernel
theorem jump12v29g4500_180 : Panel 12 180 910 29 5410 55782 19035 83 [4940, 5340, 5472] := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end

/-! ### V14CP80LiftTable -/
section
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

theorem jump0v29g4200_109 : Panel 0 109 570 29 4770 8628 3162 80 [4488, 4664, 4734, 4760, 4769, 4772] := by decide +kernel
theorem jump0v29g4200_114 : Panel 0 114 605 29 4805 9346 3473 79 [4504, 4689, 4763, 4790, 4800, 4804, 4805, 4806] := by decide +kernel
theorem jump0v29g4200_121 : Panel 0 121 645 29 4845 10452 3951 78 [4528, 4728, 4807, 4836, 4847] := by decide +kernel
theorem jump0v29g4200_129 : Panel 0 129 695 29 4895 11880 4568 77 [4551, 4767, 4853, 4884, 4895, 4899] := by decide +kernel
theorem jump0v29g4200_139 : Panel 0 139 755 29 4955 13949 5463 77 [4577, 4812, 4906, 4940, 4953, 4957] := by decide +kernel
theorem jump0v29g4200_151 : Panel 0 151 825 29 5025 16928 6751 76 [4607, 4865, 4969, 5007, 5021, 5026] := by decide +kernel
theorem jump0v29g4200_165 : Panel 0 165 900 29 5100 21255 8622 75 [4639, 4926, 5043, 5085, 5100, 5105] := by decide +kernel
theorem jump0v29g4200_180 : Panel 0 180 910 29 5110 27199 11192 74 [4718, 5039, 5162] := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
end
end
