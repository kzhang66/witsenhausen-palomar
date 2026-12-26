/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot045_T
public import WitsBenchmark.V14CP94Depot043
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

/- V14NewAtlasEsc25 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneSageT0V0 : Block 0 6 76 84 25 25 := removeSageT0V0 fare25_ok
theorem doneSageT0V1 : Block 0 6 85 89 25 25 := removeSageT0V1 fare25_ok
theorem doneSageT0V2 : Block 0 6 90 98 25 25 := removeSageT0V2 afterQ4425_ok
theorem doneSageT0V3 : Block 0 6 99 104 25 25 := removeSageT0V3 Gain.Second.Risk27.mint4826_ok
theorem doneSageT1V0 : Block 7 21 76 86 25 25 := removeSageT1V0 fare25_ok
theorem doneSageT1V1 : Block 7 21 87 96 25 25 := removeSageT1V1 afterQ4425_ok
theorem doneSageT1V2 : Block 7 21 97 104 25 25 := removeSageT1V2 Gain.Second.Risk27.mint4526_ok
theorem doneSageT1V3 : Block 0 21 105 115 25 25 := removeSageT1V3 Gain.Second.Risk27.mint4826_ok
theorem doneSageT2V0 : Block 0 21 116 132 25 25 := removeSageT2V0 Gain.Second.Risk27.mint5326_ok
theorem doneSageT2V1 : Block 0 21 133 154 25 25 := removeSageT2V1 Gain.Second.Risk27.mint6026_ok
theorem doneSageT2V2 : Block 0 21 155 177 25 25 := removeSageT2V2 Gain.Second.Risk27.mint6926_ok
theorem doneSageT2V3 : Block 0 21 178 187 25 25 := removeSageT2V3 Gain.Second.Risk27.mint8026_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s b i j k : ℕ}

theorem exclude25 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) (hk : k = 25) : False := by
  have hf := early_frame hp he hg hn
  have hl := hf.left
  have hu := hf.right
  have hs : s ≤ 21 := by unfold EarlyBand at he;omega
  by_cases hx : i-j ≤ 104
  · by_cases ht : s ≤ 6
    · by_cases h3 : i-j ≤ 89
      · by_cases h4 : i-j ≤ 84
        · exact doneSageT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneSageT0V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases h3 : i-j ≤ 98
      · exact doneSageT0V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneSageT0V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 86
    · exact doneSageT1V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 96
    · exact doneSageT1V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneSageT1V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 132
  · by_cases h2 : i-j ≤ 115
    · exact doneSageT1V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneSageT2V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 154
  · exact doneSageT2V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 177
  · exact doneSageT2V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  exact doneSageT2V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le

theorem reduce25 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) : k < 25 := by
  have hu := reduce26 hp he hg hn
  exact lt_of_not_ge fun h => exclude25 hp he hg hn (by omega)

def Left25 (p : Parameters) : Prop :=
  ∀ (s : Fin 22) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 3),
    EarlyBand s b → Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_left25 (hp : p.σ=5) : Remaining p true ↔ Left25 p := by
  rw [remaining_iff_early hp]
  constructor
  · exact fun h s b i j k => h s b i j ⟨k.val,by omega⟩
  intro h s b i j k he hg hn
  have ht := reduce25 hp he hg hn
  exact h s b i j ⟨k.val,by omega⟩ he hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasAfterQ4324Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4324
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_830_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4324
end

/- V14NewAtlasAfterQ4324 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_831_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4324 : Quote := ⟨43,24,36,991512493961888384,231034883523668304,702,339,71,64230399056680034304⟩
theorem afterQ4324_ok : Good afterQ4324 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_831_use_entries (q:=afterQ4324) (h:=655) (by decide +kernel) Acc.AfterQ4324.trialOK_here Acc.AfterQ4324.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewAtlasEsc24 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneLimeT0V0 : Block 0 6 76 82 24 24 := removeLimeT0V0 fare24_ok
theorem doneLimeT0V1 : Block 0 6 83 86 24 24 := removeLimeT0V1 fare24_ok
theorem doneLimeT0V2 : Block 0 6 87 88 24 24 := removeLimeT0V2 fare24_ok
theorem doneLimeT0V3 : Block 0 6 89 91 24 24 := removeLimeT0V3 afterQ4324_ok
theorem doneLimeT1V0 : Block 0 6 92 97 24 24 := removeLimeT1V0 afterQ4424_ok
theorem doneLimeT1V1 : Block 0 6 98 104 24 24 := removeLimeT1V1 Gain.Second.Risk27.mint4726_ok
theorem doneLimeT1V2 : Block 7 21 76 83 24 24 := removeLimeT1V2 fare24_ok
theorem doneLimeT1V3 : Block 7 21 84 93 24 24 := removeLimeT1V3 afterQ4424_ok
theorem doneLimeT2V0 : Block 7 21 94 99 24 24 := removeLimeT2V0 afterQ4424_ok
theorem doneLimeT2V1 : Block 7 21 100 104 24 24 := removeLimeT2V1 Gain.Second.Risk27.mint4626_ok
theorem doneLimeT2V2 : Block 0 21 105 111 24 24 := removeLimeT2V2 Gain.Second.Risk27.mint4826_ok
theorem doneLimeT2V3 : Block 0 21 112 121 24 24 := removeLimeT2V3 Gain.Second.Risk27.mint5126_ok
theorem doneLimeT3V0 : Block 0 21 122 132 24 24 := removeLimeT3V0 Gain.Second.Risk27.mint5326_ok
theorem doneLimeT3V1 : Block 0 21 133 148 24 24 := removeLimeT3V1 Gain.Second.Risk27.mint6026_ok
theorem doneLimeT3V2 : Block 0 21 149 157 24 24 := removeLimeT3V2 Gain.Second.Risk27.mint6026_ok
theorem doneLimeT3V3 : Block 0 21 158 174 24 24 := removeLimeT3V3 Gain.Second.Risk27.mint6926_ok
theorem doneLimeT4V0 : Block 0 21 175 180 24 24 := removeLimeT4V0 Gain.Second.Risk27.mint6926_ok
theorem doneLimeT4V1 : Block 0 21 181 187 24 24 := removeLimeT4V1 Gain.Second.Risk27.mint8026_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s b i j k : ℕ}

theorem exclude24 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) (hk : k = 24) : False := by
  have hf := early_frame hp he hg hn
  have hl := hf.left
  have hu := hf.right
  have hs : s ≤ 21 := by unfold EarlyBand at he;omega
  by_cases hx : i-j ≤ 104
  · by_cases ht : s ≤ 6
    · by_cases h3 : i-j ≤ 88
      · by_cases h4 : i-j ≤ 82
        · exact doneLimeT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases h4 : i-j ≤ 86
        · exact doneLimeT0V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneLimeT0V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases h3 : i-j ≤ 91
      · exact doneLimeT0V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases h3 : i-j ≤ 97
      · exact doneLimeT1V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneLimeT1V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 93
    · by_cases h3 : i-j ≤ 83
      · exact doneLimeT1V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneLimeT1V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 99
    · exact doneLimeT2V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneLimeT2V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 148
  · by_cases h2 : i-j ≤ 121
    · by_cases h3 : i-j ≤ 111
      · exact doneLimeT2V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneLimeT2V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h2 : i-j ≤ 132
    · exact doneLimeT3V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneLimeT3V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 174
  · by_cases h2 : i-j ≤ 157
    · exact doneLimeT3V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneLimeT3V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases h1 : i-j ≤ 180
  · exact doneLimeT4V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  exact doneLimeT4V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le

theorem reduce24 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) : k < 24 := by
  have hu := reduce25 hp he hg hn
  exact lt_of_not_ge fun h => exclude24 hp he hg hn (by omega)

def Left24 (p : Parameters) : Prop :=
  ∀ (s : Fin 22) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 2),
    EarlyBand s b → Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_left24 (hp : p.σ=5) : Remaining p true ↔ Left24 p := by
  rw [remaining_iff_early hp]
  constructor
  · exact fun h s b i j k => h s b i j ⟨k.val,by omega⟩
  intro h s b i j k he hg hn
  have ht := reduce24 hp he hg hn
  exact h s b i j ⟨k.val,by omega⟩ he hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasEsc23 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneAshT0V0 : Block 0 4 76 79 23 23 := removeAshT0V0 fare24_ok
theorem doneAshT0V1 : Block 0 4 80 85 23 23 := removeAshT0V1 fare23_ok
theorem doneAshT0V2 : Block 0 4 86 88 23 23 := removeAshT0V2 fare23_ok
theorem doneAshT0V3 : Block 0 4 89 89 23 23 := removeAshT0V3 fare23_ok
theorem doneAshT1V0 : Block 0 4 90 90 23 23 := removeAshT1V0 fare23_ok
theorem doneAshT1V1 : Block 0 4 91 93 23 23 := removeAshT1V1 afterQ4423_ok afterQ4424_ok
theorem doneAshT1V2 : Block 0 4 94 95 23 23 := removeAshT1V2 afterQ4423_ok Gain.Second.Risk27.mint4523_ok
theorem doneAshT1V3 : Block 0 4 96 96 23 23 := removeAshT1V3 Gain.Second.Risk27.mint4523_ok Gain.Second.Risk27.mint4623_ok
theorem doneAshT2V0 : Block 0 4 97 97 23 23 := removeAshT2V0 Gain.Second.Risk27.mint4523_ok Gain.Second.Risk27.mint4623_ok
theorem doneAshT2V1 : Block 0 4 98 104 23 23 := removeAshT2V1 Gain.Second.Risk27.mint4723_ok
theorem doneAshT2V2 : Block 5 6 76 80 23 23 := removeAshT2V2 fare24_ok
theorem doneAshT2V3 : Block 5 6 81 90 23 23 := removeAshT2V3 afterQ4423_ok afterQ4424_ok
theorem doneAshT3V0 : Block 5 6 91 94 23 23 := removeAshT3V0 afterQ4423_ok afterQ4424_ok
theorem doneAshT3V1 : Block 5 6 95 99 23 23 := removeAshT3V1 Gain.Second.Risk27.mint4523_ok
theorem doneAshT3V2 : Block 5 6 100 104 23 23 := removeAshT3V2 Gain.Second.Risk27.mint4723_ok
theorem doneAshT3V3 : Block 7 21 76 81 23 23 := removeAshT3V3 fare24_ok
theorem doneAshT4V0 : Block 7 21 82 90 23 23 := removeAshT4V0 afterQ4423_ok afterQ4424_ok
theorem doneAshT4V1 : Block 7 21 91 94 23 23 := removeAshT4V1 afterQ4424_ok
theorem doneAshT4V2 : Block 7 21 95 96 23 23 := removeAshT4V2 afterQ4424_ok
theorem doneAshT4V3 : Block 7 21 99 102 23 23 := removeAshT4V3 Gain.Second.Risk27.mint4523_ok
theorem doneAshT5V0 : Block 7 21 103 104 23 23 := removeAshT5V0 Gain.Second.Risk27.mint4723_ok
theorem doneAshT5V1 : Block 0 21 105 108 23 23 := removeAshT5V1 Gain.Second.Risk27.mint4723_ok
theorem doneAshT5V2 : Block 0 21 109 114 23 23 := removeAshT5V2 Gain.Second.Risk27.mint4923_ok
theorem doneAshT5V3 : Block 0 21 115 121 23 23 := removeAshT5V3 Gain.Second.Risk27.mint5123_ok
theorem doneAshT6V0 : Block 0 21 122 130 23 23 := removeAshT6V0 Gain.Second.Risk27.mint5323_ok Gain.Second.Risk27.mint5423_ok
theorem doneAshT6V1 : Block 0 21 131 141 23 23 := removeAshT6V1 Gain.Second.Risk27.mint5623_ok
theorem doneAshT6V2 : Block 0 21 142 151 23 23 := removeAshT6V2 Gain.Second.Risk27.mint6023_ok
theorem doneAshT6V3 : Block 0 21 152 155 23 23 := removeAshT6V3 Gain.Second.Risk27.mint6023_ok
theorem doneAshT7V0 : Block 0 21 156 171 23 23 := removeAshT7V0 Gain.Second.Risk27.mint6923_ok
theorem doneAshT7V1 : Block 0 21 172 177 23 23 := removeAshT7V1 Gain.Second.Risk27.mint6923_ok
theorem doneAshT7V2 : Block 0 21 178 187 23 23 := removeAshT7V2 Gain.Second.Risk27.mint7823_ok Gain.Second.Risk27.mint8026_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneGreyT0V0 : Block 7 21 97 98 23 23 := removeGreyT0V0 Gain.Second.Risk27.mint4523_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s b i j k : ℕ}

theorem exclude23 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) (hk : k = 23) : False := by
  have hf := early_frame hp he hg hn
  have hl := hf.left
  have hu := hf.right
  have hs : s ≤ 21 := by unfold EarlyBand at he;omega
  by_cases h₁ : i-j ≤ 104
  · by_cases h₂ : s ≤ 4
    · by_cases s0 : i-j ≤ 90
      · by_cases s0a : i-j ≤ 85
        · by_cases s0aa : i-j ≤ 79
          · exact doneAshT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
          exact doneAshT0V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases s0ab : i-j ≤ 88
        · exact doneAshT0V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases s0abb : i-j ≤ 89
        · exact doneAshT0V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneAshT1V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0b : i-j ≤ 95
      · by_cases s0ba : i-j ≤ 93
        · exact doneAshT1V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneAshT1V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0bb : i-j ≤ 96
      · exact doneAshT1V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0bbb : i-j ≤ 97
      · exact doneAshT2V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneAshT2V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h₃ : s ≤ 6
    · by_cases s5 : i-j ≤ 90
      · by_cases s5a : i-j ≤ 80
        · exact doneAshT2V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneAshT2V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s5b : i-j ≤ 94
      · exact doneAshT3V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s5bb : i-j ≤ 99
      · exact doneAshT3V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneAshT3V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7 : i-j ≤ 94
    · by_cases s7a : i-j ≤ 81
      · exact doneAshT3V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s7ab : i-j ≤ 90
      · exact doneAshT4V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneAshT4V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7b : i-j ≤ 98
    · by_cases s7ba : i-j ≤ 96
      · exact doneAshT4V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneGreyT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7bb : i-j ≤ 102
    · exact doneAshT4V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneAshT5V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0 : i-j ≤ 141
  · by_cases s0a : i-j ≤ 114
    · by_cases s0aa : i-j ≤ 108
      · exact doneAshT5V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneAshT5V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s0ab : i-j ≤ 121
    · exact doneAshT5V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s0abb : i-j ≤ 130
    · exact doneAshT6V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneAshT6V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0b : i-j ≤ 155
  · by_cases s0ba : i-j ≤ 151
    · exact doneAshT6V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneAshT6V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0bb : i-j ≤ 171
  · exact doneAshT7V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0bbb : i-j ≤ 177
  · exact doneAshT7V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  exact doneAshT7V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le

theorem reduce23 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) : k < 23 := by
  have hu := reduce24 hp he hg hn
  exact lt_of_not_ge fun h => exclude23 hp he hg hn (by omega)
def Left23 (p : Parameters) : Prop :=
  ∀ (s : Fin 22) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 1),
    EarlyBand s b → Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_left23 (hp : p.σ=5) : Remaining p true ↔ Left23 p := by
  rw [remaining_iff_early hp]
  constructor
  · exact fun h s b i j k => h s b i j ⟨k.val,by omega⟩
  intro h s b i j k he hg hn
  have ht := reduce23 hp he hg hn
  exact h s b i j ⟨k.val,by omega⟩ he hg hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
