/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot018
public import WitsBenchmark.V14CP94Depot035
public import WitsBenchmark.V14CP94Depot037
public import WitsBenchmark.V14CP94Depot027_T
public import WitsBenchmark.V14CP94Depot020_T
public import WitsBenchmark.V14NewRapidHighCharge
public import WitsBenchmark.V14CP94Depot005
public import WitsBenchmark.V14CP94Depot030
public import WitsBenchmark.V14CP94Depot025_T
public import WitsBenchmark.V14CP94Depot024_T

@[expose] public section

/- V14NewAtlasTierResult -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain.Second.Risk27
set_option maxHeartbeats 70000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k b : ℕ} {r a q u m L β ξ c y v : ℝ}

namespace Tight.Short


private theorem p94_734_cutHilltop (hp : p.σ=5) (hs : 22 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 920 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 23 ≤ k) (hk : k ≤ 23) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 15500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 17825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h103 : i-j ≤ 103
  · exact tierHilltop0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierHilltop1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact tierHilltop2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierHilltop3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierHilltop4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutOcean (hp : p.σ=5) (hs : 22 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 920 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 24 ≤ k) (hk : k ≤ 24) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 15500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 17825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact tierOcean0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierOcean1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact tierOcean2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierOcean3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierOcean4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutMesa (hp : p.σ=5) (hs : 22 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 900 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 25 ≤ k) (hk : k ≤ 26) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 15500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 17825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact tierMesa0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierMesa1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact tierMesa2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierMesa3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierMesa4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutCoral (hp : p.σ=5) (hs : 14 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 940 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 23 ≤ k) (hk : k ≤ 23) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 13500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 15825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact tierCoral0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierCoral1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h152 : i-j ≤ 152
  · exact tierCoral2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierCoral3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h207 : i-j ≤ 207
  · exact tierCoral4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierCoral5 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutCove (hp : p.σ=5) (hs : 14 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 940 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 24 ≤ k) (hk : k ≤ 24) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 13500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 15825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h105 : i-j ≤ 105
  · exact tierCove0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierCove1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact tierCove2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierCove3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h199 : i-j ≤ 199
  · exact tierCove4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierCove5 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutPearl (hp : p.σ=5) (hs : 14 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 920 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 25 ≤ k) (hk : k ≤ 26) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 13500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 15825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact tierPearl0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact tierPearl1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact tierPearl2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact tierPearl3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact tierPearl4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutPlane (hp : p.σ=5) (hs : 22 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 920 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 22 ≤ k) (hk : k ≤ 22) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 15500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 17825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact Gain.Second.Rebate.tierPlane0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact Gain.Second.Rebate.tierPlane1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact Gain.Second.Rebate.tierPlane2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact Gain.Second.Rebate.tierPlane3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact Gain.Second.Rebate.tierPlane4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutRiver (hp : p.σ=5) (hs : 18 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 940 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 22 ≤ k) (hk : k ≤ 22) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 14500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 16825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h104 : i-j ≤ 104
  · exact Gain.Second.Rebate.tierRiver0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact Gain.Second.Rebate.tierRiver1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact Gain.Second.Rebate.tierRiver2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact Gain.Second.Rebate.tierRiver3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact Gain.Second.Rebate.tierRiver4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

private theorem p94_734_cutPeak (hp : p.σ=5) (hs : 14 ≤ s)
    (hl : j+76 ≤ i) (hj : 93 ≤ j) (he : i ≤ 2*j) (hx : i-j ≤ 208)
    (hM : 960 ≤ spanGap i j) (hR : Gain.Rapid.radius s j ≤ 21700)
    (hv : 22 ≤ k) (hk : k ≤ 22) (hn : Necessary p true s i j k m L β ξ c y v) :
    False := by
  have h₁ : j ≤ i := by omega
  have h₂ : i < j+225 := by omega
  have ha : 13500+25*(i-j) ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  have hb : 15825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius;omega
  by_cases h107 : i-j ≤ 107
  · exact Gain.Second.Rebate.tierPeak0 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h125 : i-j ≤ 125
  · exact Gain.Second.Rebate.tierPeak1 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h151 : i-j ≤ 151
  · exact Gain.Second.Rebate.tierPeak2 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  by_cases h191 : i-j ≤ 191
  · exact Gain.Second.Rebate.tierPeak3 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn
  exact Gain.Second.Rebate.tierPeak4 hp h₁ h₂ (by omega) (by omega) hM (by omega) hR
      (by omega) (by omega) hv hk hn

theorem outer_tier (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : Guard14.Tier s m) (hl : j+76 ≤ i) (hj : 93 ≤ j) (hk : k < 27)
    (hn : Necessary p true s i j k m L β ξ c y v) : k < 22 := by
  by_cases ht : 26 ≤ s
  · exact outer_26 hp hr ht hl hj hk hn
  by_contra! hv
  have hij : j ≤ i := by omega
  have hu : j ≤ 217 := by
    have he := hn.early (by omega)
    unfold node at he
    have hx : (j:ℝ) < 218 := by linarith only [he]
    have hy : j < 218 := by exact_mod_cast hx
    omega
  have he := Gain.Second.Risk27.offset_le hn.gate hij hv
  have hh : i-j ≤ 208 := by
    have hu' := Calc.Ray.length_limit hp hr hn
    unfold lengthMilli at hu'
    split_ifs at hu' <;> omega
  have hi : i < j+225 := by omega
  have hR : Gain.Rapid.radius s j ≤ 21700 := by unfold Gain.Rapid.radius;omega

  obtain ⟨hs1,hM,hm,hz,ht'⟩ := Guard14.angle14 hp hr hs (by omega) hl hj hk hn
  by_cases hb : 22 ≤ s
  · by_cases h : k ≤ 22
    · exact p94_734_cutPlane hp hb hl hj he hh (hm (by omega)) hR hv h hn
    by_cases hh' : k ≤ 23
    · exact p94_734_cutHilltop hp hb hl hj he hh (hm (by omega)) hR (by omega) hh' hn
    by_cases hh'' : k ≤ 24
    · exact p94_734_cutOcean hp hb hl hj he hh (hm hh'') hR (by omega) hh'' hn
    exact p94_734_cutMesa hp hb hl hj he hh hM hR (by omega) (by omega) hn
  obtain ⟨hl',hm'⟩ := hz (by omega)
  by_cases h : k ≤ 22
  · by_cases h₁ : 18 ≤ s
    · exact p94_734_cutRiver hp h₁ hl hj he hh (hm' (by omega)) hR hv h hn
    exact p94_734_cutPeak hp hs1 hl hj he hh (ht' (by omega) h) hR hv h hn
  by_cases hh' : k ≤ 23
  · exact p94_734_cutCoral hp hs1 hl hj he hh (hm' (by omega)) hR (by omega) hh' hn
  by_cases hh'' : k ≤ 24
  · exact p94_734_cutCove hp hs1 hl hj he hh (hm' hh'') hR (by omega) hh'' hn
  exact p94_734_cutPearl hp hs1 hl hj he hh hl' hR (by omega) (by omega) hn

end Tight.Short

namespace Screen
def EarlyBand (s b : ℕ) : Prop :=
  (b = 5 ∧ s < 22) ∨ (b = 7 ∧ s < 18) ∨ (b = 10 ∧ s < 14)

theorem early_band (hp : p.σ=5) (hg : Key true s b i j k) (hn : check p true s b i j k) :
    EarlyBand s b := by
  have hs := narrow hp hg hn
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  obtain ⟨_,hj,hl,_,hk⟩ := firstOK_true hg
  have h : ¬ Tight.Guard14.Tier s ((width b:ℝ)/40) :=
    fun hw => not_lt.mpr (above hp hg hn) (Tight.Short.outer_tier hp (pack hg.2.1) hw hl hj hk hh)
  have hb := hg.2.1
  simp only [bands,if_pos (show s < 40 by omega),List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl <;> norm_num [Tight.Guard14.Tier,width,EarlyBand] at h ⊢ <;> omega

def Early (p : Parameters) : Prop :=
  ∀ (s : Fin 22) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 5),
    EarlyBand s b → Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_early (hp : p.σ=5) : Remaining p true ↔ Early p := by
  rw [remaining_iff_initial hp]
  constructor
  · exact fun h s b i j k _ => h ⟨s.val,by omega⟩ b i j k
  intro h s b i j k hg hn
  have hb := early_band hp hg hn
  have hs : s.val < 22 := by unfold EarlyBand at hb;omega
  exact h ⟨s.val,hs⟩ b i j k hb hg hn

end Screen
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidHighNextDebit -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {s j t : ℕ} {m L β ξ c y : ℝ}


theorem full_bill (hp : p.σ=5) (hs : 40 ≤ s) (hc : RowCode s m L β ξ c)
    (ht : Check s t j) (hy : 0.04*(pt t)^2 ≤ y) :
    bill p (centerLo s) (centerHi s) (node j) (node j+0.025) L ξ c <
      coneMean p (centerLo s+node j) y := by
  have hv : b0 (pt (start s+250)) (pt (trialQ j)) 0=pt (trialV s j 0) := by
    unfold b0 pt start trialQ trialV
    rw [Nat.sub_zero]
    push_cast
    ring
  have hq : pt (trialQ j) = node j + 0.025 := by
    unfold pt trialQ node
    push_cast
    ring
  have h := strong_bill hp ht hv (by norm_num : (0.46:ℝ) ∈ Icc (0:ℝ) 0.46)
  rw [pt_length,pt_high,pt_start,hq,add_sub_cancel_right] at h
  have hx := h.trans_le (floor_cost hp le_rfl (by unfold pt; positivity) hy)
  cases hc <;> first | omega | exact hx

theorem full_early_upper (hp : p.σ=5) (hs : 40 ≤ s) (hc : RowCode s m L β ξ c)
    (ht : Early s j) (hy : 0.04*(pt 7100)^2 ≤ y) :
    bill p (centerLo s) (centerHi s) (node j) (node j+0.025) L ξ c <
      coneMean p (centerLo s+node j) y := by
  have hv : b0 (pt (start s+250)) (pt (trialQ j)) 0=pt (trialV s j 0) := by
    unfold b0 pt start trialQ trialV
    rw [Nat.sub_zero]
    push_cast
    ring
  have hq : pt (trialQ j) = node j + 0.025 := by
    unfold pt trialQ node
    push_cast
    ring
  have h := basic_bill hp ht hv
  rw [pt_length,pt_high,pt_start,hq,add_sub_cancel_right] at h
  have hx := h.trans_le (floor_cost hp le_rfl (by unfold pt; positivity) hy)
  cases hc <;> first | omega | exact hx

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Calc.Ray.Late
set_option maxHeartbeats 15000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k l u h B z t d g : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

theorem exclude_all_late_early (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (ht : Calc.Ray.Late.Early s j) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (he : Enough 7100 z B l u h d g) (hn : Necessary p next s i j k m L β ξ c y w) :
    False := by
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  let v := 0.04*(Calc.pt 7100)^2
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  rcases le_total v (minPrice i j k) with hv|hv
  · have hd := (full_early_upper hp (by omega) hc ht hv).trans_le hy
    linarith only [hd,hn.trial,hn.nonneg]
  have hB : 0 < B := he.1
  have hd := (hn.pressure _ (B:ℝ) _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
    (by positivity)).2
  have ha := allowance hl hi hu hj hw hz he hn
  have hx := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) hv
  have hf := full_early_upper hp (by omega) hc ht (le_refl v)
  change v + _ ≤ _ at ha
  linarith only [hf,hx,ha,hn.trial,hy,hd]

theorem exclude_all_late (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (ht : Check s t j) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (he : Enough t z B l u h d g) (hn : Necessary p next s i j k m L β ξ c y w) :
    False := by
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  let v := 0.04*(Calc.pt t)^2
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  rcases le_total v (minPrice i j k) with hv|hv
  · have hd := (full_bill hp (by omega) hc ht hv).trans_le hy
    linarith only [hd,hn.trial,hn.nonneg]
  have hB : 0 < B := he.1
  have hd := (hn.pressure _ (B:ℝ) _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
    (by positivity)).2
  have ha := allowance hl hi hu hj hw hz he hn
  have hx := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) hv
  have hf := full_bill hp (by omega) hc ht (le_refl v)
  change v + _ ≤ _ at ha
  linarith only [hf,hx,ha,hn.trial,hy,hd]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- V14NewRapidHighNextStrip81 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Strip81 (s : Nat) := Range (Early s) 101 123

private theorem p94_736_line80_101 : Range (Early 80) 101 107 := fromFin (by decide +kernel)
private theorem p94_736_line80_107 : Range (Early 80) 107 113 := fromFin (by decide +kernel)
private theorem p94_736_line80_113 : Range (Early 80) 113 119 := fromFin (by decide +kernel)
private theorem p94_736_line80_119 : Range (Early 80) 119 123 := fromFin (by decide +kernel)
private theorem p94_736_pass80 : Strip81 80 := (appendRange (appendRange p94_736_line80_101 p94_736_line80_107) (appendRange p94_736_line80_113 p94_736_line80_119))

private theorem p94_736_line81_101 : Range (Early 81) 101 107 := fromFin (by decide +kernel)
private theorem p94_736_line81_107 : Range (Early 81) 107 113 := fromFin (by decide +kernel)
private theorem p94_736_line81_113 : Range (Early 81) 113 119 := fromFin (by decide +kernel)
private theorem p94_736_line81_119 : Range (Early 81) 119 123 := fromFin (by decide +kernel)
private theorem p94_736_pass81 : Strip81 81 := (appendRange (appendRange p94_736_line81_101 p94_736_line81_107) (appendRange p94_736_line81_113 p94_736_line81_119))

private theorem p94_736_line82_101 : Range (Early 82) 101 107 := fromFin (by decide +kernel)
private theorem p94_736_line82_107 : Range (Early 82) 107 113 := fromFin (by decide +kernel)
private theorem p94_736_line82_113 : Range (Early 82) 113 119 := fromFin (by decide +kernel)
private theorem p94_736_line82_119 : Range (Early 82) 119 123 := fromFin (by decide +kernel)
private theorem p94_736_pass82 : Strip81 82 := (appendRange (appendRange p94_736_line82_101 p94_736_line82_107) (appendRange p94_736_line82_113 p94_736_line82_119))

private theorem p94_736_line83_101 : Range (Early 83) 101 107 := fromFin (by decide +kernel)
private theorem p94_736_line83_107 : Range (Early 83) 107 113 := fromFin (by decide +kernel)
private theorem p94_736_line83_113 : Range (Early 83) 113 119 := fromFin (by decide +kernel)
private theorem p94_736_line83_119 : Range (Early 83) 119 123 := fromFin (by decide +kernel)
private theorem p94_736_pass83 : Strip81 83 := (appendRange (appendRange p94_736_line83_101 p94_736_line83_107) (appendRange p94_736_line83_113 p94_736_line83_119))

private theorem p94_736_line84_101 : Range (Early 84) 101 107 := fromFin (by decide +kernel)
private theorem p94_736_line84_107 : Range (Early 84) 107 113 := fromFin (by decide +kernel)
private theorem p94_736_line84_113 : Range (Early 84) 113 119 := fromFin (by decide +kernel)
private theorem p94_736_line84_119 : Range (Early 84) 119 123 := fromFin (by decide +kernel)
private theorem p94_736_pass84 : Strip81 84 := (appendRange (appendRange p94_736_line84_101 p94_736_line84_107) (appendRange p94_736_line84_113 p94_736_line84_119))

private theorem p94_736_line85_101 : Range (Early 85) 101 107 := fromFin (by decide +kernel)
private theorem p94_736_line85_107 : Range (Early 85) 107 113 := fromFin (by decide +kernel)
private theorem p94_736_line85_113 : Range (Early 85) 113 119 := fromFin (by decide +kernel)
private theorem p94_736_line85_119 : Range (Early 85) 119 123 := fromFin (by decide +kernel)
private theorem p94_736_pass85 : Strip81 85 := (appendRange (appendRange p94_736_line85_101 p94_736_line85_107) (appendRange p94_736_line85_113 p94_736_line85_119))

private theorem p94_736_line86_101 : Range (Early 86) 101 107 := fromFin (by decide +kernel)
private theorem p94_736_line86_107 : Range (Early 86) 107 113 := fromFin (by decide +kernel)
private theorem p94_736_line86_113 : Range (Early 86) 113 119 := fromFin (by decide +kernel)
private theorem p94_736_line86_119 : Range (Early 86) 119 123 := fromFin (by decide +kernel)
private theorem p94_736_pass86 : Strip81 86 := (appendRange (appendRange p94_736_line86_101 p94_736_line86_107) (appendRange p94_736_line86_113 p94_736_line86_119))

theorem certStrip81 : Range Strip81 80 87 := by
  intro s hs hu
  by_cases h80 : s=80
  · subst s; exact p94_736_pass80
  by_cases h81 : s=81
  · subst s; exact p94_736_pass81
  by_cases h82 : s=82
  · subst s; exact p94_736_pass82
  by_cases h83 : s=83
  · subst s; exact p94_736_pass83
  by_cases h84 : s=84
  · subst s; exact p94_736_pass84
  by_cases h85 : s=85
  · subst s; exact p94_736_pass85
  have h : s=86 := by omega
  subst s; exact p94_736_pass86

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighNextStrip82 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Strip82 (s : Nat) := Range (Check s 7000) 123 173

private theorem p94_737_line80_123 : Range (Check 80 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_737_line80_129 : Range (Check 80 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_737_line80_135 : Range (Check 80 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_737_line80_141 : Range (Check 80 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_737_line80_147 : Range (Check 80 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_737_line80_153 : Range (Check 80 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_737_line80_159 : Range (Check 80 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_737_line80_165 : Range (Check 80 7000) 165 171 := fromFin (by decide +kernel)
private theorem p94_737_line80_171 : Range (Check 80 7000) 171 173 := fromFin (by decide +kernel)
private theorem p94_737_pass80 : Strip82 80 := (appendRange (appendRange (appendRange p94_737_line80_123 p94_737_line80_129) (appendRange p94_737_line80_135 p94_737_line80_141)) (appendRange (appendRange p94_737_line80_147 p94_737_line80_153) (appendRange p94_737_line80_159 (appendRange p94_737_line80_165 p94_737_line80_171))))

private theorem p94_737_line81_123 : Range (Check 81 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_737_line81_129 : Range (Check 81 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_737_line81_135 : Range (Check 81 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_737_line81_141 : Range (Check 81 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_737_line81_147 : Range (Check 81 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_737_line81_153 : Range (Check 81 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_737_line81_159 : Range (Check 81 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_737_line81_165 : Range (Check 81 7000) 165 171 := fromFin (by decide +kernel)
private theorem p94_737_line81_171 : Range (Check 81 7000) 171 173 := fromFin (by decide +kernel)
private theorem p94_737_pass81 : Strip82 81 := (appendRange (appendRange (appendRange p94_737_line81_123 p94_737_line81_129) (appendRange p94_737_line81_135 p94_737_line81_141)) (appendRange (appendRange p94_737_line81_147 p94_737_line81_153) (appendRange p94_737_line81_159 (appendRange p94_737_line81_165 p94_737_line81_171))))

private theorem p94_737_line82_123 : Range (Check 82 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_737_line82_129 : Range (Check 82 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_737_line82_135 : Range (Check 82 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_737_line82_141 : Range (Check 82 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_737_line82_147 : Range (Check 82 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_737_line82_153 : Range (Check 82 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_737_line82_159 : Range (Check 82 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_737_line82_165 : Range (Check 82 7000) 165 171 := fromFin (by decide +kernel)
private theorem p94_737_line82_171 : Range (Check 82 7000) 171 173 := fromFin (by decide +kernel)
private theorem p94_737_pass82 : Strip82 82 := (appendRange (appendRange (appendRange p94_737_line82_123 p94_737_line82_129) (appendRange p94_737_line82_135 p94_737_line82_141)) (appendRange (appendRange p94_737_line82_147 p94_737_line82_153) (appendRange p94_737_line82_159 (appendRange p94_737_line82_165 p94_737_line82_171))))

private theorem p94_737_line83_123 : Range (Check 83 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_737_line83_129 : Range (Check 83 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_737_line83_135 : Range (Check 83 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_737_line83_141 : Range (Check 83 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_737_line83_147 : Range (Check 83 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_737_line83_153 : Range (Check 83 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_737_line83_159 : Range (Check 83 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_737_line83_165 : Range (Check 83 7000) 165 171 := fromFin (by decide +kernel)
private theorem p94_737_line83_171 : Range (Check 83 7000) 171 173 := fromFin (by decide +kernel)
private theorem p94_737_pass83 : Strip82 83 := (appendRange (appendRange (appendRange p94_737_line83_123 p94_737_line83_129) (appendRange p94_737_line83_135 p94_737_line83_141)) (appendRange (appendRange p94_737_line83_147 p94_737_line83_153) (appendRange p94_737_line83_159 (appendRange p94_737_line83_165 p94_737_line83_171))))

private theorem p94_737_line84_123 : Range (Check 84 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_737_line84_129 : Range (Check 84 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_737_line84_135 : Range (Check 84 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_737_line84_141 : Range (Check 84 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_737_line84_147 : Range (Check 84 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_737_line84_153 : Range (Check 84 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_737_line84_159 : Range (Check 84 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_737_line84_165 : Range (Check 84 7000) 165 171 := fromFin (by decide +kernel)
private theorem p94_737_line84_171 : Range (Check 84 7000) 171 173 := fromFin (by decide +kernel)
private theorem p94_737_pass84 : Strip82 84 := (appendRange (appendRange (appendRange p94_737_line84_123 p94_737_line84_129) (appendRange p94_737_line84_135 p94_737_line84_141)) (appendRange (appendRange p94_737_line84_147 p94_737_line84_153) (appendRange p94_737_line84_159 (appendRange p94_737_line84_165 p94_737_line84_171))))

private theorem p94_737_line85_123 : Range (Check 85 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_737_line85_129 : Range (Check 85 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_737_line85_135 : Range (Check 85 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_737_line85_141 : Range (Check 85 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_737_line85_147 : Range (Check 85 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_737_line85_153 : Range (Check 85 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_737_line85_159 : Range (Check 85 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_737_line85_165 : Range (Check 85 7000) 165 171 := fromFin (by decide +kernel)
private theorem p94_737_line85_171 : Range (Check 85 7000) 171 173 := fromFin (by decide +kernel)
private theorem p94_737_pass85 : Strip82 85 := (appendRange (appendRange (appendRange p94_737_line85_123 p94_737_line85_129) (appendRange p94_737_line85_135 p94_737_line85_141)) (appendRange (appendRange p94_737_line85_147 p94_737_line85_153) (appendRange p94_737_line85_159 (appendRange p94_737_line85_165 p94_737_line85_171))))

private theorem p94_737_line86_123 : Range (Check 86 7000) 123 129 := fromFin (by decide +kernel)
private theorem p94_737_line86_129 : Range (Check 86 7000) 129 135 := fromFin (by decide +kernel)
private theorem p94_737_line86_135 : Range (Check 86 7000) 135 141 := fromFin (by decide +kernel)
private theorem p94_737_line86_141 : Range (Check 86 7000) 141 147 := fromFin (by decide +kernel)
private theorem p94_737_line86_147 : Range (Check 86 7000) 147 153 := fromFin (by decide +kernel)
private theorem p94_737_line86_153 : Range (Check 86 7000) 153 159 := fromFin (by decide +kernel)
private theorem p94_737_line86_159 : Range (Check 86 7000) 159 165 := fromFin (by decide +kernel)
private theorem p94_737_line86_165 : Range (Check 86 7000) 165 171 := fromFin (by decide +kernel)
private theorem p94_737_line86_171 : Range (Check 86 7000) 171 173 := fromFin (by decide +kernel)
private theorem p94_737_pass86 : Strip82 86 := (appendRange (appendRange (appendRange p94_737_line86_123 p94_737_line86_129) (appendRange p94_737_line86_135 p94_737_line86_141)) (appendRange (appendRange p94_737_line86_147 p94_737_line86_153) (appendRange p94_737_line86_159 (appendRange p94_737_line86_165 p94_737_line86_171))))

theorem certStrip82 : Range Strip82 80 87 := by
  intro s hs hu
  by_cases h80 : s=80
  · subst s; exact p94_737_pass80
  by_cases h81 : s=81
  · subst s; exact p94_737_pass81
  by_cases h82 : s=82
  · subst s; exact p94_737_pass82
  by_cases h83 : s=83
  · subst s; exact p94_737_pass83
  by_cases h84 : s=84
  · subst s; exact p94_737_pass84
  by_cases h85 : s=85
  · subst s; exact p94_737_pass85
  have h : s=86 := by omega
  subst s; exact p94_737_pass86

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighNextStrip80 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Strip80 (s : Nat) := Range (Check s 5300) 173 204

private theorem p94_738_line80_173 : Range (Check 80 5300) 173 179 := fromFin (by decide +kernel)
private theorem p94_738_line80_179 : Range (Check 80 5300) 179 185 := fromFin (by decide +kernel)
private theorem p94_738_line80_185 : Range (Check 80 5300) 185 191 := fromFin (by decide +kernel)
private theorem p94_738_line80_191 : Range (Check 80 5300) 191 197 := fromFin (by decide +kernel)
private theorem p94_738_line80_197 : Range (Check 80 5300) 197 203 := fromFin (by decide +kernel)
private theorem p94_738_line80_203 : Range (Check 80 5300) 203 204 := fromFin (by decide +kernel)
private theorem p94_738_pass80 : Strip80 80 := (appendRange (appendRange p94_738_line80_173 (appendRange p94_738_line80_179 p94_738_line80_185)) (appendRange p94_738_line80_191 (appendRange p94_738_line80_197 p94_738_line80_203)))

private theorem p94_738_line81_173 : Range (Check 81 5300) 173 179 := fromFin (by decide +kernel)
private theorem p94_738_line81_179 : Range (Check 81 5300) 179 185 := fromFin (by decide +kernel)
private theorem p94_738_line81_185 : Range (Check 81 5300) 185 191 := fromFin (by decide +kernel)
private theorem p94_738_line81_191 : Range (Check 81 5300) 191 197 := fromFin (by decide +kernel)
private theorem p94_738_line81_197 : Range (Check 81 5300) 197 203 := fromFin (by decide +kernel)
private theorem p94_738_line81_203 : Range (Check 81 5300) 203 204 := fromFin (by decide +kernel)
private theorem p94_738_pass81 : Strip80 81 := (appendRange (appendRange p94_738_line81_173 (appendRange p94_738_line81_179 p94_738_line81_185)) (appendRange p94_738_line81_191 (appendRange p94_738_line81_197 p94_738_line81_203)))

private theorem p94_738_line82_173 : Range (Check 82 5300) 173 179 := fromFin (by decide +kernel)
private theorem p94_738_line82_179 : Range (Check 82 5300) 179 185 := fromFin (by decide +kernel)
private theorem p94_738_line82_185 : Range (Check 82 5300) 185 191 := fromFin (by decide +kernel)
private theorem p94_738_line82_191 : Range (Check 82 5300) 191 197 := fromFin (by decide +kernel)
private theorem p94_738_line82_197 : Range (Check 82 5300) 197 203 := fromFin (by decide +kernel)
private theorem p94_738_line82_203 : Range (Check 82 5300) 203 204 := fromFin (by decide +kernel)
private theorem p94_738_pass82 : Strip80 82 := (appendRange (appendRange p94_738_line82_173 (appendRange p94_738_line82_179 p94_738_line82_185)) (appendRange p94_738_line82_191 (appendRange p94_738_line82_197 p94_738_line82_203)))

private theorem p94_738_line83_173 : Range (Check 83 5300) 173 179 := fromFin (by decide +kernel)
private theorem p94_738_line83_179 : Range (Check 83 5300) 179 185 := fromFin (by decide +kernel)
private theorem p94_738_line83_185 : Range (Check 83 5300) 185 191 := fromFin (by decide +kernel)
private theorem p94_738_line83_191 : Range (Check 83 5300) 191 197 := fromFin (by decide +kernel)
private theorem p94_738_line83_197 : Range (Check 83 5300) 197 203 := fromFin (by decide +kernel)
private theorem p94_738_line83_203 : Range (Check 83 5300) 203 204 := fromFin (by decide +kernel)
private theorem p94_738_pass83 : Strip80 83 := (appendRange (appendRange p94_738_line83_173 (appendRange p94_738_line83_179 p94_738_line83_185)) (appendRange p94_738_line83_191 (appendRange p94_738_line83_197 p94_738_line83_203)))

private theorem p94_738_line84_173 : Range (Check 84 5300) 173 179 := fromFin (by decide +kernel)
private theorem p94_738_line84_179 : Range (Check 84 5300) 179 185 := fromFin (by decide +kernel)
private theorem p94_738_line84_185 : Range (Check 84 5300) 185 191 := fromFin (by decide +kernel)
private theorem p94_738_line84_191 : Range (Check 84 5300) 191 197 := fromFin (by decide +kernel)
private theorem p94_738_line84_197 : Range (Check 84 5300) 197 203 := fromFin (by decide +kernel)
private theorem p94_738_line84_203 : Range (Check 84 5300) 203 204 := fromFin (by decide +kernel)
private theorem p94_738_pass84 : Strip80 84 := (appendRange (appendRange p94_738_line84_173 (appendRange p94_738_line84_179 p94_738_line84_185)) (appendRange p94_738_line84_191 (appendRange p94_738_line84_197 p94_738_line84_203)))

private theorem p94_738_line85_173 : Range (Check 85 5300) 173 179 := fromFin (by decide +kernel)
private theorem p94_738_line85_179 : Range (Check 85 5300) 179 185 := fromFin (by decide +kernel)
private theorem p94_738_line85_185 : Range (Check 85 5300) 185 191 := fromFin (by decide +kernel)
private theorem p94_738_line85_191 : Range (Check 85 5300) 191 197 := fromFin (by decide +kernel)
private theorem p94_738_line85_197 : Range (Check 85 5300) 197 203 := fromFin (by decide +kernel)
private theorem p94_738_line85_203 : Range (Check 85 5300) 203 204 := fromFin (by decide +kernel)
private theorem p94_738_pass85 : Strip80 85 := (appendRange (appendRange p94_738_line85_173 (appendRange p94_738_line85_179 p94_738_line85_185)) (appendRange p94_738_line85_191 (appendRange p94_738_line85_197 p94_738_line85_203)))

private theorem p94_738_line86_173 : Range (Check 86 5300) 173 179 := fromFin (by decide +kernel)
private theorem p94_738_line86_179 : Range (Check 86 5300) 179 185 := fromFin (by decide +kernel)
private theorem p94_738_line86_185 : Range (Check 86 5300) 185 191 := fromFin (by decide +kernel)
private theorem p94_738_line86_191 : Range (Check 86 5300) 191 197 := fromFin (by decide +kernel)
private theorem p94_738_line86_197 : Range (Check 86 5300) 197 203 := fromFin (by decide +kernel)
private theorem p94_738_line86_203 : Range (Check 86 5300) 203 204 := fromFin (by decide +kernel)
private theorem p94_738_pass86 : Strip80 86 := (appendRange (appendRange p94_738_line86_173 (appendRange p94_738_line86_179 p94_738_line86_185)) (appendRange p94_738_line86_191 (appendRange p94_738_line86_197 p94_738_line86_203)))

theorem certStrip80 : Range Strip80 80 87 := by
  intro s hs hu
  by_cases h80 : s=80
  · subst s; exact p94_738_pass80
  by_cases h81 : s=81
  · subst s; exact p94_738_pass81
  by_cases h82 : s=82
  · subst s; exact p94_738_pass82
  by_cases h83 : s=83
  · subst s; exact p94_738_pass83
  by_cases h84 : s=84
  · subst s; exact p94_738_pass84
  by_cases h85 : s=85
  · subst s; exact p94_738_pass85
  have h : s=86 := by omega
  subst s; exact p94_738_pass86

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighNextDuty -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_739_duty101 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 101 ≤ j) (hh : j ≤ 122)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+5 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := certStrip81 s hs hu j (by omega) (by omega)
  exact Toll.exclude_all_late_early (z:=61) (l:=101) (u:=126) (B:=4) (d:=20) (g:=382)
    hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem duty_start (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 101 ≤ j) (hh : j ≤ 122)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+5 ≤ i := by
  exact p94_739_duty101 hp hc hs hu (by omega) hh hn

private theorem p94_739_duty123 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 123 ≤ j) (hh : j ≤ 172)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=67) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  have hb := certStrip82 s hs hu j (by omega) (by omega)
  by_cases h111 : i ≤ 111
  · exact Toll.exclude_all_late (z:=69) (l:=101) (u:=111) (B:=8) (d:=70) (g:=332)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h137 : i ≤ 137
  · exact Toll.exclude_all_late (z:=69) (l:=112) (u:=137) (B:=4) (d:=59) (g:=387)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h166 : i ≤ 166
  · exact Toll.exclude_all_late (z:=69) (l:=138) (u:=166) (B:=2) (d:=33) (g:=517)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=69) (l:=167) (u:=181) (B:=1) (d:=4) (g:=662)
    hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem duty_central (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 123 ≤ j) (hh : j ≤ 172)
    (hn : Necessary p false s i j k m L β ξ c y w) : j+10 ≤ i := by
  exact p94_739_duty123 hp hc hs hu (by omega) hh hn

private theorem p94_739_duty173 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 173 ≤ j) (hh : j ≤ 189)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=84) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := certStrip80 s hs hu j (by omega) (by omega)
  by_cases h150 : i ≤ 150
  · exact Toll.exclude_all_late (z:=86) (l:=101) (u:=150) (B:=1) (d:=87) (g:=315)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h206 : i ≤ 206
  · exact Toll.exclude_all_late (z:=86) (l:=151) (u:=206) (B:=1) (d:=37) (g:=565)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h229 : i ≤ 229
  · exact Toll.exclude_all_late (z:=86) (l:=207) (u:=229) (B:=1) (d:=0) (g:=826)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h235 : i ≤ 235
  · exact Toll.exclude_all_late (z:=86) (l:=230) (u:=235) (B:=1) (d:=0) (g:=918)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h236 : i ≤ 236
  · exact Toll.exclude_all_late (z:=86) (l:=236) (u:=236) (B:=1) (d:=0) (g:=942)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=86) (l:=237) (u:=237) (B:=1) (d:=0) (g:=946)
    hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

private theorem p94_739_duty190 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 190 ≤ j) (hh : j ≤ 203)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_contra! hx
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=90) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  unfold spanGap at hx
  have hb := certStrip80 s hs hu j (by omega) (by omega)
  by_cases h154 : i ≤ 154
  · exact Toll.exclude_all_late (z:=92) (l:=101) (u:=154) (B:=1) (d:=101) (g:=301)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h213 : i ≤ 213
  · exact Toll.exclude_all_late (z:=92) (l:=155) (u:=213) (B:=1) (d:=47) (g:=571)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h236 : i ≤ 236
  · exact Toll.exclude_all_late (z:=92) (l:=214) (u:=236) (B:=1) (d:=0) (g:=854)
      hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact Toll.exclude_all_late (z:=92) (l:=237) (u:=240) (B:=1) (d:=0) (g:=946)
    hp hc (by omega) hb hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem duty_outer (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hj : 173 ≤ j) (hh : j ≤ 203)
    (hn : Necessary p false s i j k m L β ξ c y w) : 1000 ≤ spanGap i j := by
  by_cases h189 : j ≤ 189
  · exact p94_739_duty173 hp hc hs hu (by omega) h189 hn
  exact p94_739_duty190 hp hc hs hu (by omega) hh hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextFine -/
section
/-! A rectangular version of the sharp pressure estimate, retaining the row weight. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 400000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u a h b t K : ℕ} {m L β ξ c y v : ℝ} {next : Bool}


def ratio (z l u t : ℕ) := adjusted (l-57) (Sharp.share z (u-10) t) t
def piece (z l u t : ℕ) :=
  let r := ratio z l u t
  3989*ar ((t+1)^2)*r*r/(1000000*unit^2)
def score (z l u : ℕ) := block (fun v => piece z l u (80+v)) (Aligned.count l)
def budget (z l u b h : ℕ) := (spanGap l h)^2*score z (l+b) (u+b)/(400*unit)

private theorem p94_740_transfer (hm : 0 < Sharp.trialM z) (hi : i ≤ u)
    (ht : 1.275-baseP i β ≤ edge t) :
    baseOdds (Sharp.trialM z) (baseP u β+0.05) (edge t) ≤
      baseOdds (Sharp.trialM z) (baseP i β+0.05) (edge t) := by
  have hd : baseP i β+0.05 ≤ baseP u β+0.05 := by
    have hv : (i:ℝ) ≤ u := by exact_mod_cast hi
    unfold baseP node
    linarith only [hv]
  have he : 0 ≤ edge t + (baseP i β+0.05) := by linarith only [ht]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hm.le
  linarith only [mul_nonneg (sub_nonneg.mpr hd) he,
    sq_nonneg ((baseP u β+0.05)-(baseP i β+0.05))]

theorem start_point (hl : 101 ≤ l) (hi : l ≤ i) (hw : β=(b:ℝ)/40) :
    1.275-baseP i β ≤ edge (80+Aligned.count (l+b)) := by
  apply le_trans _ (Aligned.usable hl hw)
  have hv : (l:ℝ) ≤ i := by exact_mod_cast hi
  unfold baseP node
  linarith only [hv]

theorem single (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hw : β=(b:ℝ)/40) (hz : 0 < z) (ht : 0 < t)
    (he : 1.275-baseP i β ≤ edge t) :
    val (piece z (l+b) (u+b) t) ≤
      rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) t / 100 := by
  have hg : ((l+b-57:ℕ):ℝ)/40 ≤ pressGap i β := by
    rw [Nat.cast_sub (by omega)]
    unfold pressGap baseP node
    push_cast
    have h₀ : (l:ℝ) ≤ i := by exact_mod_cast hi
    linarith only [hw,h₀]
  have hs := Sharp.share_lower ((Aligned.matched (t:=t) (show 101 ≤ u by omega) hw hz).trans
    (p94_740_transfer (Sharp.trialM_pos hz) hu he))
  have h := relative (by omega : 0 < l+b-57) ht hg hs
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * ratio z (l+b) (u+b) t * ratio z (l+b) (u+b) t) (1000000*unit^2)
  push_cast at he
  apply le_trans (scalar_bound unit_pos he)
  have hy : |-edge (t+1)| ≤ tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  exact mul_le_mul (bell_floor hy) (pow_le_pow_left₀ (val_nonneg _) h 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..)

private theorem p94_740_sum_le (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]


theorem price (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (score z (l+b) (u+b)) ≤ debitRows (Sharp.trialM z) β i (Aligned.count (l+b)) := by
  apply p94_740_sum_le (Aligned.count (l+b)) (fun v => piece z (l+b) (u+b) (80+v))
    (fun t => rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) (80+t)/100)
  intro t ht
  exact single hl hi hu hw hz (by omega) ((start_point hl hi hw).trans (edge_order _ _ (by omega)))

theorem budget_le (hl : l ≤ i) (hj : j ≤ h) (hi : 101 ≤ i) (hr : j ≤ 229) :
    floorV (budget z l u b h) ≤ (gapFloor i j)^2 * val (score z (l+b) (u+b)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((spanGap l h)^2 * score z (l+b) (u+b)) (400*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have h₀ : (spanGap l h:ℝ)/200 ≤ (spanGap i j:ℝ)/200 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by unfold spanGap;omega)) (by norm_num)
  have hn := pow_le_pow_left₀ (by positivity) (h₀.trans (span_lower hi hr)) 2
  unfold floorV budget val
  rw [←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hh,mul_le_mul_of_nonneg_right hn
    (Nat.cast_nonneg (α:=ℝ) (score z (l+b) (u+b)))]

theorem discard (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u)
    (hw : β=(b:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hj : j ≤ h) (he : K ≤ budget z l u b h) (hk : k < K)
    (hn : Pressure p s i j k m β) : False := by
  have hg := (budget_le (z:=z) (b:=b) (u:=u) hi hj hn.start hn.stop).trans
    (mul_le_mul_of_nonneg_left (price hl hi hu hw hz) (sq_nonneg _))
  have hx := hn.bound _ _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
  have hs : (k:ℝ)+1 ≤ budget z l u b h := by exact_mod_cast (show k+1 ≤ budget z l u b h by omega)
  unfold floorV at hg hx
  linarith only [hg,hx,hs]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end
end

/- V14NewRapidHighNextCheck80 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


theorem weight80 (hc : RowCode s m L β ξ c) (hs : 80 ≤ s) : β=(8:ℝ)/40 := by
  cases hc <;> first | omega | norm_num
theorem cap_end {a : ℕ} (hi : a ≤ i) (hj : j ≤ h)
    (he : 8800+(h+1)^2 ≤ (a-h)^2)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ := risk_max s j
  have h₁ := Nat.pow_le_pow_left (show a-h ≤ base i j by unfold base;omega) 2
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
  simp only [pow_two] at h₁ h₂ he
  omega

theorem smallCap (hw : β=(8:ℝ)/40)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h))
    (hr : K ≤ budget z l u 8 h)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ : l-h ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have h₅ := risk_max s j
  have hk : k < K := by omega
  exact discard hl hi hu hw hm hz hj hr hk (fromCell hn)



private theorem p94_741_first80row48 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=43) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  have hi := hn.indices.2.1
  by_cases h119 : i ≤ 119
  · exact smallCap (l:=101) (u:=119) (K:=48) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h158 : i ≤ 158
  · exact smallCap (l:=120) (u:=158) (K:=47) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h193 : i ≤ 193
  · exact smallCap (l:=159) (u:=193) (K:=39) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h218 : i ≤ 218
  · exact smallCap (l:=194) (u:=218) (K:=26) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h241 : i ≤ 241
  · exact smallCap (l:=219) (u:=241) (K:=13) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact cap_end (a:=242) (by omega) hh (by decide) hn

theorem first80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 100)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_741_first80row48 hp hc hs (by omega) hh hn

private theorem p94_741_start80row101 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (_hd : j+5 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=60) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  by_cases h130 : i ≤ 130
  · exact smallCap (l:=106) (u:=130) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h180 : i ≤ 180
  · exact smallCap (l:=131) (u:=180) (K:=60) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h212 : i ≤ 212
  · exact smallCap (l:=181) (u:=212) (K:=52) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=213) (u:=229) (K:=40) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h240 : i ≤ 240
  · exact smallCap (l:=230) (u:=240) (K:=31) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=241) (u:=247) (K:=25) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem start80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 122) (hd : j+5 ≤ i) (hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  exact p94_741_start80row101 hp hc hs (by omega) hh hd hu hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextCheck81 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_742_mid80row123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 131) (_hd : j+10 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=67) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  by_cases h187 : i ≤ 187
  · exact smallCap (l:=133) (u:=187) (K:=66) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h219 : i ≤ 219
  · exact smallCap (l:=188) (u:=219) (K:=58) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h235 : i ≤ 235
  · exact smallCap (l:=220) (u:=235) (K:=46) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h243 : i ≤ 243
  · exact smallCap (l:=236) (u:=243) (K:=38) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h248 : i ≤ 248
  · exact smallCap (l:=244) (u:=248) (K:=34) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h251 : i ≤ 251
  · exact smallCap (l:=249) (u:=251) (K:=31) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h253 : i ≤ 253
  · exact smallCap (l:=252) (u:=253) (K:=29) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h255 : i ≤ 255
  · exact smallCap (l:=254) (u:=255) (K:=28) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=256) (u:=256) (K:=27) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_742_mid80row132 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 132 ≤ j) (hh : j ≤ 132) (_hd : j+10 ≤ i) (_hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  by_cases h197 : i ≤ 197
  · exact smallCap (l:=142) (u:=197) (K:=66) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h226 : i ≤ 226
  · exact smallCap (l:=198) (u:=226) (K:=56) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h241 : i ≤ 241
  · exact smallCap (l:=227) (u:=241) (K:=44) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h249 : i ≤ 249
  · exact smallCap (l:=242) (u:=249) (K:=36) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h253 : i ≤ 253
  · exact smallCap (l:=250) (u:=253) (K:=32) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h256 : i ≤ 256
  · exact smallCap (l:=254) (u:=256) (K:=30) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=257) (u:=257) (K:=28) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem mid80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 132) (hd : j+10 ≤ i) (hu : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h131 : j ≤ 131
  · exact p94_742_mid80row123 hp hc hs (by omega) h131 hd hu hn
  exact p94_742_mid80row132 hp hc hs (by omega) hh hd hu hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextCheck82 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}


private theorem p94_743_ridge80row133 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 153) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=70) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _ht
  by_cases h189 : i ≤ 189
  · exact smallCap (l:=143) (u:=189) (K:=82) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h213 : i ≤ 213
  · exact smallCap (l:=190) (u:=213) (K:=78) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h223 : i ≤ 223
  · exact smallCap (l:=214) (u:=223) (K:=72) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h227 : i ≤ 227
  · exact smallCap (l:=224) (u:=227) (K:=69) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=228) (u:=229) (K:=68) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=230) (u:=230) (K:=67) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_743_ridge80row154 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 154 ≤ j) (hh : j ≤ 164) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=77) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _ht
  by_cases h204 : i ≤ 204
  · exact smallCap (l:=164) (u:=204) (K:=91) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h222 : i ≤ 222
  · exact smallCap (l:=205) (u:=222) (K:=86) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=223) (u:=229) (K:=82) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h231 : i ≤ 231
  · exact smallCap (l:=230) (u:=231) (K:=80) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=232) (u:=232) (K:=79) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_743_ridge80row165 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 165 ≤ j) (hh : j ≤ 170) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=81) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _ht
  by_cases h211 : i ≤ 211
  · exact smallCap (l:=175) (u:=211) (K:=96) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h226 : i ≤ 226
  · exact smallCap (l:=212) (u:=226) (K:=91) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h231 : i ≤ 231
  · exact smallCap (l:=227) (u:=231) (K:=87) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h233 : i ≤ 233
  · exact smallCap (l:=232) (u:=233) (K:=86) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=234) (u:=234) (K:=85) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

private theorem p94_743_ridge80row171 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 171 ≤ j) (hh : j ≤ 172) (_hd : j+10 ≤ i) (_hu : i-j < 126) (_ht : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=83) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hw := weight80 hc hs
  unfold spanGap at _ht
  by_cases h215 : i ≤ 215
  · exact smallCap (l:=181) (u:=215) (K:=97) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h229 : i ≤ 229
  · exact smallCap (l:=216) (u:=229) (K:=92) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  by_cases h233 : i ≤ 233
  · exact smallCap (l:=230) (u:=233) (K:=89) hw hm (by decide) (by decide)
      (by omega) (by omega) hh (by decide) (by decide +kernel) hn
  exact smallCap (l:=234) (u:=234) (K:=88) hw hm (by decide) (by decide)
    (by omega) (by omega) hh (by decide) (by decide +kernel) hn

theorem ridge80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hj : 133 ≤ j) (hh : j ≤ 172) (hd : j+10 ≤ i) (hu : i-j < 126) (ht : spanGap i j < 1000)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h153 : j ≤ 153
  · exact p94_743_ridge80row133 hp hc hs (by omega) h153 hd hu ht hn
  by_cases h164 : j ≤ 164
  · exact p94_743_ridge80row154 hp hc hs (by omega) h164 hd hu ht hn
  by_cases h170 : j ≤ 170
  · exact p94_743_ridge80row165 hp hc hs (by omega) h170 hd hu ht hn
  exact p94_743_ridge80row171 hp hc hs (by omega) hh hd hu ht hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Window
end

/- V14NewRapidHighNextGeometry80 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem front80 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 80 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : 101 ≤ j := by
  by_contra! hj
  exact Tight.Window.first80 hp hc hs hn.indices.2.2.2.1 (by omega) hn

theorem geometry80 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hd : i-j < 126)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    133 ≤ j ∧ j ≤ 203 ∧ 1000 ≤ spanGap i j ∧
      33325 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 36600 ∧ i ≤ 416 := by
  have he : ∀ t : Fin 87, Calc.Ray.stop t ≤ 204 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 204 := he ⟨s,hu⟩
  have hj' := (Calc.Ray.restrict hp hc hn).trans_le hb
  have hj := front80 hp hc hs hn
  have hf : 123 ≤ j := by
    by_contra! hl
    exact Tight.Window.start80 hp hc hs hj (by omega)
      (duty_start hp hc hs hu hj (by omega) hn) hd hn
  have hh : 133 ≤ j := by
    by_contra! hl
    exact Tight.Window.mid80 hp hc hs hf (by omega)
      (duty_central hp hc hs hu hf (by omega) hn) hd hn
  have hg : 1000 ≤ spanGap i j := by
    rcases le_or_gt 173 j with hl|hl
    · exact duty_outer hp hc hs hu hl (by omega) hn
    by_contra! he
    exact Tight.Window.ridge80 hp hc hs hh (by omega)
      (duty_central hp hc hs hu hf (by omega) hn) hd he hn
  unfold Gain.Rapid.radius
  omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextCap80 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
theorem cap80 {K d : ℕ} (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hk : K ≤ k)
    (h₁ : 5300^2 ≤ 250000*K+625*((d+1)*(d+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) : i-j ≤ d := by
  by_contra! hi
  have hd : d+1 ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul hd hd
  have hj : 173 ≤ j := by
    by_contra! hj
    have hr := risk_max s j
    have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    have ha : j+1 ≤ 173 := by omega
    have hb := Nat.mul_le_mul ha ha
    omega
  have hk' : FineGate.RayCap.boundary 5300 i j ≤ k := by
    unfold FineGate.RayCap.boundary
    split
    · exact Nat.zero_le _
    rw [pow_two (base i j)]
    omega
  have he : ∀ t : Fin 87, Calc.Ray.stop t ≤ 204 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 204 := he ⟨s,hu⟩
  have ht := certStrip80 s hs hu j hj ((Calc.Ray.restrict hp hc hn).trans_le hb)
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  have hx := (full_bill hp (by omega) hc ht (FineGate.RayCap.price hk')).trans_le hy
  linarith only [hx,hn.trial,hn.nonneg]

theorem far80 (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : 80 ≤ s) (hu : s < 87) (hk : 27 ≤ k) (hd : 126 ≤ i-j)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    33325 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 36600 ∧
      i ≤ 416 ∧ k < 80 ∧ i-j ≤ 184 := by
  have he : ∀ t : Fin 87, Calc.Ray.stop t ≤ 204 := by decide +kernel
  have hb : Calc.Ray.stop s ≤ 204 := he ⟨s,hu⟩
  have hj' := (Calc.Ray.restrict hp hc hn).trans_le hb
  have hj : 133 ≤ j := by
    by_contra! hj
    have hl := Nat.mul_le_mul (show j+1 ≤ 133 by omega) (show j+1 ≤ 133 by omega)
    have hd' : 126 ≤ base i j := by unfold base;omega
    have hh := Nat.mul_le_mul hd' hd'
    have hr := risk_max s j
    have hx := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
    omega
  have h₀ : k < 80 := by
    by_contra! hk'
    have hh : i-j ≤ 124 := cap80 hp hc hs hu hk' (by decide) hn
    omega
  have h₁ : i-j ≤ 184 := cap80 hp hc hs hu hk (by decide) hn
  unfold Gain.Rapid.radius
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end

/- V14NewRapidHighNextVal80 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.Ray.Late GateCount Gain.Rapid
set_option maxHeartbeats 44000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
private theorem p94_746_long80_27zone126 : FirstGrid.Region FirstGrid.band115 high589 27 33325 36600 138 := by decide +kernel
private theorem p94_746_long80_27zone139 : FirstGrid.Region FirstGrid.band115 high639 27 33325 36600 152 := by decide +kernel
private theorem p94_746_long80_27zone153 : FirstGrid.Region FirstGrid.band115 high709 27 33325 36600 168 := by decide +kernel
private theorem p94_746_long80_27zone169 : FirstGrid.Region FirstGrid.band160 high709 27 33325 36600 175 := by decide +kernel
private theorem p94_746_long80_27zone176 : FirstGrid.Region FirstGrid.band160 high780 27 33325 36600 184 := by decide +kernel

theorem long80_27 (hp : p.σ=5) (hk : 27 ≤ k) (hu : k < 30)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 184)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h138 : i-j ≤ 138
  · have hg : 1160 ≤ spanGap i j := corner (d:=126) (t:=133) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high589_ok p94_746_long80_27zone126 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  by_cases h152 : i-j ≤ 152
  · have hg : 1260 ≤ spanGap i j := corner (d:=139) (t:=146) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high639_ok p94_746_long80_27zone139 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  by_cases h168 : i-j ≤ 168
  · have hg : 1400 ≤ spanGap i j := corner (d:=153) (t:=159) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high709_ok p94_746_long80_27zone153 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  by_cases h175 : i-j ≤ 175
  · have hg : 1400 ≤ spanGap i j := corner (d:=169) (t:=174) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid160 high709_ok p94_746_long80_27zone169 hg (by omega) hi hr hR
      (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 29 by omega)
      (show k < 35 by omega) hn
  have hg : 1560 ≤ spanGap i j := corner (d:=176) (t:=181) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high780_ok p94_746_long80_27zone176 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 30 by omega)
    (show k < 35 by omega) hn

private theorem p94_746_long80_30zone126 : FirstGrid.Region FirstGrid.band115 high596 30 33325 36600 145 := by decide +kernel
private theorem p94_746_long80_30zone146 : FirstGrid.Region FirstGrid.band115 high646 30 33325 36600 160 := by decide +kernel
private theorem p94_746_long80_30zone161 : FirstGrid.Region FirstGrid.band160 high736 30 33325 36600 181 := by decide +kernel

theorem long80_30 (hp : p.σ=5) (hk : 30 ≤ k) (hu : k < 31)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 181)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h145 : i-j ≤ 145
  · have hg : 1180 ≤ spanGap i j := corner (d:=126) (t:=138) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high596_ok p94_746_long80_30zone126 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  by_cases h160 : i-j ≤ 160
  · have hg : 1280 ≤ spanGap i j := corner (d:=146) (t:=156) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high646_ok p94_746_long80_30zone146 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=161) (t:=170) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high736_ok p94_746_long80_30zone161 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
    (show k < 35 by omega) hn

private theorem p94_746_long80_31zone126 : FirstGrid.Region FirstGrid.band115 high596 31 33325 36600 151 := by decide +kernel
private theorem p94_746_long80_31zone152 : FirstGrid.Region FirstGrid.band115 high650 31 33325 36600 166 := by decide +kernel
private theorem p94_746_long80_31zone167 : FirstGrid.Region FirstGrid.band160 high736 31 33325 36600 180 := by decide +kernel

theorem long80_31 (hp : p.σ=5) (hk : 31 ≤ k) (hu : k < 35)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 180)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h151 : i-j ≤ 151
  · have hg : 1180 ≤ spanGap i j := corner (d:=126) (t:=139) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high596_ok p94_746_long80_31zone126 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
      (show k < 35 by omega) hn
  by_cases h166 : i-j ≤ 166
  · have hg : 1300 ≤ spanGap i j := corner (d:=152) (t:=163) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact FirstGrid.reject hp FirstGrid.paid115 high650_ok p94_746_long80_31zone152 hg (by omega) hi hr hR
      (show 115 ≤ i-j by omega) (by omega) hk (show k ≤ 41 by omega)
      (show k < 35 by omega) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=167) (t:=177) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact FirstGrid.reject hp FirstGrid.paid160 high736_ok p94_746_long80_31zone167 hg (by omega) hi hr hR
    (show 160 ≤ i-j by omega) (by omega) hk (show k ≤ 36 by omega)
    (show k < 35 by omega) hn

private theorem p94_746_long80_35zone126 : Gain.Rapid.Band high596 35 33325 36600 3150 3275 1229 := by decide +kernel
private theorem p94_746_long80_35zone132 : Gain.Rapid.Band high596 35 33325 36600 3300 3350 1188 := by decide +kernel
private theorem p94_746_long80_35zone135 : Gain.Rapid.Band high646 35 33325 36600 3375 3675 1169 := by decide +kernel
private theorem p94_746_long80_35zone148 : Gain.Rapid.Band high646 35 33325 36600 3700 3800 1090 := by decide +kernel
private theorem p94_746_long80_35zone153 : Gain.Rapid.Band high646 35 33325 36600 3825 3850 1062 := by decide +kernel
private theorem p94_746_long80_35zone155 : Gain.Rapid.Band high646 35 33325 36600 3875 3875 1052 := by decide +kernel
private theorem p94_746_long80_35zone156 : Gain.Rapid.Band high736 35 33325 36600 3900 4300 1046 := by decide +kernel
private theorem p94_746_long80_35zone173 : Gain.Rapid.Band high736 35 33325 36600 4325 4375 963 := by decide +kernel

theorem long80_35 (hp : p.σ=5) (hk : 35 ≤ k) (hu : k < 37)
    (hr : 33325 ≤ Gain.Rapid.radius s j) (hR : Gain.Rapid.radius s j ≤ 36600)
    (hi : i ≤ 416) (hd : 126 ≤ i-j) (hd' : i-j ≤ 175)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  by_cases h131 : i-j ≤ 131
  · have hg : 1180 ≤ spanGap i j := corner (d:=126) (t:=145) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high596_ok p94_746_long80_35zone126 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h134 : i-j ≤ 134
  · have hg : 1180 ≤ spanGap i j := corner (d:=132) (t:=150) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high596_ok p94_746_long80_35zone132 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h147 : i-j ≤ 147
  · have hg : 1280 ≤ spanGap i j := corner (d:=135) (t:=153) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_746_long80_35zone135 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h152 : i-j ≤ 152
  · have hg : 1280 ≤ spanGap i j := corner (d:=148) (t:=164) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_746_long80_35zone148 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h154 : i-j ≤ 154
  · have hg : 1280 ≤ spanGap i j := corner (d:=153) (t:=169) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_746_long80_35zone153 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h155 : i-j ≤ 155
  · have hg : 1280 ≤ spanGap i j := corner (d:=155) (t:=170) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high646_ok p94_746_long80_35zone155 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  by_cases h172 : i-j ≤ 172
  · have hg : 1460 ≤ spanGap i j := corner (d:=156) (t:=171) hk
      (by omega) (by decide) (by decide) hn (by decide)
    exact Gain.Rapid.exclude hp high736_ok p94_746_long80_35zone156 hg (by omega) hi hr hR
      (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
      (show k ≤ 36 by omega) (by simp) hn
  have hg : 1460 ≤ spanGap i j := corner (d:=173) (t:=187) hk
    (by omega) (by decide) (by decide) hn (by decide)
  exact Gain.Rapid.exclude hp high736_ok p94_746_long80_35zone173 hg (by omega) hi hr hR
    (by unfold Gain.Rapid.width; omega) (by unfold Gain.Rapid.width; omega) hk
    (show k ≤ 36 by omega) (by simp) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end
