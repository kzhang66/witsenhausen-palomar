/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot050
public import WitsBenchmark.V14CP94Depot051

@[expose] public section

/- V14NewRapidHighNextClose75 -/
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

theorem risk75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  rcases le_or_gt 80 s with hu|hu
  · exact risk80 hp hc hu hn
  by_contra! hk
  have h₀ : 60 ≤ s := by omega
  have h48 := below48 hp hc h₀ hn
  have hw := stride75 hp hc hs hn
  obtain ⟨hj,hh,g1000⟩ := large75 hp hc hs hu hk hn
  have hi : i ≤ 416 := by
    have hd : i-j ≤ 175 := cap60 hp hc h₀ hu hk (by decide) hn
    omega
  have hr : 31825 ≤ Gain.Rapid.radius s j := by unfold Gain.Rapid.radius; omega
  have hR : Gain.Rapid.radius s j ≤ 35000 := by unfold Gain.Rapid.radius; omega
  have hfar : spanGap i j < 1140 → i-j < 126 := by
    intro hx
    by_contra! hd
    exact not_le.mpr hx (corner (t:=133) hk hd (by decide) (by decide) hn (by decide))
  have g1060 : 1060 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.raise1060 hp hc hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) g1000 hx (by omega) hn
  rcases le_or_gt 47 k with h47|h47
  · have hd : i-j ≤ 151 := cap60 hp hc h₀ hu h47 (by decide) hn
    exact cross75_47 hp h47 (by omega) hr hR hi g1060 (by omega) hd hn
  rcases le_or_gt 43 k with h43|h43
  · have hd : i-j ≤ 156 := cap60 hp hc h₀ hu h43 (by decide) hn
    exact cross75_43 hp h43 (by omega) hr hR hi g1060 (by omega) hd hn
  have g1080 : 1080 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.raise1080 hp hc hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) g1060 hx (by omega) hn
  rcases le_or_gt 41 k with h41|h41
  · have hd : i-j ≤ 158 := cap60 hp hc h₀ hu h41 (by decide) hn
    exact cross75_41 hp h41 (by omega) hr hR hi g1080 (by omega) hd hn
  rcases le_or_gt 39 k with h39|h39
  · have hd : i-j ≤ 161 := cap60 hp hc h₀ hu h39 (by decide) hn
    exact cross75_39 hp h39 (by omega) hr hR hi g1080 (by omega) hd hn
  rcases le_or_gt 37 k with h37|h37
  · have hd : i-j ≤ 163 := cap60 hp hc h₀ hu h37 (by decide) hn
    exact cross75_37 hp h37 (by omega) hr hR hi g1080 (by omega) hd hn
  have g1100 : 1100 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.raise1100 hp hc hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) g1080 hx (by omega) hn
  rcases le_or_gt 36 k with h36|h36
  · have hd : i-j ≤ 164 := cap60 hp hc h₀ hu h36 (by decide) hn
    exact cross75_36 hp h36 (by omega) hr hR hi g1100 (by omega) hd hn
  rcases le_or_gt 35 k with h35|h35
  · have hd : i-j ≤ 166 := cap60 hp hc h₀ hu h35 (by decide) hn
    rcases le_or_gt 33400 (Gain.Rapid.radius s j) with ht|ht
    · exact cross75_35b hp h35 (by omega) ht hR hi g1100 (by omega) hd hn
    exact cross75_35a hp h35 (by omega) hr (by omega) hi g1100 (by omega) hd hn
  rcases le_or_gt 32 k with h32|h32
  · have hd : i-j ≤ 169 := cap60 hp hc h₀ hu h32 (by decide) hn
    exact cross75_32 hp h32 (by omega) hr hR hi g1100 (by omega) hd hn
  have g1120 : 1120 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.raise1120 hp hc hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) g1100 hx (by omega) hn
  rcases le_or_gt 30 k with h30|h30
  · have hd : i-j ≤ 172 := cap60 hp hc h₀ hu h30 (by decide) hn
    exact cross75_30 hp h30 (by omega) hr hR hi g1120 (by omega) hd hn
  rcases le_or_gt 29 k with h29|h29
  · have hd : i-j ≤ 173 := cap60 hp hc h₀ hu h29 (by decide) hn
    exact cross75_29 hp h29 (by omega) hr hR hi g1120 (by omega) hd hn
  have g1140 : 1140 ≤ spanGap i j := by
    by_contra! hx
    exact Tight.Window.raise1140 hp hc hs hj (by unfold spanGap at hx; omega)
      hw (hfar (by omega)) g1120 hx (by omega) hn
  have hd : i-j ≤ 175 := cap60 hp hc h₀ hu hk (by decide) hn
  exact cross75_27 hp hk (by omega) hr hR hi g1140 (by omega) hd hn

theorem first75 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 75 ≤ s)
    (hn : Necessary p false s i j k m L β ξ c y w) : TestOne i j k := by
  have hj := front75 hp hc hs hn
  have hk := risk75 hp hc hs hn
  exact (first_exact i j k).mp (Tight.first hp hc (Or.inl (by omega)) (by omega) hk hn)

def Before75 (p : Parameters) : Prop :=
  ∀ s < 75, ∀ i j k : ℕ, (j,i,k) ∈ cells s true →
    ¬ firstOK i j k → ∀ (m L β ξ c : ℝ), RowCode s m L β ξ c →
    ∀ y w, ¬ Necessary p false s i j k m L β ξ c y w

theorem remaining_iff_before75 (hp : p.σ=5) : Remaining p false ↔ Before75 p := by
  constructor
  · intro h s hs i j k hm hg
    exact h s (by omega) i j k hm hg
  intro h s _ i j k hm hg m L β ξ c hc y w hn
  rcases le_or_gt 75 s with hs|hs
  · exact (show ¬ firstOK i j k from hg) ((first_exact i j k).mpr (first75 hp hc hs hn))
  exact h s hs i j k hm hg m L β ξ c hc y w hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Below
end
end
