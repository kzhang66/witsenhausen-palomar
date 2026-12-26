/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Map60
public import WitsBenchmark.V14NewRapidRows60Map61
public import WitsBenchmark.V14NewRapidRows60Map62
public import WitsBenchmark.V14NewRapidRows60Map63

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000
set_option Elab.async false


def Thresholds (k g : Nat) : Prop :=
  1020 ≤ g ∧ (k < 39 → 1040 ≤ g) ∧ (k < 34 → 1060 ≤ g) ∧ (k < 29 → 1080 ≤ g)

theorem certificate {s j z k g : Nat} (hs : 60 ≤ s) (hS : s < 75)
    (hj : 123 ≤ j) (hJ : j ≤ 200) (hz : 76 ≤ z) (hk : 27 ≤ k) (hK : k < 43)
    (hc : 250000*k + 625*(z*z) < 5100^2) (hp : Price j z k g)
    (h : Thresholds k g) : Hit (10000 + 250*s + 25*j) z k g := by
  have hl : 28075 ≤ 10000 + 250*s + 25*j := by omega
  have hu : 10000 + 250*s + 25*j ≤ 33500 := by omega
  have cap {K d : Nat} (hK : K ≤ k) (hd : 5100^2 ≤ 250000*K + 625*((d+1)*(d+1))) :
      z ≤ d := by
    apply Nat.le_of_not_gt
    intro hx
    have ht := Nat.mul_le_mul (show d+1 ≤ z by omega) (show d+1 ≤ z by omega)
    omega
  obtain ⟨g1020,h1040,h1060,h1080⟩ := h
  by_cases h42 : 42 ≤ k
  · have hd : z ≤ 157 := cap h42 (by decide)
    exact rectangle60_42x0 h42 (by omega) (by omega) (by omega) g1020 hz hd hp
  by_cases h41 : 41 ≤ k
  · have hd : z ≤ 158 := cap h41 (by decide)
    exact rectangle60_41x0 h41 (by omega) (by omega) (by omega) g1020 hz hd hp
  by_cases h40 : 40 ≤ k
  · have hd : z ≤ 160 := cap h40 (by decide)
    by_cases y30036 : 10000 + 250*s + 25*j ≤ 30036
    · exact rectangle60_40x0 h40 (by omega) (by omega) (by omega) g1020 hz hd hp
    exact rectangle60_40x1 h40 (by omega) (by omega) (by omega) g1020 hz hd hp
  by_cases h39 : 39 ≤ k
  · have hd : z ≤ 161 := cap h39 (by decide)
    exact rectangle60_39x0 h39 (by omega) (by omega) (by omega) g1020 hz hd hp
  have g1040 := h1040 (by omega)
  by_cases h38 : 38 ≤ k
  · have hd : z ≤ 162 := cap h38 (by decide)
    exact rectangle60_38x0 h38 (by omega) (by omega) (by omega) g1040 hz hd hp
  by_cases h37 : 37 ≤ k
  · have hd : z ≤ 163 := cap h37 (by decide)
    by_cases y31635 : 10000 + 250*s + 25*j ≤ 31635
    · exact rectangle60_37x0 h37 (by omega) (by omega) (by omega) g1040 hz hd hp
    exact rectangle60_37x1 h37 (by omega) (by omega) (by omega) g1040 hz hd hp
  by_cases h36 : 36 ≤ k
  · have hd : z ≤ 164 := cap h36 (by decide)
    exact rectangle60_36x0 h36 (by omega) (by omega) (by omega) g1040 hz hd hp
  by_cases h35 : 35 ≤ k
  · have hd : z ≤ 166 := cap h35 (by decide)
    exact rectangle60_35x0 h35 (by omega) (by omega) (by omega) g1040 hz hd hp
  by_cases h34 : 34 ≤ k
  · have hd : z ≤ 167 := cap h34 (by decide)
    exact rectangle60_34x0 h34 (by omega) (by omega) (by omega) g1040 hz hd hp
  have g1060 := h1060 (by omega)
  by_cases h33 : 33 ≤ k
  · have hd : z ≤ 168 := cap h33 (by decide)
    exact rectangle60_33x0 h33 (by omega) (by omega) (by omega) g1060 hz hd hp
  by_cases h32 : 32 ≤ k
  · have hd : z ≤ 169 := cap h32 (by decide)
    exact rectangle60_32x0 h32 (by omega) (by omega) (by omega) g1060 hz hd hp
  by_cases h31 : 31 ≤ k
  · have hd : z ≤ 170 := cap h31 (by decide)
    exact rectangle60_31x0 h31 (by omega) (by omega) (by omega) g1060 hz hd hp
  by_cases h30 : 30 ≤ k
  · have hd : z ≤ 172 := cap h30 (by decide)
    by_cases y33134 : 10000 + 250*s + 25*j ≤ 33134
    · exact rectangle60_30x0 h30 (by omega) (by omega) (by omega) g1060 hz hd hp
    exact rectangle60_30x1 h30 (by omega) (by omega) (by omega) g1060 hz hd hp
  by_cases h29 : 29 ≤ k
  · have hd : z ≤ 173 := cap h29 (by decide)
    exact rectangle60_29x0 h29 (by omega) (by omega) (by omega) g1060 hz hd hp
  have g1080 := h1080 (by omega)
  by_cases h28 : 28 ≤ k
  · have hd : z ≤ 174 := cap h28 (by decide)
    exact rectangle60_28x0 h28 (by omega) (by omega) (by omega) g1080 hz hd hp
  have hd : z ≤ 175 := cap hk (by decide)
  by_cases y29208 : 10000 + 250*s + 25*j ≤ 29208
  · exact rectangle60_27x0 hk (by omega) (by omega) (by omega) g1080 hz hd hp
  by_cases y32686 : 10000 + 250*s + 25*j ≤ 32686
  · exact rectangle60_27x1 hk (by omega) (by omega) (by omega) g1080 hz hd hp
  exact rectangle60_27x2 hk (by omega) (by omega) (by omega) g1080 hz hd hp

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
