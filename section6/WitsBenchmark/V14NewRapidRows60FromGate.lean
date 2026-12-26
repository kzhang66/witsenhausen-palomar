/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Done
public import WitsBenchmark.V14SavingOuterConditions

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false

variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem exact_price (h : priceGate i j k) (hd : j ≤ i) :
    Price j (i-j) k (5*i-(j+1)) := by
  have c : 400*(k:ℤ) + (if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j)^2 else ((i:ℤ)-j+1)^2)
      < 8800 + ((j:ℤ)+1)^2 := h.2.1
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j),← Nat.cast_sub hd, pow_two, pow_two] at c
  exact ⟨by exact_mod_cast c,by omega⟩

theorem necessary_hit (hs : 60 ≤ s) (hS : s < 75)
    (hj : 123 ≤ j) (hJ : j ≤ 200) (hz : j+76 ≤ i) (hk : 27 ≤ k) (hK : k < 43)
    (hc : 250000*k + 625*((i-j)*(i-j)) < 5100^2)
    (h : Thresholds k (5*i-(j+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) :
    Hit (10000 + 250*s + 25*j) (i-j) k (5*i-(j+1)) :=
  certificate hs hS hj hJ (by omega) hk hK hc (exact_price hn.gate (by omega)) h

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
