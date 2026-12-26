/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockCore_M
public import WitsBenchmark.PracPocketRaw_M

@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming.Fast20
set_option maxHeartbeats 40000000
set_option maxRecDepth 48000
set_option Elab.async false
def chart20 : List Int := [4055, 4082, 4110, 4138, 4167, 4197, 4226, 4257, 4288, 4320, 4352, 4385, 4419, 4453, 4488, 4524, 4560, 4598, 4636, 4675, 4715, 4756, 4798, 4841, 4886, 4931, 4977, 5025, 5074, 5124, 5176, 5229, 5283, 5339, 5397, 5456, 5517, 5580, 5645, 5711, 5780, 5851, 5926, 6005, 6090, 6181, 6277, 6381, 6492, 6611, 6739, 6873, 7013, 7158, 7310, 7468, 7633, 7807, 7990, 8184, 8389, 8606, 8837, 9083, 9347, 9629, 9932, 10259, 10610, 10989, 11400, 11843, 12302, 12774, 13258, 13754, 14262, 14781, 15310, 15849, 16398, 16956, 17521, 18093, 18672, 19255, 19844, 20435, 21028, 21623, 22218, 22811, 23403, 23991, 24575, 25159, 25747, 26339, 26933, 27531, 28132, 28735, 29340, 29947, 30556, 31166, 31777, 32390, 33003, 33617, 34232, 34847, 35463, 36078, 36694, 37309, 37924, 38540, 39154, 39768, 40382, 40995, 41608, 42220, 42831, 43441, 44051, 44659, 45267]
theorem lead_code : Sharp.chk 129 (fun i => chart20[i.toNat]?.getD 0)
    (fun i => dig H i.toNat) = true := by decide +kernel

theorem lead_exact (i : ℤ) : lead chart20 i = fh i := by
  unfold lead fh
  split
  next hi => simpa only [Int.toNat_natCast] using
    (Sharp.check _ lead_code (n:=(i+1).toNat) (by omega))
  rfl

def pack (c : Incoming.Tune) : Tune := ⟨c.eta,c.k,c.u⟩

theorem bound_exact (c : Incoming.Tune) (g i j e k u l : ℤ)
    (hi : -280 ≤ i) (hu : i ≤ 280) (hj : 0 ≤ j) (hj' : j ≤ 16) :
    Incoming.bound c g i j e k u l = bound (pack c) g i j e k u l := by
  have hx : (i-j).natAbs < 297 := by omega
  have hy : i.natAbs < 297 := by omega
  simp only [Incoming.bound,bound,Sharp.down_eq _ hx,Sharp.down_eq _ hy,
    Sharp.up_eq _ hx,Sharp.up_eq _ hy]
  rfl

theorem area_exact (c : Incoming.Tune) (j n : ℕ) (hj : j ≤ 16) (hn : n < 560) :
    Incoming.area chart20 ⟨5000,1100,20,25⟩ c j n =
      area ⟨5000,1100,20,25⟩ (pack c) j n := by
  have ha : -280 ≤ (n:ℤ)-280 := by omega
  have hb : (n:ℤ)-280 ≤ 280 := by omega
  have hc : -280 ≤ (n:ℤ)-280+1 := by omega
  have hd : (n:ℤ)-280+1 ≤ 280 := by omega
  have hp : 0 ≤ (j:ℤ) := by omega
  have hq : (j:ℤ) ≤ 16 := by omega
  simp only [Incoming.area,area,Incoming.knotCost,knotCost,lead_exact,Sharp.rear_eq,
    Int.ofNat_eq_natCast,bound_exact _ _ _ _ _ _ _ _ ha hb hp hq,
    bound_exact _ _ _ _ _ _ _ _ hc hd hp hq]
  rfl

theorem bridge {c : Incoming.Tune} {j : ℕ} {y v : ℤ} (hj : j ≤ 16)
    (ht : tile (area ⟨5000,1100,20,25⟩ (pack c) j) 0 560 = y)
    (hh : decide (-700 ≤ c.eta ∧ c.eta ≤ 700 ∧ 0 ≤ c.k ∧ 0 ≤ c.u ∧
      (v + 1 - 10000)*800*total ≤ 100000*y + 64*min (20*c.eta) (25*c.eta)*total) = true) :
    valid chart20 ⟨5000,1100,20,25⟩ c j v = true := by
  have hk : tile (Incoming.area chart20 ⟨5000,1100,20,25⟩ c j) 0 560 = y := by
    refine Eq.trans ?_ ht
    unfold tile
    congr 1
    apply List.map_congr_left
    intro n hn
    rw [zero_add,area_exact _ _ _ hj (List.mem_range.mp hn)]
  exact end_tile (y:=y) hk hh

end Wits.Gaussian.Local.Low.Incoming.Fast20
