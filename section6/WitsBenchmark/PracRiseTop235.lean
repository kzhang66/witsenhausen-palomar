/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseTable
public import WitsBenchmark.BWPracSky020_M

@[expose] public section

namespace Wits.Gaussian.Local.Low.Rise
set_option maxRecDepth 25000
set_option maxHeartbeats 350000000
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section

def nodes235 := grid235_0 ++ grid235_1 ++ grid235_2 ++ grid235_3 ++ grid235_4 ++ grid235_5 ++ grid235_6 ++ grid235_7 ++ grid235_8 ++ grid235_9 ++ grid235_10

theorem ready235 : Ready ⟨124000,41100,46200,45600⟩ nodes235 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes235,List.all_append,check235_0,check235_1,check235_2,check235_3,check235_4,check235_5,check235_6,check235_7,check235_8,check235_9,check235_10,Bool.and_self]

theorem physical235 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 3.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.27) :
    heights (p.fit T) (T r) nodes235 := by
  have hs : TravelSpec 0.27 3.55 3.32 2.96 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=2.0)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready235
    (by norm_num [read]) (by norm_num [read]) (by norm_num [read])

end
end Wits.Gaussian.Local.Low.Rise
