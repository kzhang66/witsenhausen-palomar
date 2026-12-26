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

def nodes30 := grid30_0 ++ grid30_1 ++ grid30_2 ++ grid30_3 ++ grid30_4 ++ grid30_5 ++ grid30_6 ++ grid30_7 ++ grid30_8 ++ grid30_9 ++ grid30_10

theorem ready30 : Ready ⟨64000,52200,53250,45400⟩ nodes30 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes30,List.all_append,check30_0,check30_1,check30_2,check30_3,check30_4,check30_5,check30_6,check30_7,check30_8,check30_9,check30_10,Bool.and_self]

theorem physical30 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 6.4 ≤ r) (hd : 3.0 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.24) :
    heights (p.fit T) (T r) nodes30 := by
  have hs : TravelSpec 0.24 4.8 4.35 3.34 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=1.5)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready30
    (by norm_num [read]) (by norm_num [read]) (by norm_num [read])

end
end Wits.Gaussian.Local.Low.Rise
