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

def nodes246 := grid246_0 ++ grid246_1 ++ grid246_2 ++ grid246_3 ++ grid246_4 ++ grid246_5 ++ grid246_6 ++ grid246_7 ++ grid246_8 ++ grid246_9 ++ grid246_10

theorem ready246 : Ready ⟨124000,44180,53350,54400⟩ nodes246 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes246,List.all_append,check246_0,check246_1,check246_2,check246_3,check246_4,check246_5,check246_6,check246_7,check246_8,check246_9,check246_10,Bool.and_self]

theorem physical246 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 4.6 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.27) :
    heights (p.fit T) (T r) nodes246 := by
  have hs : TravelSpec 0.27 3.55 3.32 2.96 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=3.1)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready246
    (by norm_num [read]) (by norm_num [read]) (by norm_num [read])

end
end Wits.Gaussian.Local.Low.Rise
