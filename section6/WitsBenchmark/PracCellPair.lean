/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBillBound
public import WitsBenchmark.PracCellBox_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

def part (d q z : ℝ) := quotient d q z * TableBound.bell z
def paired (d q z : ℝ) := part d q z + part d q (-z)

theorem two_charges {a b j k h i q : ℕ} (hd : 0 < d)
    (ha : (a:ℝ)/mesh ≤ d) (hb : d ≤ (b:ℝ)/mesh) (hb' : b ≤ 115200)
    (hh : h ∣ 6000) (hj : (j:ℝ)/mesh ≤ z) (hk : z < (k:ℝ)/mesh)
    (hk' : k ≤ 720000) (he : j=i*h) (he' : k=(i+1)*h)
    (hu : plus a b q j k + minus a b q j k < scale*mesh) :
    0 < penalty d ((q:ℝ)/100) z ∧ 0 < penalty d ((q:ℝ)/100) (-z) ∧
    paired d ((q:ℝ)/100) z ≤ ((plus a b q j k:ℝ)+(minus a b q j k:ℝ))/scale := by
  have hz : 0 ≤ z := (div_nonneg (Nat.cast_nonneg _) mesh_pos.le).trans hj
  have hp := (Nat.le_add_right _ _).trans_lt hu
  have hn := (Nat.le_add_left _ _).trans_lt hu
  have hj' : (j:ℝ)/mesh ≤ |z| := by rwa [abs_of_nonneg hz]
  have hk'' : |z| < (k:ℝ)/mesh := by rwa [abs_of_nonneg hz]
  have hw : ladder z = (stepW j:ℝ)/100 ∧ stepW j ≤ 100 := by
    subst j k
    exact segment_w hh hj' hk''
  have hw' : ladder (-z) = (stepW j:ℝ)/100 := by
    simpa only [ladder,abs_neg] using hw.1
  obtain ⟨hl,ht⟩ := cap_distance ha hb hj hk.le
  obtain ⟨hL,hT⟩ := away_distance ha hb hj hk.le
  obtain ⟨he1,he2⟩ := face_exp ha hb hb' hj hk.le hk'
  obtain ⟨he3,he4⟩ := away_exp ha hb hj hk.le
  have hr := height_upper hj'
  have hr' : TableBound.bell (-z) ≤ (height j:ℝ)/scale := by rwa [TableBound.bell_neg]
  obtain ⟨hp',hf⟩ := bill_bound hw.2 hp hd hb hw.1 hl ht he1 he2 hr
  obtain ⟨hn',hg⟩ := bill_bound hw.2 hn hd hb hw' hL hT he3 he4 hr'
  rw [add_div]
  exact ⟨hp',hn',add_le_add hf hg⟩

end Wits.Gaussian.Local.Low.GridBound
