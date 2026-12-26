/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundShift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data} {ρ L : ℝ} {j : ℕ}

def Incoming (mode i j : ℕ) :=
  ∀ d ∈ Icc (num i) (num j), ∃ v : Data, d ∈ Icc (lo v) (hi v) ∧ certified v mode = true

theorem direct (h : certified v n = true) : Incoming n v.left v.right :=
  fun _ hd => ⟨v,hd,h⟩

theorem unite {k : ℕ} (h : Incoming n i j) (g : Incoming n j k) : Incoming n i k := by
  intro d hd
  rcases le_total d (num j) with hl|hl
  · exact h _ ⟨hd.1,hl⟩
  exact g _ ⟨hl,hd.2⟩

theorem choose_row (hb : LocalBox ρ L) (ht : trials v n = true) :
    ∃ r s, ρ=num r ∧ L=num s ∧ trial v n r s = true := by
  simp only [trials,Bool.and_eq_true] at ht
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨220000,4550000,by norm_num [num],by norm_num [num],ht.1.1⟩
  · exact ⟨200000,4950000,by norm_num [num],by norm_num [num],ht.1.2⟩
  exact ⟨160000,5450000,by norm_num [num],by norm_num [num],ht.2⟩

theorem certify_curve (hb : LocalBox ρ L) (hc : Incoming 0 i j) (hd : d ∈ Icc (num i) (num j)) :
    ∃ ℓ t c, 0 ≤ ℓ ∧ 0 ≤ t ∧ SquareTest (curveDen d ℓ t) (curveNum d ℓ t) c ∧
       0.0316 ≤ curvedFloor ρ L d ℓ t c := by
  obtain ⟨v,hv,hf⟩ := hc _ hd
  rw [certified,Bool.and_eq_true] at hf
  obtain ⟨x,hw,rfl⟩ := data_window hf.1 hv
  obtain ⟨r,s,rfl,rfl,ht⟩ := choose_row hb hf.2
  rw [trial,if_pos rfl] at ht
  obtain ⟨I,h1,h2⟩ := curve_check hw ht (curve_bound hf.1 hv hw.param_pos)
  exact ⟨param v,slope v,I,hw.param_pos.le,by unfold slope num;positivity,h1,h2⟩

theorem certify_shift (hb : LocalBox ρ L) (hn : n ≠ 0) (hc : Incoming n i j)
    (hd : d ∈ Icc (num i) (num j)) :
    ∃ μ ℓ θ c, offsetTest d μ ℓ θ c ∧ need n L d < shiftedFloor ρ d μ ℓ c := by
  obtain ⟨v,hv,hf⟩ := hc _ hd
  rw [certified,Bool.and_eq_true] at hf
  obtain ⟨x,hw,rfl⟩ := data_window hf.1 hv
  obtain ⟨r,s,rfl,rfl,ht⟩ := choose_row hb hf.2
  rw [trial,if_neg hn] at ht
  obtain ⟨hp,hm,ha⟩ := shift_bound hn hf.1 hv
  obtain ⟨I,h1,h2⟩ := offset_check hw hp hm ht ha
  exact ⟨mass v,param v,slope v,I,h1,h2⟩

end Wits.Gaussian.Local.Low.Probe
