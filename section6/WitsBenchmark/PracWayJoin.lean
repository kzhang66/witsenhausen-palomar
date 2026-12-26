/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayPositive
public import WitsBenchmark.PracWayReduce
public import WitsBenchmark.PracWayBundle

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data} {ρ K L J : ℝ} {j : ℕ}
theorem way_row (hb : TravelSpec ρ K L J) (ht : wayTest v n = true) :
    wayGuard v n = true ∧ ∃ r k s, ρ=num r ∧ K=num k ∧ L=num s ∧ pos (waySum v n r k s) = true := by
  simp only [wayTest,Bool.and_eq_true] at ht
  refine ⟨ht.1.1,?_⟩
  rcases hb with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩
  · exact ⟨240000,4800000,4350000,by norm_num [num],by norm_num [num],by norm_num [num],ht.1.2⟩
  exact ⟨270000,3550000,3320000,by norm_num [num],by norm_num [num],by norm_num [num],ht.2⟩

def TestA (ρ K L d : ℝ) := ∃ ℓ θ c, 0 ≤ ℓ ∧ θ ≤ 1 ∧
    SquareTest (shiftDen d 1 0 ℓ θ) (shiftNum d 1 0 θ) c ∧
      ∀ e : ℝ, 0 ≤ e → min ((K+0.28*e)*d) (L+0.65*e) ≤ firstTravel d θ (1.5+e) ℓ ρ c

theorem way_first (hb : TravelSpec ρ K L J) (hc : WayCover n i j) (hn : n ≠ 2)
    (hd : d ∈ Icc (num i) (num j)) : TestA ρ K L d := by
  obtain ⟨v,hv,hf⟩ := hc _ hd
  obtain ⟨hg,r,k,s,rfl,rfl,rfl,ht⟩ := way_row hb hf
  obtain ⟨hp,hs,⟨x,hw,rfl⟩,hh⟩ := way_window hg hv
  obtain ⟨hu,hf⟩ := s_positive hh hn hv hs hp
  obtain ⟨I,h1,h2⟩ := way_near hw hn ht hf
  refine ⟨param v,slope v,I,hw.param_pos.le,hs.2,h1,fun e he => ?_⟩
  unfold target at h2
  unfold tiltNeed at hu
  unfold firstTravel at h2 ⊢
  by_cases h : n=0
  · rw [if_pos h] at h2 hu
    apply le_trans (min_le_left _ _)
    linarith only [h2,mul_le_mul_of_nonneg_right hu he]
  rw [if_neg h] at h2 hu
  apply le_trans (min_le_right _ _)
  linarith only [h2,mul_le_mul_of_nonneg_right hu he]

theorem way_interval (hb : TravelSpec ρ K L J) (hd : d ∈ Icc (0.06:ℝ) 1.47) :
    TestA ρ K L d := by
  rcases le_total d 0.90 with hu|hu
  · apply way_first hb road0 (by decide)
    norm_num [num]; constructor <;> linarith only [hd.1,hu]
  apply way_first hb road1 (by decide)
  norm_num [num]; constructor <;> linarith only [hu,hd.2]

theorem way_second (hb : TravelSpec ρ K L J) (hd : d ∈ Icc (1.47:ℝ) 1.55) :
    ∃ ℓ θ c, 0 ≤ ℓ ∧ θ ≤ d ∧ SquareTest (effortDen d ℓ θ) (effortNum d ℓ θ) c ∧
      ∀ e : ℝ, 0 ≤ e → L+0.65*e ≤ secondTravel d θ (1.5+e) ℓ ρ c := by
  obtain ⟨v,hv,hf⟩ := road2 d (by norm_num [num];constructor <;> linarith only [hd.1,hd.2])
  obtain ⟨hg,r,k,s,rfl,rfl,rfl,ht⟩ := way_row hb hf
  obtain ⟨hp,hs,⟨x,hw,rfl⟩,hh⟩ := way_window hg hv
  obtain ⟨hu,hf⟩ := e_positive hh hv hs hp
  obtain ⟨I,h1,h2⟩ := way_mid hw hp ht hf
  refine ⟨param v,slope v,I,hw.param_pos.le,by linarith only [hp,hu],h1,fun e he => ?_⟩
  have h3 : slope v / disp v x ≤ 0.35 := (div_le_iff₀ hp).mpr hu
  unfold secondTravel at h2 ⊢
  linarith only [h2,mul_le_mul_of_nonneg_right h3 he]

end Wits.Gaussian.Local.Low.Probe
