/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixOrder
public import WitsBenchmark.V14SavingNearInduction
public import WitsBenchmark.V14PacketJoin
public import WitsBenchmark.V14GeoExterior
public import WitsBenchmark.V13StageCurveEqual_T

@[expose] public section

/-! Four positive ties are already forced by the first two links of E.10.
No mesh enclosure, ranking, or side-price hypothesis enters this argument. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Stability
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c ℓ p q x y r : ℝ}

def Four (T : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < 37.3 ∧
    a ∈ jumps T ∧ b ∈ jumps T ∧ c ∈ jumps T ∧ d ∈ jumps T

theorem jump_of_tie (ht : T ∈ classical.canonical)
    (h : Tie (R (classical.fit T)) x) : x ∈ jumps T := by
  obtain ⟨u,v,huv,hu,hv⟩ := h
  have hk : classical.k^2=0.04 := by norm_num [classical]
  have ho (y : ℝ) : Opt 0.04 (R (classical.fit T)) y (T y) := by
    rw [←hk]
    exact (Remote.canonical_policy ht).opt y
  have hl : leftSignal T x ≤ u := by
    refine csSup_le (nonempty_Iio.image T) ?_
    rintro _ ⟨w,hw,rfl⟩
    exact Wits.ordered (by norm_num) hw (ho w) hu
  have hr : v ≤ T x := by
    apply ge_of_tendsto (ht.2.2 x)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Wits.ordered (by norm_num) hy hv (ho y)
  exact hl.trans_lt (huv.trans_le hr)

theorem tie_of_jump (ht : T ∈ classical.canonical) (hj : r ∈ jumps T) :
    Tie (R (classical.fit T)) r := by
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have h₀ := V13.Expansion.left_opt ht r
  have h₁ := (Remote.canonical_policy ht).opt r
  rw [hk] at h₀ h₁
  exact ⟨leftSignal T r,T r,hj,h₀,h₁⟩

theorem next_step {n : ℕ} {f : ℝ → ℝ} (h : Chain T f n x c) (hx : x < c) :
    ∃ q y m, Step T f x q y ∧ Chain T f m y c := by
  cases h with
  | start => exact (lt_irrefl _ hx).elim
  | add hs hn => exact ⟨_,_,_,hs,hn⟩

theorem four {n : ℕ} (ht : T ∈ classical.canonical)
    (hj : Junction (R (classical.fit T)) x a ℓ)
    (hr : Geo.Exterior (R (classical.fit T)) T a b r)
    (hb : b < 19.70)
    (hi : IncomingData T (R (classical.fit T)) r b)
    (h : Chain T (R (classical.fit T)) n b c) (hc : 41 < c) :
    Four T := by
  obtain ⟨q,y,m,hy,hm⟩ := next_step h (by linarith only [hb,hc])
  have hy' : y-(b+q) ≤ 6.1 := hy.incoming.length.2.trans (limits y).2.1
  have hy₀ : 1.9 ≤ y-(b+q) := (limits y).1.trans hy.incoming.length.1
  obtain ⟨u,z,k,hz,_⟩ := next_step hm (by linarith only [hb,hc,hy',hy.advance.2])
  have hr' := (limits b).1.trans hi.length.1
  refine ⟨ℓ,r,b+q,y+u,?_,?_,?_,?_,?_,jump_of_tie ht ((hj.unique ℓ hj.cut).mpr rfl),?_,?_,?_⟩
  · linarith only [hr.start.1,hj.right.2]
  · linarith only [hj.right.1,hr.distance.1]
  · linarith only [hr',hy.advance.1]
  · linarith only [hy₀,hz.advance.1]
  · linarith only [hb,hy.advance.2,hy',hz.advance.2]
  · exact sub_pos.mp (lt_trans (by norm_num) hi.jump)
  · exact sub_pos.mp (lt_trans (by norm_num) hy.incoming.jump)
  exact sub_pos.mp (lt_trans (by norm_num) hz.incoming.jump)

end Wits.Gaussian.V14.Inward.Reach.Joint.Stability
