/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main131Rays_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near Adjacent.OneSided
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 41000
set_option Elab.async false
variable {S T h : ℝ → ℝ} {ℓ a q b d : ℝ} {n : ℕ}

/-- The threshold is on the centre. The outgoing cut can lie to the right
of 41. All prior jump and risk estimates come from the realized step. -/
theorem step_jump142 (ht : T ∈ classical.canonical) (late : LaterOnly classical T)
    (hl : 6.45 ≤ ℓ) (ha : a ≤ 41)
    (hi : IncomingData T (R (classical.fit T)) ℓ a)
    (hs : Step T (R (classical.fit T)) a q b) :
    4.60 < T (a+q)-leftSignal T (a+q) ∧ 4.60 < b-a := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  have jump := Adjacent.OneSided.later_jump ht hk rfl hi hs.reached hl
    (late hl ha hi hs).1 hs.advance.1.le hs.incoming.jump hs.nextRisk.le
  have left := (hs.reached.slab q ⟨by linarith only [hs.advance.1],le_rfl⟩).2.1
  rw [sideValue,if_pos rfl] at left
  exact ⟨by linarith only [jump],by linarith only [left,jump,hs.incoming.offset.1]⟩

theorem center_clear142 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (hc : Center (R (classical.fit T)) a) : ¬ Irremovable classical S a := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  have own := Geo.own ht hk hc
  have left := (extreme_choices ht a).1
  rw [hk] at left
  intro h
  exact ((irremovable_iff ht he).mp h).ne ((own.2.2 _ left.1).trans own.1.symm)

/-- Stop at the first centre beyond 41, retaining the whole last step.
The penultimate-centre inequality counts steps before the last one. -/
theorem chain_prefix142 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (late : LaterOnly classical T)
    (w : Saving.Near.Chain T (R (classical.fit T)) n a d) (hd : 41 < d)
    (hi : IncomingData T (R (classical.fit T)) ℓ a) (hl : 6.45 ≤ ℓ) :
    ∃ k ≤ n, ∃ c ∈ Ioc (41:ℝ) d, Saving.Near.Chain T (R (classical.fit T)) k a c ∧
      (0 < k → a + 4.60*((k:ℝ)-1) ≤ 41) ∧
      ∀ z ∈ CutSet classical S a c, 4.60 < T z-leftSignal T z := by
  have stop (u v : ℝ) (j : ℕ) (hu : u ∈ Ioc (41:ℝ) v)
      (hc : Center (R (classical.fit T)) u) :
      ∃ k ≤ j, ∃ c ∈ Ioc (41:ℝ) v, Saving.Near.Chain T (R (classical.fit T)) k u c ∧
        (0 < k → u + 4.60*((k:ℝ)-1) ≤ 41) ∧
        ∀ z ∈ CutSet classical S u c, 4.60 < T z-leftSignal T z := by
    refine ⟨0,Nat.zero_le _,u,hu,.start u,fun h => (Nat.lt_irrefl _ h).elim,?_⟩
    intro z hz
    have eq : z=u := le_antisymm hz.1.2 hz.1.1
    exact (center_clear142 ht he hc (eq ▸ hz.2)).elim
  induction w generalizing ℓ with
  | start a => exact stop a a 0 ⟨hd,le_rfl⟩ hi.center
  | @add n a q b d hs w ih =>
    rcases lt_or_ge (41:ℝ) a with ha|ha
    · have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
      exact stop a d (n+1) ⟨ha,by linarith only [hs.growth,chain_gain w,hn]⟩ hi.center
    obtain ⟨hj,hg⟩ := step_jump142 ht late hl ha hi hs
    have hl' : 6.45 ≤ a+q := by linarith only [hi.first,hs.advance.1]
    obtain ⟨k,hk,c,hc,v,pen,all⟩ := ih hd hs.incoming hl'
    refine ⟨k+1,Nat.succ_le_succ hk,c,hc,.add hs v,?_,?_⟩
    · intro _
      rw [Nat.cast_succ]
      rcases Nat.eq_zero_or_pos k with hz|hz
      · rw [hz,Nat.cast_zero]
        linarith only [ha]
      linarith only [hg,pen hz]
    intro z hz
    rcases le_total z b with h|h
    · have mem : z ∈ CutSet classical S a b := ⟨⟨hz.1.1,h⟩,hz.2⟩
      rw [(step_cuts95 ht he hs).1,Set.mem_singleton_iff] at mem
      rwa [mem]
    exact all z ⟨⟨h,hz.1.2⟩,hz.2⟩

/-- With the actual entry bound, eight later exits would force the
centre of the eighth step past 41. The counts include endpoint cuts. -/
theorem passage_tail142 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (hp : Passage classical T) (late : LaterOnly classical T) :
    ∃ b ∈ Ioo (10.134:ℝ) 19.522, ∃ c > (41:ℝ), ∃ k ∈ Icc (2:ℕ) 7,
      Saving.Near.Chain T (R (classical.fit T)) k b c ∧
      (CutSet classical S b c).Finite ∧ (CutSet classical S b c).ncard = k ∧
      (∀ z ∈ CutSet classical S b c, b+2.30 < z ∧ z+1.9 < c) ∧
      ∀ z ∈ CutSet classical S 4 c, 4.60 < T z-leftSignal T z ∧
        ∀ V, V =ᵐ[classical.source] S → EssentialJump V z 4.60 := by
  obtain ⟨x,a,b,l,r,hx,hj,e,_,hs,hen,hb,hi,⟨_,_,d,w,hd⟩,_⟩ := hp
  have hl : 6.45 ≤ r := by linarith only [e.start.1,hen.1.1]
  obtain ⟨k,_,c,hc,v,pen,jumps⟩ := chain_prefix142 ht he late w hd hi hl
  have upper : b < 19.522 := by linarith only [e.start.2,e.spacing.2]
  have lower := chain_min96 v upper hc.1
  have small : k ≤ 7 := by
    by_contra h
    have big : (8:ℝ) ≤ k := by exact_mod_cast (show 8 ≤ k by omega)
    have hk : 0 < k := by omega
    linarith only [pen hk,big,hb.1]
  have clear := center_clear142 ht he hi.center
  obtain ⟨fin,count,_⟩ := chain_cuts96 ht he v clear
  refine ⟨b,⟨hb.1,upper⟩,c,hc.1,k,⟨lower,small⟩,v,fin,count,
    (chain_margins131 ht he v clear).1,?_⟩
  intro z hz
  have j : 4.60 < T z-leftSignal T z := by
    rcases le_total z b with p|p
    · have mem : z ∈ CutSet classical S x b := ⟨⟨(abs_le.mp hx).2.trans hz.1.1,p⟩,hz.2⟩
      rw [(two_cuts95 ht he hj e hs).1,Set.mem_insert_iff,Set.mem_singleton_iff] at mem
      rcases mem with eq|eq
      · rw [eq]
        exact lt_trans (by norm_num) (true_height ht (by norm_num [classical]) he hj hs).2.2.1
      rw [eq]
      exact lt_trans (by norm_num) hen.2.2.1
    exact jumps z ⟨⟨p,hz.1.2⟩,hz.2⟩
  exact ⟨j,fun _ hv => transfer_jump ht (hv.trans he) (by norm_num) j⟩

/-- The reflected and positive chains can stop at different centres.
All intrinsic cuts on the resulting closed interval have a common
strict lower bound, also on every almost-everywhere representative. -/
theorem every_optimal_heights142 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum)
    (pass : ∀ V ∈ classical.canonical, Passage classical V)
    (late : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      ∃ u < (-41:ℝ), ∃ v > (41:ℝ), ∀ z ∈ CutSet classical S u v,
        4.60 < T z-leftSignal T z ∧
        (∀ L U, SideLimits classical S z L U → 4.60 < U-L) ∧
        ∀ V, V =ᵐ[classical.source] S → EssentialJump V z 4.60 := by
  obtain ⟨T,ht,he,hh,_,_,_,U,hu,hf,he',_,_⟩ :=
    (every_optimal_central ha ho (by norm_num [classical]) (by norm_num [classical])).1
  obtain ⟨_,_,v,hv,_,_,_,_,_,_,right⟩ := passage_tail142 ht he (pass T ht) (late T ht)
  obtain ⟨_,_,u,hu',_,_,_,_,_,_,left⟩ := passage_tail142 hu he' (pass U hu) (late U hu)
  refine ⟨T,ht,he,hh,-u,neg_lt_neg hu',v,hv,?_⟩
  intro z hz
  have j : 4.60 < T z-leftSignal T z := by
    rcases le_or_gt 4 z with p|p
    · exact (right z ⟨⟨p,hz.1.2⟩,hz.2⟩).1
    rcases le_or_gt z (-4) with q|q
    · have r := (left (-z) ⟨⟨by linarith only [q],by linarith only [hz.1.1]⟩,
        reverse_irremovable hz.2⟩).1
      rw [← reflect_height ht hu hf (-z),neg_neg] at r
      exact r
    have bound := ((every_optimal_central_means ha ho).2 z
      ⟨by linarith only [q],by linarith only [p]⟩ hz.2).2.1 _ _
        ((side_limits_iff ht he).mpr ⟨rfl,rfl⟩)
    exact lt_trans (by norm_num) bound.1
  refine ⟨j,?_,fun _ hV => transfer_jump ht (hV.trans he) (by norm_num) j⟩
  intro L W lim
  obtain ⟨rfl,rfl⟩ := (side_limits_iff ht he).mp lim
  exact j

theorem every_optimal_closed142 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum)
    (pass : ∀ V ∈ classical.canonical, Passage classical V)
    (late : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      ∀ z ∈ CutSet classical S (-41) 41, 4.60 < T z-leftSignal T z ∧
        (∀ L U, SideLimits classical S z L U → 4.60 < U-L) ∧
        ∀ V, V =ᵐ[classical.source] S → EssentialJump V z 4.60 := by
  obtain ⟨T,ht,he,hh,_,hu,_,hv,all⟩ := every_optimal_heights142 ha ho pass late
  exact ⟨T,ht,he,hh,fun z hz => all z ⟨⟨hu.le.trans hz.1.1,hz.1.2.trans hv.le⟩,hz.2⟩⟩

end Wits.Gaussian.V14.Staircase.Central77
