/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingNearChoice
public import WitsBenchmark.V14SavingNearLimits

@[expose] public section

/-! ### V14SavingNearArtificial -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

def goal (a ρ : ℝ) :=
  if 25 ≤ a then (5.75:ℝ) else if 0.20 ≤ ρ then 4.55 else if 0.16 ≤ ρ then 4.95 else 5.45

theorem goal_bounds (a ρ : ℝ) : goal a ρ ∈ Icc (4.55:ℝ) 5.75 := by
  unfold goal
  split_ifs <;> norm_num

def LimitTest (T f : ℝ → ℝ) (a : ℝ) := ¬ Reach T f a (goal a (f a))

theorem find_exit (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (h : IncomingData T (R (p.fit T)) r a)
    (hn : LimitTest T (R (p.fit T)) a) :
    let f := R (p.fit T)
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q := by
  let f := R (p.fit T)
  let L₀ := goal a (f a)
  have he := Far.lemma_S4_6 ht hs hk h.center
  have hl : 4.55 ≤ L₀ := (goal_bounds a (f a)).1
  have hu : L₀ ≤ 5.75 := (goal_bounds a (f a)).2
  have hm := (Remote.canonical_policy ht).opt
  rw [hk] at hm
  have ho (x : ℝ) : Opt 0.04 f x (leftSignal T x) :=
    closed_choice (actual ht).diff.continuous (tendsto_id.mono_left nhdsWithin_le_nhds)
      ((mono_choice (by norm_num : (0:ℝ)<0.04) hm).tendsto_nhdsLT x) (.of_forall hm)
  have h₁ : (∃ L q, 1.2 < q ∧ q < L ∧ L ≤ L₀ ∧
      NearConclusion f a L ∧ FirstDeparture f a L q) ∨ NearConclusion f a L₀ := by
    have hv : f a < 0.22 := h.risk
    by_cases hb : 25 ≤ a
    · have hb' : L₀ = 5.75 := if_pos hb
      by_cases hx : Reaches f a
      · right
        rw [hb']
        have h₂ : 2.5 ≤ a-r := by simpa only [minLength,if_neg (not_lt.mpr hb)] using h.length.1
        exact he.2 hb hv.le ⟨r,by linarith only [h₂],h.offset.2.le,h.jump.le,h.traceRisk.le⟩ hx
      have hz : NearConclusion f a 4.55 := he.1 0.22 4.55 (.inl ⟨rfl,rfl⟩) hv.le
      left
      rcases hz.2.2.2.2 with hf|⟨q,hc,_⟩
      · exact (hx ⟨_,ho _,by linarith only [hf 4.55 ⟨by norm_num,le_rfl⟩ _ (ho _)]⟩).elim
      have hlt : q < 4.55 := by
        refine lt_of_le_of_ne hc.1.2 ?_
        intro heq
        subst q
        obtain ⟨v,_,ho',_,hl',_⟩ := hc.2.1
        exact hx ⟨v,ho',by linarith only [hl']⟩
      exact ⟨4.55,q,by linarith only [hc.1.1],hlt,hl,hz,hc⟩
    right
    unfold L₀ goal
    rw [if_neg hb]
    split
    · exact he.1 0.22 4.55 (.inl ⟨rfl,rfl⟩) hv.le
    rename_i hh
    split
    · exact he.1 0.20 4.95 (.inr (.inl ⟨rfl,rfl⟩)) (le_of_not_ge hh)
    rename_i hg
    exact he.1 0.16 5.45 (.inr (.inr ⟨rfl,rfl⟩)) (le_of_not_ge hg)
  rcases h₁ with hp|hp
  · exact hp
  rcases hp.2.2.2.2 with hb|⟨q,hc,_⟩
  · exact (hn (keep ht hk h.center h.risk.le hp (by linarith only [hl]) hu le_rfl
      (fun x hx => hb x (Ico_subset_Icc_self hx)) (hb L₀ ⟨by linarith only [hl],le_rfl⟩ _ (ho _)))).elim
  have hlt : q < L₀ := by
    refine lt_of_le_of_ne hc.1.2 ?_
    intro heq
    subst q
    exact hn (keep ht hk h.center h.risk.le hp (by linarith only [hl]) hu le_rfl hc.2.2.1
      (departure_signals ht hk hc).2.2.1)
  exact ⟨L₀,q,by linarith only [hc.1.1],hlt,le_rfl,hp,hc⟩

end Near
end Wits.Gaussian.V14.Saving
end
end

/-! ### V14SavingNearNext -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

theorem carry (h : LastPass T f r) (hd : T r-r ∈ Ico (1.9:ℝ) 5.85)
    (hp : TraceProfile f r (T r) b 0.074 0.080) (hw : b-T r < 0.396)
    (hg : 4.2 < T r-leftSignal T r) (hb : 10.134 < b) :
    IncomingData T f r b ∧ (25 ≤ b → 2.5 ≤ T r-r) := by
  obtain ⟨hv,hl,h₂⟩ := bounds_after h hd hp
  obtain ⟨hc,hu,ht,hf,hg₁,hg₂,ho,hA,hB⟩ := hp
  have hs : 0.074 ≤ boundSlope b := by unfold boundSlope;split <;> norm_num
  refine ⟨⟨hc,hb,hl,hg,by linarith only [h.price],hv,
    ⟨by linarith only [ht],by linarith only [hw]⟩,0.080,hc,hu,ht,hf,hg₁,hg₂,ho,?_,hB⟩,h₂⟩
  intro x hx
  obtain ⟨h₁,h₂',h₃⟩ := hA x hx
  exact ⟨h₁,h₂',h₃.trans_le hs⟩

theorem consecutive (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a)
    (hout : Reach T (R (p.fit T)) a q)
    (hin : IncomingData T (R (p.fit T)) (a+q) b) :
    4.2 < b-a ∧ Geo.Next (R (p.fit T)) a b := by
  have h₀ : 0 < q := by linarith only [hout.lower]
  have h₁ := (hout.slab q ⟨h₀.le,le_rfl⟩).2.1
  rw [sideValue,if_pos rfl] at h₁
  have h₂ : 4.2 < b-a := by linarith only [hin.offset.1,hin.jump,h₁]
  refine ⟨h₂,ha,hin.center,by linarith only [h₂],?_⟩
  intro x hx hax
  have hu := Geo.own ht hk hx
  rcases lt_trichotomy x (a+q) with hd|hd|hd
  · have hv := (hout.slab (x-a) ⟨by linarith,by linarith⟩).2.2.2.1
    rw [sideValue,if_neg (by linarith : x-a ≠ q),add_sub_cancel,hu.1] at hv
    linarith only [hv,hax]
  · subst x
    have hv := (hout.slab q ⟨h₀.le,le_rfl⟩).1
    rw [sideValue,if_pos rfl] at hv
    linarith only [hu.2.2 _ hv,hu.1,hin.jump]
  · by_contra! h
    obtain ⟨_,_,_,_,_,_,_,ho,_⟩ := hin.profile
    have hv := (ho x ⟨hd,h.le⟩).2 x hu.2.1
    have he := same_center (actual ht) hin.center hv hx (mem_connectedComponentIn hx.1)
    exact h.ne he

theorem one_cut (hou : Reach T f a q) (hin : IncomingData T f (a+q) b)
    (hc : ∀ u, Opt 0.04 f (a+q) u ↔ u=leftSignal T (a+q) ∨ u=T (a+q)) :
    ∀ y ∈ Icc a b, Tie f y ↔ y=a+q := by
  intro y hy
  constructor
  · rintro ⟨u,v,huv,h₁,h₂⟩
    rcases lt_trichotomy y (a+q) with he|he|he
    · have h₃ : y-a ∈ Ico 0 q := ⟨by linarith only [hy.1],by linarith only [he]⟩
      have h₄ := hou.unique _ h₃
      rw [add_sub_cancel] at h₄
      exact (huv.ne ((h₄ u h₁).trans (h₄ v h₂).symm)).elim
    · exact he
    · obtain ⟨_,_,_,_,_,_,_,ho,_⟩ := hin.profile
      exact (huv.ne ((ho y ⟨he,hy.2⟩).1.unique h₁ h₂)).elim
  rintro rfl
  exact ⟨_,_,(by linarith only [hin.jump] : leftSignal T (a+q) < T (a+q)),
    (hc _).mpr (.inl rfl),(hc _).mpr (.inr rfl)⟩

end Near
end Wits.Gaussian.V14.Saving
end
end
