/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP68LocalRows
public import WitsBenchmark.V14SavingFrontResidual

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
open Parameters Local Local.Low Trace Packet PacketEstimate
open Adjacent.Continuation Saving.Near
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a b x l r : ℝ}

theorem energy_separation {q D V d : ℝ}
    (hd : d ∈ Ioo (0:ℝ) 5.25)
    (hgap : 5.25 < q+D) (hpos : 0 < D)
    (hl : 0.03832*q^2 ≤ V+0.04*D^2)
    (hv : V ≤ 0.03832*(5.25-d)^2-0.04*d^2) :
    d < D := by
  by_contra! hc
  have hq : 5.25-d < q := by linarith only [hgap,hc]
  have hq' : (5.25-d)^2 < q^2 :=
    pow_lt_pow_left₀ hq (sub_nonneg.mpr hd.2.le) (by decide)
  have hD : D^2 ≤ d^2 := pow_le_pow_left₀ hpos.le hc _
  linarith only [hl,hv,hq',hD]

theorem full_displacement {q D V : ℝ} (ht : Saving.EntryTests a q D V)
    (hpos : 0 < D) (hcap : q+D < 8.15) (hn : 0 ≤ V)
    (hl : 0.03832*q^2 ≤ V+0.04*D^2) (hu : V+0.04*D^2 ≤ 0.16+0.04*q^2) :
    D ∈ Ioo (2.0116:ℝ) 4.3204 ∧
    (7.463 ≤ a ∨ 10.702 ≤ a+q → 2.0604 < D ∧ V < 0.22) := by
  obtain ⟨hs,hq,hv,hf⟩ := ht
  have hd := energy_separation (d:=2.0116) (by constructor <;> norm_num) hs hpos hl
    (by linarith only [hv])
  obtain ⟨_,hD,_⟩ := Saving.opening hq hs hcap hv hl hpos (Saving.distance_cap hn hu)
  refine ⟨⟨hd,by linarith only [hD]⟩,?_⟩
  intro ha
  have hw := hf (by rcases ha with h|h <;> linarith only [h,hd,hs])
  exact ⟨energy_separation (by constructor <;> norm_num) hs hpos hl
    (by linarith only [hw]),hw⟩

theorem displacement_at_first (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r)
    (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hc : Saving.EntryTests a (r-a) (T r-r) (R (p.fit T) (T r))) :
    T r-r ∈ Ioo (2.0116:ℝ) 4.3204 ∧
    (7.463 ≤ a ∨ 10.702 ≤ r → 2.0604 < T r-r ∧ R (p.fit T) (T r) < 0.22) := by
  have hK : p.k^2=0.04 := by rw [hk]; norm_num
  obtain ⟨_,hl,hu,_⟩ := Saving.first_input ht hK hj he hr hs
  have hh := full_displacement hc he.positive (by linarith only [he.displacement.2])
    (R_nn _ _) hl hu
  rw [show a+(r-a) = r by ring] at hh
  exact hh


/-- Four restricted rising-derivative bands suffice at the actual first cut. -/
def FirstRising (T f : ℝ → ℝ) : Prop :=
  ∀ r ∈ Ioo (6.45:ℝ) 15.372, T r-r ∈ Ioo (2.0116:ℝ) 4.3204 →
    f (T r) < 0.24 → 5.075 < T r-leftSignal T r →
      Incoming.Rising f r (T r) 0.39438 0.483

theorem join_from_first_rising (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hj : Junction (R (p.fit T)) x a l) (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hc : Saving.EntryTests a (r-a) (T r-r) (R (p.fit T) (T r)))
    (hy : FirstRising T (R (p.fit T))) :
    Saving.JoinOne T (R (p.fit T)) r := by
  have h2 : p.k^2=0.04 := by rw [hk];norm_num
  obtain ⟨hd,_⟩ := displacement_at_first ht hk hj he hr hs hc
  obtain ⟨_,hl,hu,hw,_⟩ := Saving.first_input ht h2 hj he hr hs
  obtain ⟨h₁,h₂,_,_⟩ := Saving.entry_shape he.start.1 he.positive he.displacement.2 hl hu
    (R_nn _ _) hw hc
  intro _ _ hv _
  exact Incoming.rising_join ht h2 (by linarith only [hd.1]) (by linarith only [hv]) trace_rows.1
    (hy r ⟨h₁,by linarith only [he.start.2,he.distance.2]⟩ hd hc.2.2.1 h₂)

theorem locations_from_packet {f : ℝ → ℝ} (hl : Location.Located f)
    (hc : MainAndOuter f T) : Locations f := by
  obtain ⟨x,a,b,_,l,r,hx,hj,he,_⟩ := hc.2.2
  refine ⟨⟨x,a,hj.pair,(abs_le.mp hx).2,he.start⟩,?_,?_⟩
  · exact fun b a hn hb ha => hl.near b a hn ⟨hb,ha⟩
  intro b z hn
  obtain ⟨h₁,h₂,h₃,_⟩ := hl.outside b z hn
  exact ⟨h₁,h₂,h₃⟩

structure FirstResult (T f : ℝ → ℝ) (a b r : ℝ) : Prop where
  switch : Switch T f a (r-a) b
  first : First T f a (r-a) b
  profile : IncomingData T f r b
  table : IncomingTable T f r b
  enters : Saving.Entered f T a b r
  offset : T r-r ∈ Ioo (2.0116:ℝ) 4.3204
  extent : b-r ∈ Ioo (2.0116:ℝ) 4.765402

theorem arrival_of_rising (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hn : Location.Located (R (p.fit T))) (hm : Locations (R (p.fit T)))
    (hy : FirstRising T (R (p.fit T)))
    (hj : Junction (R (p.fit T)) x a l) (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hc : Saving.EntryTests a (r-a) (T r-r) (R (p.fit T) (T r))) :
    FirstResult T (R (p.fit T)) a b r := by
  have h2 : p.k^2=0.04 := by rw [hk];norm_num
  have hb : b ∈ Ioo (10.134:ℝ) 19.70 :=
    ⟨OuterTrial.successor_above hm he,by linarith only [he.start.2,he.spacing.2]⟩
  have hv : b < 12.92 → R (p.fit T) b < 0.22 := by
    intro h
    apply (hn.vertex b he.incoming.next.2.1).2.2
    rw [abs_of_pos (by linarith only [hb.1] : 0 < b)]
    exact h.le
  have hen := Saving.arrival ht h2 hj he hr hs hv hc (join_from_first_rising ht hk hj he hr hs hc hy)
  have hi := base_step hen hb.1 hb.2
  obtain ⟨hchart,hout⟩ := first_charts ht h2 hj hr he
  obtain ⟨hd,_⟩ := displacement_at_first ht hk hj he hr hs hc
  have hl : a+(r-a)=r := by ring
  refine ⟨?_,?_,hi,incoming_table ht h2 hi,hen,hd,?_⟩
  · refine ⟨he.incoming.next,?_,?_,?_,hi.risk,?_,hout⟩
    · rw [hl]
      exact ⟨by linarith only [he.distance.1],by linarith only [hd.1,hi.offset.1]⟩
    · rw [hl]
      exact he.unique
    · rw [hl]
      exact trace_pair ht h2 he.two
    intro h'
    linarith only [hb.2,h']
  · simp only [First,hl]
    exact ⟨hen.1,hen.2.1,hen.2.2.1,hen.2.2.2.1,hb,l,by linarith only [hj.right.1],hchart⟩
  exact ⟨by linarith only [hd.1,hi.offset.1],by linarith only [hd.2,hen.2.2.2.2.1]⟩

/-- The charge table and the derivative bands are independent inputs.  All
11963 exceptional rows use the existing residual test. -/
theorem first_from_charges (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hn : Location.Located (R (p.fit T))) (hcore : MainAndOuter (R (p.fit T)) T)
    (h₀ : Opening.Entire p) (hy : FirstRising T (R (p.fit T))) :
    FirstExterior T (R (p.fit T)) := by
  have hm := locations_from_packet hn hcore
  obtain ⟨x,a,b,_,l,r,hx,hj,he,_,hr,hs⟩ := hcore.2.2
  have hmin : ∀ y, Center (R (p.fit T)) y → 4 < y → a ≤ y :=
    fun _ hy hw => hj.pair.2.2.2 _ hy ((abs_le.mp hx).2.trans_lt hw)
  have h : FirstResult T (R (p.fit T)) a b r := by
    have h2 : p.k^2=0.04 := by rw [hk];norm_num
    obtain ⟨i,j,t,k,c,cs⟩ := Saving.select_cell ht h2 hj he hr hs hm hn
    apply arrival_of_rising ht hk hn hm hy hj he hr hs
    apply Saving.entry_test c
    intro hs'
    obtain ⟨n,hN,hm'⟩ := Opening.direct_test ht hp hk hj he hr hs h₀ i j t k c cs hs'
    exact Saving.Front.residual_test ht hp h2 he hr hj.cut.2 n hN hm'
  refine ⟨a,he.start,hj.pair.2.1,hmin,(r-a,b),⟨h.switch,h.first,?_⟩,?_⟩
  · change IncomingData _ _ (a+(r-a)) b ∧ IncomingTable _ _ (a+(r-a)) b ∧
      T (a+(r-a))-(a+(r-a)) ∈ Ioo (2.0116:ℝ) 4.3204 ∧
      b-(a+(r-a)) ∈ Ioo (2.0116:ℝ) 4.765402
    rw [show a+(r-a)=r by ring]
    exact ⟨h.profile,h.table,h.offset,h.extent⟩
  rintro ⟨q,c⟩ ⟨hsw,_⟩
  obtain ⟨h₁,h₂⟩ := switch_unique hsw h.switch
  exact Prod.ext h₂ h₁


open OuterTrial.FineGate.Force.Curved.Screen

def NextRising (T f : ℝ → ℝ) : Prop :=
  ∀ r ∈ Icc (12.4:ℝ) 72, T r-r ∈ Icc (1.5:ℝ) 6.1 →
    f (T r) ≤ 0.24 → 4.2 ≤ T r-leftSignal T r →
      Incoming.Rising f r (T r) 0.50850 0.396

theorem start_from_rising (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hn : Location.Located (R (p.fit T))) (hx : LocalRows p)
    (hy : NextRising T (R (p.fit T))) : LocalStart T (R (p.fit T)) := by
  apply start_of_local_rows ht hp hk hn hx
  intro r hr hd hv hj
  exact Incoming.rising_join ht (by rw [hk];norm_num) (by linarith only [hd.1])
    (by linarith only [hv]) trace_rows.2.1 (hy r hr hd hv hj)

end Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
end

open Wits.Gaussian.V14.Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
