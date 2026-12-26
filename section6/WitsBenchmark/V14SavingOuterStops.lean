/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterGate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 3000000
variable {p : Parameters} {T : ℝ → ℝ} {r a q t m L β ξ c : ℝ} {s i j k n : ℕ}

/-- At an earlier artificial cut the left signal is a row minimizer. The
    uniqueness used here holds strictly before q, never at the actual exit. -/
theorem reach_prefix (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ho : Reach T (R (p.fit T)) a q) (hl : 1.2 ≤ t) (hu : t ≤ q) :
    Reach T (R (p.fit T)) a t := by
  rcases hu.eq_or_lt with rfl|hu
  · exact ho
  have hh := (Remote.canonical_policy ht).opt
  rw [hk] at hh
  have hm : Opt 0.04 (R (p.fit T)) (a+t) (leftSignal T (a+t)) :=
    closed_choice (actual ht).diff.continuous (tendsto_id.mono_left nhdsWithin_le_nhds)
      ((mono_choice (by norm_num : (0:ℝ)<0.04) hh).tendsto_nhdsLT (a+t)) (.of_forall hh)
  have he := ho.unique t ⟨by linarith,hu⟩ _ hm
  have sub {x} (hx : x ∈ Icc 0 t) : x ∈ Icc 0 q := ⟨hx.1,hx.2.trans hu.le⟩
  have same {x} (hx : x ∈ Icc 0 t) : sideValue T a t x = sideValue T a q x := by
    rw [sideValue,sideValue,if_neg (hx.2.trans_lt hu).ne]
    split
    · subst x
      exact he
    rfl
  refine ⟨hl,hu.le.trans ho.upper,?_,fun x hx => ho.price x (sub hx),?_,?_⟩
  · intro x hx
    rw [same hx]
    exact ho.slab x (sub hx)
  · intro x hx
    rw [same hx]
    obtain ⟨F,hf,hg,hw,hd,hm'⟩ := ho.regular x (sub hx)
    refine ⟨F,hf,hg,hw,hd,?_⟩
    filter_upwards [hm'] with y hy
    exact fun hy' => hy (sub hy')
  exact fun x hx => ho.unique x ⟨hx.1,hx.2.trans hu⟩

/-- v14 lines 4440–4443. The left endpoint of every earlier q-cell is
    a legal cut, charged at that cell's own upper endpoints. -/
def PrefixOK (p : Parameters) (s j : ℕ) (L ξ c : ℝ) :=
  ∀ n : ℕ, 48 ≤ n → n ≤ j →
    0.04 * leftEffort p (centerLo s+node n) (5*Real.sqrt (0.032*(node n)^2)) ≤
      bill p (centerLo s) (centerHi s) (node n) (node n+0.025) L ξ c

theorem prefix_ok (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hs : s < 124) (ha : a ∈ Icc (centerLo s) (centerHi s))
    (hb : Bands a (a-r) (centerHi s) m L β ξ c) (hj : j ≤ 229) (hj' : node j ≤ q) :
    PrefixOK p s j L ξ c := by
  intro n hn hn'
  have lo : 1.2 ≤ node n := by
    have he : 48 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold node; linarith
  have up : node n + 0.025 ≤ 5.75 := by
    have he : (n:ℝ) ≤ 229 := by exact_mod_cast hn'.trans hj
    unfold node; linarith
  have hnq : node n ≤ q :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn') (by norm_num)) hj'
  have hreach := reach_prefix ht (by rw [hk];norm_num) ho lo hnq
  have hbox : Box a (node n) r (centerLo s) (centerHi s) (node n) (node n+0.025) L ξ c :=
    ⟨ha,end_values hs,⟨le_rfl,by linarith⟩,⟨by linarith,up⟩,hb.range.2,hb.labor,hb.radius⟩
  apply le_trans _ (test_bill ht hk hp hi hreach hbox)
  apply floor_cost hp (add_le_add ha.1 le_rfl) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (0.032:ℝ)*(node n)^2)]
  have hh := (goal_class (a:=a) (R_nn (p.fit T) a)).1
  linarith only [hh]

/-- v14 lines 4445–4447. A non-strict comparison with the bill
    is insufficient for rejection, so the hypothesis is strict. -/
theorem cone_stops_higher {l d budget cost debit : ℝ} {k' : ℕ}
    (hp : p.σ=5) (hr : l ≤ r) (hd : 0 ≤ d)
    (hc : 0.04*d^2 ≤ minPrice i j k)
    (hstop : budget < 0.04 * leftEffort p l d) (hk : k ≤ k')
    (hl : coneMean p r (minPrice i j k') ≤ cost)
    (he : 0 ≤ debit) : budget < cost + debit := by
  have hv : floorV k ≤ floorV k' := div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)
  have hm : minPrice i j k ≤ minPrice i j k' :=
    max_le_max le_rfl (add_le_add hv le_rfl)
  exact hstop.trans_le ((floor_cost hp hr hd (hc.trans hm)).trans
    (hl.trans (le_add_of_nonneg_right he)))

end Wits.Gaussian.V14.Geo.OuterTrial
