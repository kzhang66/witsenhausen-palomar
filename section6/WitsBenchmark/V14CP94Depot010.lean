/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot009
public import WitsBenchmark.V14CP94Depot007_T
public import WitsBenchmark.V14CP94Depot006
public import WitsBenchmark.V14SavingPurePieces

@[expose] public section

/- V14NewRapidNumeric -/
section

/-! The remaining numerical task.  All table keys are natural numbers.
For each fixed key there is only one source interval, observation weight,
trial shift and padding.  Both free costs in Necessary are eliminated. -/
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Finset
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ} {next : Bool}

def broad (s b : ℕ) := 37 ≤ s ∨ 28 ≤ s ∧ 108 ≤ width b ∨ 19 ≤ s ∧ 146 ≤ width b
def wide (s b : ℕ) := 37 ≤ s ∨ 26 ≤ s ∧ 108 ≤ width b ∨ 16 ≤ s ∧ 146 ≤ width b

private theorem p94_102_wide_of (h : wide s b) : WideEnough s ((width b:ℝ)/40) := by
  rcases h with h|⟨h,hw⟩|⟨h,hw⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h,by linarith only [show (108:ℝ) ≤ width b by exact_mod_cast hw]⟩)
  exact Or.inr (Or.inr ⟨h,by linarith only [show (146:ℝ) ≤ width b by exact_mod_cast hw]⟩)

private theorem p94_102_broad_of (h : broad s b) : Broad s ((width b:ℝ)/40) := by
  rcases h with h|⟨h,hw⟩|⟨h,hw⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h,by linarith only [show (108:ℝ) ≤ width b by exact_mod_cast hw]⟩)
  exact Or.inr (Or.inr ⟨h,by linarith only [show (146:ℝ) ≤ width b by exact_mod_cast hw]⟩)

def short (s i j k : ℕ) :=
  32 ≤ s ∧ s < 58 ∧ 119 ≤ j ∧ j ≤ 153 ∧ 13 ≤ k ∧ k < 22 ∧
  i < j+100 ∧ 2838 ≤ 50*s+5*i ∧
  (40 ≤ s → 124 ≤ j ∧ 15 ≤ k) ∧ (45 ≤ s → 130 ≤ j) ∧
  (50 ≤ s → 137 ≤ j ∧ 17 ≤ k) ∧ (55 ≤ s → 142 ≤ j)

def filterKey (next : Bool) (s b i j k : ℕ) :=
  (wide s b → 93 ≤ j) ∧
  (s < 40 → i=190 → j=113 → 23 ≤ k) ∧
  (if next then
    (broad s b → Position (stride s) (separation s) i j) ∧ (22 ≤ k ∨ short s i j k)
   else broad s b → 27 ≤ k)

instance (next : Bool) (s b i j k : ℕ) : Decidable (filterKey next s b i j k) := by
  unfold filterKey broad wide Position short
  cases next <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance

def riskStart (next : Bool) (s b i j : ℕ) :=
  max (lo next s i j) (rowFeeThreshold94 s i j (width b) b)

def unpaid (p : Parameters) (next : Bool) (s b i j k : ℕ) :=
    ∀ y v, ¬ Necessary p next s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b) y v

def Numeric (p : Parameters) (next : Bool) :=
  ∀ s < 124, ∀ b ∈ bands s,
  ∀ j ∈ Ico (max (firstJ s) (lowerJ next s)) (min (endJ s) (Calc.Ray.stop s)),
  ∀ i ∈ Ico 101 (min 480 (j+225)),
  ∀ k ∈ Ico (riskStart next s b i j) (RayCap.last next s i j),
    (filterKey next s b i j k ∨ s < 30 ∧ 27*j+lengthMilli s i ≤ 27*(i+1)) →
    ¬ Settle.Checks p next s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b)

theorem remaining_iff_numeric (hp : p.σ=5) : Remaining p next ↔ Numeric p next := by
  constructor
  · intro h s hs b hb j hj i hi k hk _ h₀
    obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    obtain ⟨hk,hk'⟩ := mem_Ico.mp hk
    have he := (band_iff s i j k next).mpr
      ⟨mem_Ico.mpr ⟨(max_le_iff.mp hj).1,(lt_min_iff.mp hj').1⟩,
        mem_Ico.mpr ⟨hi,(lt_min_iff.mp hi').1⟩,
        mem_Ico.mpr ⟨(max_le_iff.mp hk).1,hk'.trans_le RayCap.last_le⟩⟩
    obtain ⟨y,v,hn⟩ := Settle.restore h₀
    exact h s hs i j k he.1 he.2 _ _ _ _ _ (pack hb) y v hn
  intro h
  apply (FineGate.blocks_iff.symm.trans (Aligned.blocks_iff hp)).mpr
  intro s hs j hj i hi _ m L β ξ c hc k hk hr hd _ y v hn
  obtain ⟨b,hb,rfl,rfl,rfl,rfl,rfl⟩ := unpack hc
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
  obtain ⟨hk,hk'⟩ := mem_Ico.mp hk
  have h₀ : lo next s i j ≤ Profile.start next s i j :=
    (le_max_left (lo next s i j) (Sharp.cut s i j)).trans
      (le_max_left (Sharp.start next s i j) (Profile.lower s i j))
  have h₁ := threshold_le (b:=b) hp (width_lt s b) le_rfl rfl hn
  have h₂ : k < RayCap.last next s i j := by
    dsimp only [RayCap.last]
    split
    · rename_i ht
      refine lt_min hk' (lt_of_not_ge fun hm => ?_)
      exact RayCap.closed hp hc ht hm (next:=next) (g:=k+1) k
        (mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_self k⟩) y v hn
    exact hk'
  have hD := Calc.Ray.upper_displacement hp hc hn
  have hstop := Calc.Ray.restrict hp hc hn
  refine h s hs b hb j (mem_Ico.mpr ⟨max_le hj hr.1,lt_min hj' hstop⟩)
    i (mem_Ico.mpr ⟨hi,lt_min hi' hD⟩) k
    (mem_Ico.mpr ⟨max_le (h₀.trans hk) h₁,h₂⟩) ?_ (Settle.eliminate hn)
  by_cases hL : 27*(i+1) < 27*j+lengthMilli s i
  swap
  · have ha : s < 30 := lt_of_not_ge fun he => hL (Calc.Ray.late_length hp hc he hn)
    exact Or.inr ⟨ha,le_of_not_gt hL⟩
  refine Or.inl ⟨fun hw => hr.2.2.2 (p94_102_wide_of hw),hr.2.1,?_⟩
  cases next with
  | false =>
    change Broad s ((width b:ℝ)/40) → 27 ≤ k ∨ Far s i j k at hd
    intro hb'
    rcases hd (p94_102_broad_of hb') with h₃|⟨_,_,h₃,_⟩
    · exact h₃
    omega
  | true =>
    change (Broad s ((width b:ℝ)/40) → Position (stride s) (separation s) i j) ∧ _ at hd
    refine ⟨fun hb => hd.1 (p94_102_broad_of hb),?_⟩
    rcases le_or_gt 22 k with ht|ht
    · exact Or.inl ht
    have bad : firstOK i j k ∧ ¬ secondOK s i j k :=
      ((band_iff s i j k true).mpr ⟨mem_Ico.mpr ⟨hj,hj'⟩,mem_Ico.mpr ⟨hi,hi'⟩,
        mem_Ico.mpr ⟨h₀.trans hk,hk'⟩⟩).2
    have hs' : i < j+100 := by
      by_contra! he
      exact bad.2 ⟨ht,by intro;omega,hL⟩
    have hg : 2838 ≤ 50*s+5*i := by
      by_contra! he
      exact bad.2 ⟨ht,fun _ => he,hL⟩
    have hw := Tight.narrow hp hc bad.1.2.1 bad.1.2.2.1 hs' hg ht hn
    exact Or.inr ⟨hw.low,hw.high,hw.start,hw.stop,hw.risk,hw.risk',hw.short,hw.guard,
      hw.band40,hw.band45,hw.band50,hw.band55⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidTables -/
section

/-! Discharge the remaining short-center length inequalities. -/
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {next : Bool}

def Tables (p : Parameters) (next : Bool) :=
  ∀ s < 124, ∀ b ∈ bands s,
  ∀ j ∈ Ico (max (firstJ s) (lowerJ next s)) (min (endJ s) (Calc.Ray.stop s)),
  ∀ i ∈ Ico 101 (min 480 (j+225)), 27*(i+1) < 27*j+lengthMilli s i →
  ∀ k ∈ Ico (riskStart next s b i j) (RayCap.last next s i j),
    filterKey next s b i j k → unpaid p next s b i j k

theorem remaining_iff_tables (hp : p.σ=5) : Remaining p next ↔ Tables p next := by
  constructor
  · intro h s hs b hb j hj i hi _ k hk _
    obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    obtain ⟨hk,hk'⟩ := mem_Ico.mp hk
    have he := (band_iff s i j k next).mpr
      ⟨mem_Ico.mpr ⟨(max_le_iff.mp hj).1,(lt_min_iff.mp hj').1⟩,
        mem_Ico.mpr ⟨hi,(lt_min_iff.mp hi').1⟩,
        mem_Ico.mpr ⟨(max_le_iff.mp hk).1,hk'.trans_le RayCap.last_le⟩⟩
    exact h s hs i j k he.1 he.2 _ _ _ _ _ (pack hb)
  intro h
  apply (remaining_iff_numeric hp).mpr
  intro s hs b hb j hj i hi k hk hf he
  obtain ⟨y,v,hn⟩ := Settle.restore he
  have hl := Calc.Ray.length_limit hp (pack hb) hn
  have hw := hf.resolve_right (fun ht => not_le.mpr hl ht.2)
  exact h s hs b hb j hj i hi hl k hk hw y v hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidFee -/
section

/-! Single-band cone bound and fee. Compare one integer with the
sum of trial costs at multiplier 1, independent of the risk index.
Use every eligible observation cell at the actual weight. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Fee
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 15000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z t : ℕ} {β : ℝ} {next : Bool}
section
variable {a b : ℝ}

/-- Positive-part square increments are bounded by the increments of
the full square when the displacement is nonnegative. -/
theorem step {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : a ≤ b) :
    leftPiece b x ≤ leftPiece a x + (b^2-a^2) := by
  unfold leftPiece
  rcases le_total x a with he|he
  · rw [max_eq_left (sub_nonneg.mpr (he.trans h)),max_eq_left (sub_nonneg.mpr he)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) hx]
  rw [max_eq_right (sub_nonpos.mpr he)]
  have hb := pow_le_pow_left₀ ha h 2
  rcases le_total x b with he'|he'
  · rw [max_eq_left (sub_nonneg.mpr he')]
    have hc := pow_le_pow_left₀ ha he 2
    linarith only [hc,mul_nonneg (sub_nonneg.mpr he') hx]
  rw [max_eq_right (sub_nonpos.mpr he')]
  linarith only [hb]

theorem growth (hp : p.σ=5) (u : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    leftEffort p u b ≤ leftEffort p u a + (b^2-a^2) := by
  have hh : (∫ x in Ioi u, leftPiece b (x-u) ∂p.source) ≤
      ∫ x in Ioi u, leftPiece a (x-u) + (b^2-a^2) ∂p.source := by
    apply setIntegral_mono_on (left_integrable p u b).integrableOn
      ((left_integrable p u a).add (integrable_const (b^2-a^2))).integrableOn measurableSet_Ioi
    intro x hx
    exact step (sub_nonneg.mpr (le_of_lt hx)) ha h
  rw [integral_add (left_integrable p u a).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul] at hh
  rw [←trial_left hp u ha,←trial_left hp u (ha.trans h),conditional_formula,conditional_formula,
    div_le_iff₀ (tpos p u),add_mul,div_mul_cancel₀ _ (tpos p u).ne',mul_comm (b^2-a^2),tail]
  exact hh

theorem cone_growth (hp : p.σ=5) (u : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    coneMean p u b ≤ coneMean p u a + (b-a) := by
  have he := growth hp u (show 0 ≤ 5*sqrt a by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))
  rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt (ha.trans h)] at he
  rw [cone_cost_mean hp,cone_cost_mean hp]
  linarith only [he]

end
variable {b : ℕ}

def atom (z l t : ℕ) : ℕ :=
  3989 * ar ((t+1)^2) * Sharp.share z (l-10) t / (1000000*unit)

private theorem p94_104_scale {x t q u : ℝ} (hu : 0 < u) (hh : x * (1000000 * u) ≤ 3989*q*t) :
    100*(x/u) ≤ 0.3989*(q/u)*(t/u) := by
  rw [←mul_div_assoc,←mul_div_assoc (0.3989:ℝ),div_mul_div_comm]
  rw [div_le_div_iff₀ hu (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh hu.le]

theorem single (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (atom z (i+b) t) ≤ feeRect (Sharp.trialM z) (baseP i β+0.05) 1 t / 100 := by
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * Sharp.share z (i+b-10) t) (1000000*unit)
  push_cast at he
  apply le_trans (p94_104_scale unit_pos he)
  have hy : |-edge (t+1)| ≤ tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  have hs := Sharp.share_lower (Aligned.matched (t:=t) hi hw hz)
  have hw₁ := bell_floor hy
  unfold feeRect
  dsimp only
  rw [one_mul,add_comm _ (1:ℝ)]
  exact mul_le_mul hw₁ hs (val_nonneg _) (gaussianPDFReal_nonneg ..)

def score (z l : ℕ) := block (fun t => atom z l t) (80+Aligned.count l)

private theorem p94_104_add_one (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]

theorem score_le (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (score z (i+b)) ≤ feeRows (Sharp.trialM z) β 1 i (Aligned.count (i+b)) := by
  apply p94_104_add_one (80+Aligned.count (i+b)) (fun t => atom z (i+b) t)
    (fun t => feeRect (Sharp.trialM z) (baseP i β+0.05) 1 (0+t)/100)
  intro t _
  rw [Nat.zero_add]
  exact single hi hw hz

private theorem p94_104_clear {x a b t u : ℝ} (hu : 0 < u)
    (h : u*(x^2+250000) ≤ 625*(u*a^2+b^2*t)) :
    0.04*(x/1000)^2 + 0.01 ≤ 0.04*(a/40)^2 + (b/200)^2*(t/u) := by
  field_simp
  linarith only [h]

def len (s b : ℕ) := if b=5 then 2700 else if b=7 then 3650 else Calc.length (Calc.start s+250)
def delta (b : ℕ) := if b=5 then 250 else if b=7 then 150 else 0
def cap (s b j : ℕ) := Calc.RayCap.sample s j (len s b) (delta b)

theorem cap_cost (hp : p.σ=5) {u : ℝ} (ht : cap s b j < 10000)
    (hs : 0.04*(Calc.pt (cap s b j))^2 ≤ u) :
    budget p s j (span s b) (shift b) (pad b) < coneMean p (centerLo s+node j) u := by
  have hx : delta b ≤ 250 := by unfold delta; split_ifs <;> decide
  have hc : pad b ∈ Icc (0:ℝ) 0.46 := by unfold pad; split_ifs <;> norm_num
  have hl : Calc.pt (len s b) = span s b := by
    unfold len span
    split_ifs
    · norm_num [Calc.pt]
    · norm_num [Calc.pt]
    rw [Calc.pt_length,Calc.pt_high]
  have hd : Calc.pt (delta b) = shift b := by
    unfold delta shift
    split_ifs <;> norm_num [Calc.pt]
  have he := Calc.RayCap.sample_cost (s:=s) (j:=j) (L:=len s b) hp hx hc le_rfl ht hs
  rw [hl,hd] at he
  exact he

def last (next : Bool) (s b i j : ℕ) :=
  if cap s b j < 10000 then min (hi next s i j) (RayCap.boundary (cap s b j) i j)
  else hi next s i j

theorem last_le : last next s b i j ≤ hi next s i j := by
  unfold last
  split
  · exact min_le_left _ _
  exact le_rfl

theorem closed (hp : p.σ=5) (hk : last next s b i j ≤ k) (hk' : k < hi next s i j) :
    ∀ y v, ¬ Necessary p next s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b) y v := by
  intro y v hn
  unfold last at hk
  split at hk
  · rename_i ht
    have hw := (min_le_iff.mp hk).resolve_left (not_le.mpr hk')
    have hc := cap_cost hp ht (RayCap.price hw)
    rw [cone_cost_mean hp] at hc
    have hb : y+v ≤ budget p s j (span s b) (shift b) (pad b) := hn.trial
    linarith only [hc,hb,hn.nonneg,hn.cone]
  exact not_le.mpr hk' hk

def Discard (s b i j : ℕ) : Prop :=
  cap s b j < 10000 ∧ 0 < power s j (width b) ∧
  unit*((cap s b j)^2+250000) ≤
    625*(unit*(base i j)^2+(spanGap i j)^2*score (power s j (width b)) (i+b))

instance (s b i j : ℕ) : Decidable (Discard s b i j) := by
  unfold Discard
  infer_instance

theorem fee_le (h : Discard s b i j) (hi : 101 ≤ i) (hj : j ≤ 229) :
    0.04*(Calc.pt (cap s b j))^2 + 0.01 ≤ minEffort i j +
      (gapFloor i j)^2 * val (score (power s j (width b)) (i+b)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr h.2.2
  push_cast at hh
  refine (p94_104_clear unit_pos hh).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (RayCap.distance i j) 2) (by norm_num))
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (span_lower hi hj) 2) (val_nonneg _))

theorem power_mass (hp : p.σ=5) (hz : 0 < power s j (width b)) :
    Sharp.trialM (power s j (width b)) ≤ floorProb p s j ((width b:ℝ)/40) := by
  dsimp only [power] at hz ⊢
  split
  · rename_i h
    exact Lift.mass hp (width_lt s b) le_rfl h
  rename_i h
  rw [if_neg h] at hz
  exact (Nat.lt_irrefl 0 hz).elim

/-- At multiplier 1 the unit price of increasing the cone parameter
cancels the change of risk index. One comparison covers every k. -/
theorem failed (hp : p.σ=5) (hi : 101 ≤ i) (hj : j ≤ 229)
    (h : Discard s b i j) (k : ℕ) :
    Failed p s i j k (k+1) ((width b:ℝ)/40) (span s b) ((b:ℝ)/40) (shift b) (pad b) := by
  let v := 0.04*(Calc.pt (cap s b j))^2
  rcases le_total v (minPrice i j k) with hv|hv
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [charge,←cone_cost_mean hp]
    exact cap_cost hp h.1 hv
  have hz := h.2.1
  refine Or.inr (Or.inr (Or.inr ⟨Sharp.trialM (power s j (width b)),1,Aligned.count (i+b),
    power_mass hp hz,Sharp.trialM_pos hz,Aligned.usable hi rfl,by norm_num,Or.inr ?_⟩))
  have hs := score_le (b:=b) hi rfl hz
  have hf := (fee_le h hi hj).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (sq_nonneg _)))
  have hg : floorV (k+1) = floorV k + 0.01 := by unfold floorV;push_cast;ring
  have hm : floorV k + minEffort i j ≤ minPrice i j k := le_max_right _ _
  have hx := cone_growth hp (centerLo s+node j) (minPrice_nn i j k) hv
  rw [charge,←cone_cost_mean hp]
  apply (cap_cost hp h.1 (le_refl v)).trans_le
  change v + 0.01 ≤ _ at hf
  linarith only [hf,hx,hg,hm]

theorem excluding (hp : p.σ=5) (h : Discard s b i j) (k : ℕ) :
    ∀ y v, ¬ Necessary p next s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b) y v := by
  intro y v hn
  exact reject hp (failed hp hn.indices.2.1 hn.indices.2.2.2.2.1 h k)
    (Finset.mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_self k⟩) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Fee

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewRapidAudit -/
section

/-! Exact reformulation of the two remaining passes. Each key fixes
the center, weight, distance, displacement and risk cell. Neither
a policy nor free row cost or debit variables occur in the checks. -/
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {next : Bool}

def Audit (p : Parameters) (next : Bool) :=
  ∀ s < 124, ∀ b ∈ bands s,
  ∀ j ∈ Ico (max (firstJ s) (lowerJ next s)) (min (endJ s) (Calc.Ray.stop s)),
  ∀ i ∈ Ico 101 (min 480 (j+225)), 27*(i+1) < 27*j+lengthMilli s i →
    ¬ Fee.Discard s b i j →
  ∀ k ∈ Ico (riskStart next s b i j) (Fee.last next s b i j), filterKey next s b i j k →
    ¬ Settle.Checks p next s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b)

theorem remaining_iff_audit (hp : p.σ=5) : Remaining p next ↔ Audit p next := by
  constructor
  · intro h s hs b hb j hj i hi _ _ k hk _ he
    obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    obtain ⟨hk,hk'⟩ := mem_Ico.mp hk
    have hc := (band_iff s i j k next).mpr
      ⟨mem_Ico.mpr ⟨(max_le_iff.mp hj).1,(lt_min_iff.mp hj').1⟩,
        mem_Ico.mpr ⟨hi,(lt_min_iff.mp hi').1⟩,
        mem_Ico.mpr ⟨(max_le_iff.mp hk).1,hk'.trans_le Fee.last_le⟩⟩
    obtain ⟨y,v,hn⟩ := Settle.restore he
    exact h s hs i j k hc.1 hc.2 _ _ _ _ _ (pack hb) y v hn
  intro h
  apply (remaining_iff_tables hp).mpr
  intro s hs b hb j hj i hi hL k hk hf y v hn
  obtain ⟨hk,hk'⟩ := mem_Ico.mp hk
  have hD : ¬ Fee.Discard s b i j := fun h₀ => Fee.excluding hp h₀ k y v hn
  have hu : k < Fee.last next s b i j :=
    lt_of_not_ge fun h₀ => Fee.closed hp h₀ (hk'.trans_le RayCap.last_le) y v hn
  exact h s hs b hb j hj i hi hL hD k (mem_Ico.mpr ⟨hk,hu⟩) hf (Settle.eliminate hn)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewRapidPrices -/
section

/-! Use positive rational multipliers B/A, including all six powers of
two selected by the trial. The same integer bound also works for other
positive rational multipliers. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Prices
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 17000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z t b A B o : ℕ} {β : ℝ} {next : Bool}

def share (A B o : ℕ) := A*o*unit/(B*unit + A*o)

theorem share_le {P : ℝ} (hB : 0 < B) (h : val o ≤ P) :
    val (share A B o) ≤ (A:ℝ)*P/(B+A*P) := by
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hp := (val_nonneg o).trans h
  have hu := unit_pos
  have hc := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) A)
  have hh : 0 ≤ (A:ℝ)*val o := mul_nonneg (Nat.cast_nonneg _) (val_nonneg _)
  refine le_trans ?_ (show (A:ℝ)*val o/(B+A*val o) ≤ A*P/(B+A*P) from ?_)
  · have hm := lower_div (A*o*unit) (B*unit+A*o)
    push_cast at hm
    have he : (B:ℝ)+A*((o:ℝ)/unit) = (B*unit+A*o)/(unit:ℝ) := by
      rw [add_div,mul_div_cancel_right₀ _ hu.ne',mul_div_assoc]
    unfold val share
    rw [he,←mul_div_assoc,div_div_div_cancel_right₀ hu.ne',div_le_div_iff₀ hu (by positivity)]
    exact hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc hB'.le]

def atom (A B z l t : ℕ) : ℕ :=
  3989 * ar ((t+1)^2) * share A B (Sharp.odds z (l-10) t) / (1000000*unit)

private theorem p94_106_scale {x t q u : ℝ} (hu : 0 < u) (hh : x * (1000000 * u) ≤ 3989*q*t) :
    100*(x/u) ≤ 0.3989*(q/u)*(t/u) := by
  rw [←mul_div_assoc,←mul_div_assoc (0.3989:ℝ),div_mul_div_comm]
  rw [div_le_div_iff₀ hu (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh hu.le]

private theorem p94_106_ratio {a b P c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ P)
    (he : 100*x ≤ c*(a*P/(b+a*P))) :
    b*x ≤ a*(c*(b/a*P/(P+b/a))/100) := by
  have h₁ : a*(b/a*P/(P+b/a)) = b*(a*P/(b+a*P)) := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left he hb.le,congrArg (fun y => c*y) h₁]

theorem single (hA : 0 < A) (hB : 0 < B) (hi : 101 ≤ i)
    (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    (B:ℝ)*val (atom A B z (i+b) t) ≤
      A*(feeRect (Sharp.trialM z) (baseP i β+0.05) (B/A) t / 100) := by
  have hm := Aligned.matched (t:=t) hi hw hz
  have hs := share_le (A:=A) hB hm
  have he := lower_div
    (3989 * ar ((t+1)^2) * share A B (Sharp.odds z (i+b-10) t)) (1000000*unit)
  push_cast at he
  have hy : |-edge (t+1)| ≤ tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  have hr := mul_le_mul (bell_floor hy) hs (val_nonneg _) (gaussianPDFReal_nonneg ..)
  exact p94_106_ratio (by exact_mod_cast hA) (by exact_mod_cast hB) ((val_nonneg _).trans hm)
    ((p94_106_scale unit_pos he).trans hr)

def score (A B z l : ℕ) := block (fun t => atom A B z l t) (80+Aligned.count l)

private theorem p94_106_add_one (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, (B:ℝ)*val (f u) ≤ A*g u) :
    (B:ℝ)*val (block f n) ≤ A*∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change (B:ℝ)*val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div,mul_add]

theorem score_le (hA : 0 < A) (hB : 0 < B) (hi : 101 ≤ i)
    (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    (B:ℝ)*val (score A B z (i+b)) ≤
      A*feeRows (Sharp.trialM z) β (B/A) i (Aligned.count (i+b)) := by
  apply p94_106_add_one (80+Aligned.count (i+b)) (fun t => atom A B z (i+b) t)
    (fun t => feeRect (Sharp.trialM z) (baseP i β+0.05) (B/A) (0+t)/100)
  intro t _
  rw [Nat.zero_add]
  exact single hA hB hi hw hz

def test (A B t z b i j k : ℕ) : Prop :=
  unit*(A*t^2+B*250000*(k+1)) ≤
    625*(unit*(A*(base i j)^2+400*A*k)+B*(spanGap i j)^2*score A B z (i+b))

instance (A B t z b i j k : ℕ) : Decidable (test A B t z b i j k) := by
  unfold test
  infer_instance

private theorem p94_106_clear {x a b t u A B k : ℝ} (hu : 0 < u)
    (h : u*(A*x^2+B*250000*(k+1)) ≤ 625*(u*(A*a^2+400*A*k)+B*b^2*t)) :
    A*(0.04*(x/1000)^2) + B*((k+1)/100) ≤
      A*(k/100+0.04*(a/40)^2) + (b/200)^2*(B*(t/u)) := by
  rw [←mul_div_assoc B t u,←mul_div_assoc _ (B*t) u,←sub_le_iff_le_add',le_div_iff₀ hu]
  linarith only [h]

theorem allowance (hA : 0 < A) (hB : 0 < B) (hi : 101 ≤ i)
    (hj : j ≤ 229) (hw : β=(b:ℝ)/40) (hz : 0 < z) (ht : test A B t z b i j k) :
    0.04*(Calc.pt t)^2 + (B:ℝ)/A*floorV (k+1) ≤ minPrice i j k +
      (gapFloor i j)^2*feeRows (Sharp.trialM z) β (B/A) i (Aligned.count (i+b)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at hh
  have h₁ : 0.04*((base i j:ℝ)/40)^2 ≤ minEffort i j :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (RayCap.distance i j) 2) (by norm_num)
  have h₂ : floorV k + 0.04*((base i j:ℝ)/40)^2 ≤ minPrice i j k :=
    (add_le_add le_rfl h₁).trans (le_max_right _ _)
  have h₃ := mul_le_mul (pow_le_pow_left₀ (by positivity) (span_lower hi hj) 2)
    (score_le hA hB hi hw hz) (mul_nonneg (Nat.cast_nonneg _) (val_nonneg _)) (sq_nonneg _)
  have h₄ := (p94_106_clear unit_pos hh).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)) h₃)
  have ha : 0 < (A:ℝ) := by exact_mod_cast hA
  rw [div_mul_eq_mul_div,←le_sub_iff_add_le',div_le_iff₀ ha]
  unfold floorV
  push_cast
  unfold Calc.pt
  linarith only [h₄]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Prices

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewRapidTests -/
section

/-! Apply a rational fee multiplier to the entire numerical reduction.
The finite list is the six multipliers in Appendix E.10. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Prices
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b A B : ℕ} {next : Bool}

def Discard (A B s b i j k : ℕ) : Prop :=
  0 < A ∧ 0 < B ∧ Fee.cap s b j < 10000 ∧ 0 < power s j (width b) ∧
  test A B (Fee.cap s b j) (power s j (width b)) b i j k

instance (A B s b i j k : ℕ) : Decidable (Discard A B s b i j k) := by
  unfold Discard
  infer_instance

theorem failed (hp : p.σ=5) (hi : 101 ≤ i) (hj : j ≤ 229)
    (h : Discard A B s b i j k) :
    Failed p s i j k (k+1) ((width b:ℝ)/40) (span s b) ((b:ℝ)/40) (shift b) (pad b) := by
  obtain ⟨hA,hB,ht,hz,h₀⟩ := h
  let v := 0.04*(Calc.pt (Fee.cap s b j))^2
  rcases le_total v (minPrice i j k) with hv|hv
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [charge,←cone_cost_mean hp]
    exact Fee.cap_cost hp ht hv
  refine Or.inr (Or.inr (Or.inr ⟨Sharp.trialM (power s j (width b)),(B:ℝ)/A,Aligned.count (i+b),
    Fee.power_mass hp hz,Sharp.trialM_pos hz,Aligned.usable hi rfl,by positivity,Or.inr ?_⟩))
  have hf := allowance hA hB hi hj rfl hz h₀
  have hx := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) hv
  rw [charge,←cone_cost_mean hp]
  apply (Fee.cap_cost hp ht (le_refl v)).trans_le
  change v + _ ≤ _ at hf
  linarith only [hf,hx]

theorem reject_test (hp : p.σ=5) (h : Discard A B s b i j k) :
    ¬ Settle.Checks p next s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b) := by
  intro he
  obtain ⟨_,_,hn⟩ := Settle.restore he
  exact reject hp (failed hp hn.indices.2.1 hn.indices.2.2.2.2.1 h)
    (mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_self k⟩) hn

def multipliers : List (ℕ × ℕ) := [(16,1),(8,1),(4,1),(2,1),(1,1),(1,2)]

def selected (s b i j k : ℕ) : Prop :=
  ∀ q ∈ multipliers, ¬ Discard q.1 q.2 s b i j k

instance (s b i j k : ℕ) : Decidable (selected s b i j k) := by
  unfold selected
  infer_instance

def Grid (p : Parameters) (next : Bool) :=
  ∀ s < 124, ∀ b ∈ bands s,
  ∀ j ∈ Ico (max (firstJ s) (lowerJ next s)) (min (endJ s) (Calc.Ray.stop s)),
  ∀ i ∈ Ico 101 (min 480 (j+225)), 27*(i+1) < 27*j+lengthMilli s i →
  ∀ k ∈ Ico (riskStart next s b i j) (Fee.last next s b i j), filterKey next s b i j k →
    selected s b i j k →
    ¬ Settle.Checks p next s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b)

theorem remaining_iff_grid (hp : p.σ=5) : Remaining p next ↔ Grid p next := by
  constructor
  · intro h s hs b hb j hj i hi hL k hk _ _ he
    obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    obtain ⟨hk,hk'⟩ := mem_Ico.mp hk
    have hc := (band_iff s i j k next).mpr
      ⟨mem_Ico.mpr ⟨(max_le_iff.mp hj).1,(lt_min_iff.mp hj').1⟩,
        mem_Ico.mpr ⟨hi,(lt_min_iff.mp hi').1⟩,
        mem_Ico.mpr ⟨(max_le_iff.mp hk).1,hk'.trans_le Fee.last_le⟩⟩
    obtain ⟨y,v,hn⟩ := Settle.restore he
    exact h s hs i j k hc.1 hc.2 _ _ _ _ _ (pack hb) y v hn
  intro h
  apply (remaining_iff_audit hp).mpr
  intro s hs b hb j hj i hi hL _ k hk hf he
  exact h s hs b hb j hj i hi hL k hk hf (fun _ _ hd => reject_test hp hd he) he

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Prices

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewRapidFirstQuote -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rapid
set_option maxHeartbeats 30000000
set_option maxRecDepth 38000
set_option Elab.async false
private theorem p94_108_trial0 : blockTotal (blockTerm 65 67523562036997439488 615) 123 = 4605230206821756974642792472950 := by decide +kernel
private theorem p94_108_trial1 : blockTotal (fun x => (blockTerm 65 67523562036997439488 615) (123+x)) 123 = 63437584683917360998650439023454 := by decide +kernel
private theorem p94_108_trial2 : blockTotal (fun x => (blockTerm 65 67523562036997439488 615) (246+x)) 123 = 603320491753513046109468764789190 := by decide +kernel
private theorem p94_108_trial3 : blockTotal (fun x => (blockTerm 65 67523562036997439488 615) (369+x)) 123 = 3757089233184023219277270501757586 := by decide +kernel
private theorem p94_108_trial4 : blockTotal (fun x => (blockTerm 65 67523562036997439488 615) (492+x)) 123 = 5596787851795692861372132387543199 := by decide +kernel
theorem trial : blockTotal (blockTerm 65 67523562036997439488 615) 615 = 10025240391623968244732164885586379 := by
  rw [stitch (blockTerm 65 67523562036997439488 615) 492 123,
    stitch (blockTerm 65 67523562036997439488 615) 369 123,
    stitch (blockTerm 65 67523562036997439488 615) 246 123,
    stitch (blockTerm 65 67523562036997439488 615) 123 123,
    p94_108_trial0,
    p94_108_trial1,
    p94_108_trial2,
    p94_108_trial3,
    p94_108_trial4]
private theorem p94_108_first0 : blockTotal (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) 125 = 135099320696010452411445854526805653887067058634041872782414 := by decide +kernel
private theorem p94_108_first1 : blockTotal (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (125+x)) 125 = 3441351284226913640258895234273677911464090540912683668683055 := by decide +kernel
private theorem p94_108_first2 : blockTotal (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (250+x)) 125 = 63129543632516054937171368914628758819830281233373545626213205 := by decide +kernel
private theorem p94_108_first3 : blockTotal (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (375+x)) 125 = 891992321207446852609559134166523408525598468914986613158146380 := by decide +kernel
private theorem p94_108_first4 : blockTotal (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (500+x)) 125 = 12852460941675717845627707566539805590923173765373799886990552210 := by decide +kernel
private theorem p94_108_first5 : blockTotal (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (625+x)) 125 = 41625662531434106085727659138999961631081565632136005399176764695 := by decide +kernel
private theorem p94_108_first6 : blockTotal (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (750+x)) 125 = 2250729382489584349214166170926783795727738475698582433426464116 := by decide +kernel
private theorem p94_108_first7 : blockTotal (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (875+x)) 125 = 62542830982962712535614684160566145584864476347243078028669732 := by decide +kernel
theorem first : blockTotal (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) 1000 = 57750094002027256824744548404797069814228122257303537681948275807 := by
  rw [stitch (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) 875 125,
    stitch (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) 750 125,
    stitch (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) 625 125,
    stitch (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) 500 125,
    stitch (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) 375 125,
    stitch (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) 250 125,
    stitch (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) 125 125,
    p94_108_first0,
    p94_108_first1,
    p94_108_first2,
    p94_108_first3,
    p94_108_first4,
    p94_108_first5,
    p94_108_first6,
    p94_108_first7]

end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rapid
open Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- V14NewRapidQuoteLow -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rapid
set_option maxHeartbeats 30000000
set_option maxRecDepth 38000
set_option Elab.async false
private theorem p94_109_qlo0 : blockTotal (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) 125 = 1193975461565722200556179243286118617379914101922320034123698 := by decide +kernel
private theorem p94_109_qlo1 : blockTotal (fun x => (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) (125+x)) 125 = 15560247967815802924708354551266538483530269876440460588910 := by decide +kernel
private theorem p94_109_qlo2 : blockTotal (fun x => (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) (250+x)) 125 = 137982919426171110904211698093253940696824528685546865896 := by decide +kernel
private theorem p94_109_qlo3 : blockTotal (fun x => (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) (375+x)) 125 = 832102212838202928348971691606544977679838837379944690 := by decide +kernel
theorem qlo : blockTotal (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) 500 = 1209674524555177012794720158507170016349118876166283421523194 := by
  rw [stitch (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) 375 125,
    stitch (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) 250 125,
    stitch (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) 125 125,
    p94_109_qlo0,
    p94_109_qlo1,
    p94_109_qlo2,
    p94_109_qlo3]

end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rapid
open Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- V14NewRapidQuoteHigh -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rapid
set_option maxHeartbeats 30000000
set_option maxRecDepth 38000
set_option Elab.async false
private theorem p94_110_qhi0 : blockTotal (fun x => (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) (500+x)) 125 = 3410767662286407075957008572687987638705438456926814 := by decide +kernel
private theorem p94_110_qhi1 : blockTotal (fun x => (fun x => (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) (500+x)) (125+x)) 125 = 9498531690268968773578177177812284498878011210547 := by decide +kernel
private theorem p94_110_qhi2 : blockTotal (fun x => (fun x => (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) (500+x)) (250+x)) 125 = 17964619511462603348835258685297451982213733641 := by decide +kernel
private theorem p94_110_qhi3 : blockTotal (fun x => (fun x => (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) (500+x)) (375+x)) 125 = 23072521155528307862851971441880949671248924 := by decide +kernel
theorem qhi : blockTotal (fun x => (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) (500+x)) 500 = 3420284181668708662862243447976456662537248353119926 := by
  rw [stitch (fun x => (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) (500+x)) 375 125,
    stitch (fun x => (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) (500+x)) 250 125,
    stitch (fun x => (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) (500+x)) 125 125,
    p94_110_qhi0,
    p94_110_qhi1,
    p94_110_qhi2,
    p94_110_qhi3]

end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rapid
open Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- V14NewRapidSecondQuote -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rapid
theorem second : blockTotal (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) 1000 = 1209674527975461194463428821369413464325575538703531774643120 := by
  rw [stitch (fun x => (spread 65 830103483316929792 34 649 (fun _ => (615,67523562036997439488))) (1000+x)) 500 500,qlo,qhi]

end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rapid
open Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- V14NewRapidWitness -/
section

/-! The p94_112_trial comparison and the two halves of the observation sum
are each kernel-checked in small, independent blocks. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000
set_option Elab.async false

def seed65 : Quote :=
  ⟨65,49,34,830103483316929792,133169359788677648,649,341,63,67523562036997439488⟩

private theorem p94_112_trial_from_total {m k w h v : ℕ}
    (ht : blockTotal (blockTerm m w h) h = v) (hv : 2*(k+1)*Acc.Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv

private theorem p94_112_price_from_parts {m l p j cut : ℕ} {f : ℕ → ℕ × ℕ} {x y : ℕ}
    (hl : lowEnough l j cut)
    (hx : blockTotal (spread m l j cut f) 1000 = x)
    (hy : blockTotal (fun i => spread m l j cut f (1000+i)) 1000 = y)
    (hf : fits p j (x+y)) : Priced m l p j cut f := by
  refine ⟨hl,?_⟩
  rw [stitch (spread m l j cut f) 1000 1000,hx,hy]
  exact hf

private theorem p94_112_pricing :
    Priced 65 830103483316929792 133169359788677648 34 649 (fun _ => (615,67523562036997439488)) :=
  p94_112_price_from_parts (m:=65) (l:=830103483316929792) (p:=133169359788677648) (j:=34) (cut:=649)
    (f:=fun _ => (615,67523562036997439488))
    (by decide +kernel) Saving.Hard.Price.Acc.Rapid.first Saving.Hard.Price.Acc.Rapid.second
    (by decide +kernel)

private theorem p94_112_trial : trialOK 65 49 67523562036997439488 615 :=
  p94_112_trial_from_total (k:=49) Saving.Hard.Price.Acc.Rapid.trial (by decide +kernel)

private theorem p94_112_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

theorem seed65_ok : Good seed65 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_112_use_entries (q:=seed65) (h:=615) (by decide +kernel) p94_112_trial p94_112_pricing⟩

variable {p : Parameters} {s i j k : ℕ} {next : Bool}
variable {m L β ξ c y w : ℝ}

def cut (next : Bool) (s i j k : ℕ) := Hit seed65 next s i j k (extra seed65 (width i j))

instance (next : Bool) (s i j k : ℕ) : Decidable (cut next s i j k) := by
  unfold cut
  infer_instance

theorem exclude_cut (hp : p.σ=5) (hh : cut next s i j k) :
    ¬ Necessary p next s i j k m L β ξ c y w :=
  reject hp seed65_ok hh

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end

/- V14NewRapidFinal -/
section

/-! Finite keys for the numerical tests. All key filters are
decidable by natural-number computation. The final predicate on each
surviving key retains every real inequality in Settle.Checks. -/
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Finset
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ} {next : Bool}

def Key (next : Bool) (s b i j k : ℕ) : Prop :=
  s < 124 ∧ b ∈ bands s ∧
  j ∈ Ico (max (firstJ s) (lowerJ next s)) (min (endJ s) (Calc.Ray.stop s)) ∧
  i ∈ Ico 101 (min 480 (j+225)) ∧ 27*(i+1) < 27*j+lengthMilli s i ∧
  k ∈ Ico (riskStart next s b i j) (Fee.last next s b i j) ∧ filterKey next s b i j k ∧
  Prices.selected s b i j k ∧ ¬ Gain.Rapid.cut next s i j k

instance (next : Bool) (s b i j k : ℕ) : Decidable (Key next s b i j k) := by
  unfold Key
  infer_instance

def check (p : Parameters) (next : Bool) (s b i j k : ℕ) : Prop :=
  Settle.Checks p next s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40) (shift b) (pad b)

def Final (p : Parameters) (next : Bool) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 160),
    Key next s b i j k → ¬ check p next s b i j k

theorem remaining_iff_final (hp : p.σ=5) : Remaining p next ↔ Final p next := by
  rw [Prices.remaining_iff_grid hp]
  constructor
  · intro h s b i j k he
    obtain ⟨hs,hb,hj,hi,hL,hk,hf,ht,_⟩ := he
    exact h s hs b hb j hj i hi hL k hk hf ht
  intro h s hs b hb j hj i hi hL k hk hf ht he
  have hb' : b < 11 := by
    unfold bands at hb
    split_ifs at hb <;> simp at hb <;> omega
  have hi' := (lt_min_iff.mp (mem_Ico.mp hi).2).1
  have hj' := Nat.lt_succ_of_le he.indices.2.2.2.2.1
  have hk' := he.indices.2.2.2.2.2
  have hc : ¬ Gain.Rapid.cut next s i j k := by
    intro h₀
    obtain ⟨_,_,hn⟩ := Settle.restore he
    exact Gain.Rapid.exclude_cut hp h₀ hn
  exact h ⟨s,hs⟩ ⟨b,hb'⟩ ⟨i,hi'⟩ ⟨j,hj'⟩ ⟨k,hk'⟩
    ⟨hs,hb,hj,hi,hL,hk,hf,ht,hc⟩ he

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen

open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end

/- V14NewAtlasRisk -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k b : ℕ}
namespace Screen

theorem above (hp : p.σ=5) (hg : Key true s b i j k) (hn : check p true s b i j k) :
    22 ≤ k := by
  obtain ⟨_,hb,_,_,_,_,hf,_⟩ := hg
  have he := hf.2.2
  rw [if_pos rfl] at he
  rcases he.2 with hk|⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩
  · exact hk
  obtain ⟨_,_,hh⟩ := Settle.restore hn
  exact (Tight.Short.no_window hp (pack hb)
    ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ hh).elim

theorem below (hg : Key true s b i j k) : k < 27 := by
  have hh := (Finset.mem_Ico.mp hg.2.2.2.2.2.1).2.trans_le Fee.last_le
  unfold FineGate.hi at hh
  rw [if_pos rfl] at hh
  exact ((one i j k).mpr (lt_min_iff.mp hh).2).2.2.2.2

def High (p : Parameters) : Prop :=
  ∀ (s : Fin 124) (b : Fin 11) (i : Fin 480) (j : Fin 230) (k : Fin 5),
    Key true s b i j (22+k.val) → ¬ check p true s b i j (22+k.val)

theorem remaining_iff_high (hp : p.σ=5) : Remaining p true ↔ High p := by
  rw [remaining_iff_final hp]
  constructor
  · exact fun h s b i j k => h s b i j ⟨22+k.val,by omega⟩
  intro h s b i j k hg hn
  have hl := above hp hg hn
  have hu := below hg
  have hh := h s b i j ⟨k.val-22,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hl] at hh
  exact hh hg hn

end Screen
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end
end
