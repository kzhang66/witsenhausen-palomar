/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RefHalfData
public import WitsBenchmark.PracBlockOrigin0
public import WitsBenchmark.PracBlockResult

@[expose] public section

noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block.Half
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
set_option Elab.async false
set_option exponentiation.threshold 1600

private theorem west_snoc {ps : List Head} {ls : List ℕ} {h : Head} {a : ℕ}
    (hp : WestAll ps 87361 ls) (hq : West h 87361 a) :
    WestAll (ps ++ [h]) 87361 (ls ++ [a]) := by
  unfold WestAll at hp ⊢
  induction hp with
  | nil => exact .cons hq .nil
  | cons h₁ _ ih => exact .cons h₁ ih

private theorem west_mirror {ps : List Head} {ls : List ℕ} (hp : EastAll ps 87360 ls) :
    WestAll (ps.map refl).reverse 87361 ls.reverse := by
  unfold EastAll at hp
  induction hp with
  | nil => exact .nil
  | @cons p a qs bs he _ ih =>
    simp only [List.map_cons,List.reverse_cons]
    apply west_snoc ih
    change 87361 < 174721 - p.1 → a = walk p.2.2.2 (174721 - p.1 - 87361)
    intro hh
    rw [show 174721-p.1-87361=87360-p.1 by omega]
    exact he (by omega)

theorem half_and_center :
    Answers basis0 0 87360 halfD halfE halfP ∧ Answers basis0 87360 1 midD midE midP := by
  have hw := packed_heads all_reference inner_reference
  rw [basis_Ref] at hw
  have hl : basis0.length ≤ 864 := by rw [length_Ref]
  have hg := segment_valid hw.1 hl half_segment
  have hs : EastAll basis0 0 (List.replicate 864 0) := by
    have h := start_east basis0
    rwa [length_Ref] at h
  have he := hg.2.1 hs
  have hh := west_mirror he
  rw [exact_table] at hh
  have hc := block_sound hw.1 hl center_check
  exact ⟨hg.2.2.2 hs (hc.2.1 hh),hc.2.2 he hh⟩

def signed (ps : List Head) (t k : ℕ) : ℤ :=
  (ps.map fun h => (atCol h t : ℤ) * ((h.2.1 : ℤ) - offset)^k).sum

theorem signed_step (h : Head) (ps : List Head) (t k : ℕ) :
    signed (h::ps) t k =
      (atCol h t : ℤ) * ((h.2.1 : ℤ)-offset)^k + signed ps t k := by
  simp only [signed,List.map_cons,List.sum_cons]

theorem shifted_moments (ps : List Head) (t : ℕ) :
    signed ps t 0 = (lev ps t 0 : ℤ) ∧
    signed ps t 1 = (lev ps t 1 : ℤ)-offset*(lev ps t 0 : ℤ) ∧
    signed ps t 2 = (lev ps t 2 : ℤ)+offset*(offset*(lev ps t 0 : ℤ))-2*offset*(lev ps t 1 : ℤ) := by
  induction ps with
  | nil => simp [signed,lev]
  | cons p ps ih =>
    simp only [signed_step,lev_step,ih.1,ih.2.1,ih.2.2,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    refine ⟨?_,?_,?_⟩ <;> ring

theorem as_moments (ps : List Head) (t : ℕ) :
    (totalD ps t : ℤ) = signed ps t 0 ∧
    (totalE ps t : ℤ) = signed ps t 2 ∧
    (totalP ps t : ℤ) = signed ps t 1 ^ 2 / signed ps t 0 := by
  obtain ⟨hd,hf,hs⟩ := shifted_moments ps t
  refine ⟨hd.symm,?_,?_⟩
  · have hn : 0 ≤ signed ps t 2 := by
      clear hd hf hs
      induction ps with
      | nil => simp [signed]
      | cons p ps ih => rw [signed_step];exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) ih
    rw [hs,sub_nonneg] at hn
    have hl : 2*offset*lev ps t 1 ≤ lev ps t 2+offset*(offset*lev ps t 0) := by exact_mod_cast hn
    rw [totalE,sec,Int.natCast_sub hl,hs]
    push_cast
    rfl
  · unfold totalP project
    dsimp only
    rw [Int.natCast_ediv,Nat.cast_mul,square_mag,Nat.cast_mul,hf,hd]

set_option backward.isDefEq.respectTransparency false in
theorem reflected_weight (p : Head) (hp : p.1 ≤ 174721) (t : ℕ) (ht : t ≤ 174720) :
    atCol (refl p) (174720-t) = atCol p t := by
  unfold atCol
  dsimp only [refl]
  by_cases h : t < p.1
  · rw [if_neg (by omega),if_pos h,show 174720-t-(174721-p.1)=p.1-1-t by omega]
  · rw [if_pos (by omega),if_neg h,show 174721-p.1-1-(174720-t)=t-p.1 by omega]

theorem reflected_signal (p : Head) (hp : p.2.1 < 2*offset) :
    ((refl p).2.1 : ℤ) - offset = -((p.2.1 : ℤ)-offset)-1 := by
  change ((2*offset-1-p.2.1:ℕ):ℤ) - offset = _
  omega

theorem reflected_moments (ps : List Head)
    (hp : ∀ p ∈ ps, p.1 ≤ 174721 ∧ p.2.1 < 2*offset) (t : ℕ) (ht : t ≤ 174720) :
    signed (ps.map refl) (174720-t) 0 = signed ps t 0 ∧
    signed (ps.map refl) (174720-t) 1 = -signed ps t 1 - signed ps t 0 ∧
    signed (ps.map refl) (174720-t) 2 = signed ps t 2 + (2*signed ps t 1 + signed ps t 0) := by
  induction ps with
  | nil => simp [signed]
  | cons p ps ih =>
    have hb := hp p List.mem_cons_self
    obtain ⟨h0,h1,h2⟩ := ih fun p h => hp p (List.mem_cons_of_mem _ h)
    simp only [List.map_cons,signed_step,reflected_weight p hb.1 t ht,
      reflected_signal p hb.2,h0,h1,h2]
    refine ⟨?_,?_,?_⟩ <;> ring

theorem symmetric_moments (t : ℕ) (ht : t ≤ 174720) :
    signed basis0 (174720-t) 0 = signed basis0 t 0 ∧
    signed basis0 (174720-t) 1 = -signed basis0 t 1 - signed basis0 t 0 ∧
    signed basis0 (174720-t) 2 = signed basis0 t 2 + (2*signed basis0 t 1 + signed basis0 t 0) := by
  have hr (t k : ℕ) : signed (basis0.map refl) t k = signed basis0 t k := by
    calc
      _ = signed (basis0.map refl).reverse t k := by
        simp only [signed,List.map_reverse,List.sum_reverse]
      _ = _ := by rw [exact_table]
  have he := reflected_moments basis0 (fun p h => of_decide_eq_true (List.all_eq_true.mp bounded p h)) t ht
  simp only [hr] at he
  exact he

theorem mean_at_zero {ps : List Head} {t : ℕ} (hz : signed ps t 0 = 0) : signed ps t 1 = 0 := by
  have hn (ls : List Head) : 0 ≤ signed ls t 0 := by rw [← (as_moments ls t).1]; positivity
  induction ps with
  | nil => simp [signed]
  | cons p ps ih =>
    rw [signed_step,pow_zero,mul_one] at hz
    have ht := hn ps
    have hp : (atCol p t : ℤ) = 0 := by omega
    rw [signed_step,hp,zero_mul,zero_add,ih (by omega)]

def difference (t : ℕ) : ℤ := (totalE basis0 t : ℤ) - totalP basis0 t

theorem invariance (t : ℕ) (ht : t ≤ 174720) :
    totalD basis0 (174720-t) = totalD basis0 t ∧ difference (174720-t) = difference t := by
  obtain ⟨h0,h1,h2⟩ := symmetric_moments t ht
  constructor
  · apply Int.ofNat_inj.mp
    rw [(as_moments _ _).1,(as_moments _ t).1,h0]
  simp only [difference, (as_moments basis0 _).2.1,(as_moments basis0 _).2.2,h0,h1,h2]
  by_cases hd : signed basis0 t 0 = 0
  · rw [mean_at_zero hd,hd]
    simp
  rw [show (-signed basis0 t 1 - signed basis0 t 0)^2 =
        signed basis0 t 1^2 + (2*signed basis0 t 1 + signed basis0 t 0) * signed basis0 t 0 by ring,
      Int.add_mul_ediv_right _ _ hd]
  ring

end Wits.Gaussian.Reference.Rule.Block.Half
