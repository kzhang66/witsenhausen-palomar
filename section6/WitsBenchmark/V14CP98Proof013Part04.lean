/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof013Part03

@[expose] public section

/- V14FitPathAnchorAll -/
section

namespace Wits.Gaussian.V14.FitPath.Anchor
set_option maxHeartbeats 6000000
set_option maxRecDepth 3400
set_option Elab.async false

private theorem c98_2447_in_range (d : Fin 93) : Supported (102+d.val) (rates (102+d.val)) := by
  fin_cases d
  · exact rate102
  · exact rate103
  · exact rate104
  · exact rate105
  · exact rate106
  · exact rate107
  · exact rate108
  · exact rate109
  · exact rate110
  · exact rate111
  · exact rate112
  · exact rate113
  · exact rate114
  · exact rate115
  · exact rate116
  · exact rate117
  · exact rate118
  · exact rate119
  · exact rate120
  · exact rate121
  · exact rate122
  · exact rate123
  · exact rate124
  · exact rate125
  · exact rate126
  · exact rate127
  · exact rate128
  · exact rate129
  · exact rate130
  · exact rate131
  · exact rate132
  · exact rate133
  · exact rate134
  · exact rate135
  · exact rate136
  · exact rate137
  · exact rate138
  · exact rate139
  · exact rate140
  · exact rate141
  · exact rate142
  · exact rate143
  · exact rate144
  · exact rate145
  · exact rate146
  · exact rate147
  · exact rate148
  · exact rate149
  · exact rate150
  · exact rate151
  · exact rate152
  · exact rate153
  · exact rate154
  · exact rate155
  · exact rate156
  · exact rate157
  · exact rate158
  · exact rate159
  · exact rate160
  · exact rate161
  · exact rate162
  · exact rate163
  · exact rate164
  · exact rate165
  · exact rate166
  · exact rate167
  · exact rate168
  · exact rate169
  · exact rate170
  · exact rate171
  · exact rate172
  · exact rate173
  · exact rate174
  · exact rate175
  · exact rate176
  · exact rate177
  · exact rate178
  · exact rate179
  · exact rate180
  · exact rate181
  · exact rate182
  · exact rate183
  · exact rate184
  · exact rate185
  · exact rate186
  · exact rate187
  · exact rate188
  · exact rate189
  · exact rate190
  · exact rate191
  · exact rate192
  · exact rate193
  · exact rate194

theorem guaranteed (s : ℕ) (r : Fin 19) : fee s r.val ≤ Local.Table.mixedEntry s (16+r.val) := by
  unfold fee
  split
  next h =>
    have h₁ := c98_2447_in_range ⟨s-102,by omega⟩
    dsimp only at h₁
    rw [show 102+(s-102)=s by omega] at h₁
    exact h₁ r
  exact Nat.zero_le _

end Wits.Gaussian.V14.FitPath.Anchor
end

/- V14FitPathAffineDone -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem mixed_edges : DG ∧ GD := apply_rates Anchor.guaranteed rate_checks

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14ChainDuplexSpacing -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem spacing : ∀ a b : Fin 19, ∀ r : Fin 27,
    Cutoff.cutoff (88+r.val) ≤ 1000000*(17+a.val+(17+b.val)) →
      115 ≤ 88+r.val+shift a+shift b := by decide +kernel

theorem indices (hl : legal (redAt i j) (redAt k t))
    (hs : coord (redAt k t) - coord (redAt i j) < 200) :
    i.val+115 ≤ k.val+shift j+shift t := by
  have hd := hl.1
  have hc := (hl.2 hs).1
  let s := (k.val:ℤ)-600-((i.val:ℤ)-600)
  change Cutoff.cutoff s.toNat ≤ 1000000*(17+j.val+(17+t.val)) at hc
  change 88 ≤ (k.val:ℤ)-600-((i.val:ℤ)-600) at hd
  by_cases h : i.val+115 ≤ k.val
  · omega
  have he : s.toNat = 88+(k.val-i.val-88) := by unfold s;omega
  rw [he] at hc
  have hp := spacing j t ⟨k.val-i.val-88,by omega⟩ hc
  dsimp only at hp
  omega

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexFirst -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem beginning : ∀ t : Fin 19, ∀ r : Fin 14,
    let x := 101 + r.val - shift t
    100*coarseRaw x t + credit (inIndex x t) + 30000 ≤
      100*bias + remain (1200-x) t + 100*own x t := by decide +kernel

theorem due_early (hp : 101 ≤ k.val + shift t) (hc : k.val+shift t < 115) :
    (credit (inIndex k.val t):ℤ)+30000 ≤ right100 potential (redAt k t) := by
  have h := beginning t ⟨k.val+shift t-101,by omega⟩
  dsimp only at h
  rw [show 101+(k.val+shift t-101)-shift t=k.val by omega] at h
  rw [right100,redCost,price,money]
  have ht := opening_bound k t
  omega

theorem due_general (hs : site k.val t) (hp : 101 ≤ k.val + shift t)
    (hh : ¬(k.val = 135 ∧ t.val = 0)) :
    (credit (inIndex k.val t):ℤ)+30000 ≤ right100 potential (redAt k t) := by
  rcases lt_or_ge (k.val+shift t) 115 with h | h
  · exact due_early hp h
  exact (due_in hs).2 hh h

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexFringe -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem exception_price (hi : i.val ≤ 34) (j : Fin 19) :
    1184268 ≤ shortFee (redAt i j) (redAt 135 0) := by
  let E := Finset.Icc (-500:ℤ) (-466)
  have he : E ⊆ betweenSet (redAt i j) (redAt 135 0) := by
    intro z hz
    rw [betweenSet,Finset.mem_Ioo]
    change (i.val:ℤ)-600+0 < z ∧ z < -465
    rw [Finset.mem_Icc] at hz
    omega
  change 1184268 ≤ twoD (redAt i j) (redAt 135 0) j 0
  unfold twoD
  apply le_trans _ (Finset.sum_le_sum_of_subset he)
  rw [←tranche]
  apply Finset.sum_le_sum
  intro z hz
  rw [Finset.mem_Icc] at hz
  refine le_min ?_ le_rfl
  have h1 : 35000000 ≤ profileInt 16 60 := by decide +kernel
  have h2 := (Pool.Shield.profile_order j 60).2
  change profileInt 16 60 ≤ profileInt (16+j.val) 60 at h2
  have h3 := profile_rises (r:=16+j.val) (by omega)
    (show 60 ≤ (z-coord (redAt i j)).natAbs by
      change 60 ≤ (z-((i.val:ℤ)-600)).natAbs;omega)
  unfold lowNat dUnit
  rw [min_eq_right (h1.trans (h2.trans h3))]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (min_le_right ..))

theorem reflect_mirror (i : Fin 1201) (j : Fin 19) :
    mirror (redAt i j) = redAt (reflect i) j := rfl

theorem critical_start (hs : site i.val j) (hp : i.val ≤ 20+shift j) :
    0 ≤ potential (redAt i j) + (shortFee (redAt i j) (redAt 135 0):ℤ) +
      redCost potential (redAt 135 0) := by
  have hn := (hs.2.2.2.2 hp).1
  have h := shift_max j
  have he := exception_price (i:=i) (by omega) j
  rw [money,redCost,price,show own (135:Fin 1201).val 0 = 50486 by decide +kernel,
    show potential (redAt 135 0) = 1234754 by decide +kernel]
  omega

theorem critical_end (hs : site (1200-k.val) t) (hp : 1200-k.val ≤ 20+shift t) :
    0 ≤ potential (redAt 1065 0) + (shortFee (redAt 1065 0) (redAt k t):ℤ) +
      redCost potential (redAt k t) := by
  have hn := (hs.2.2.2.2 hp).2
  rw [show 1200-(1200-k.val)=k.val by omega] at hn
  have h := shift_max t
  have he := exception_price (i:=reflect k) (by unfold reflect;dsimp only;omega) t
  rw [←short_flip,reflect_mirror k,show mirror (redAt 1065 0) = redAt 135 0 from rfl,
    show potential (redAt 1065 0) = 16578642597 by decide +kernel,redCost,money]
  omega

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexPairs -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem overlap (i k : Fin 1201) (j t : Fin 19)
    (hs : coord (redAt k t)-coord (redAt i j) < 200) :
    closing (redAt i j) + opening (redAt k t) ≤
    3499781991720 + 100 * (shortFee (redAt i j) (redAt k t):ℤ) + 20000 := by
  have h := Envelope.Red.overlap (redAt i j) (redAt k t) j t
  rw [standard_total] at h
  change closing (redAt i j) + opening (redAt k t) ≤ 3499781991720 +
    (100 * (shortFee (redAt i j) (redAt k t):ℤ) +
    (betweenSet (redAt i j) (redAt k t)).card * (100:ℤ)) at h
  rw [betweenSet,Int.card_Ioo] at h
  have ht := surrounding (redAt i j)
  have hv := surrounding (redAt k t)
  omega

theorem ordered (h : i.val+115 ≤ k.val+shift j+shift t) :
    outIndex i.val j ≤ inIndex k.val t ∧ inIndex k.val t ≤ 1214 := by
  have ha := shift_max t
  unfold inIndex outIndex
  omega

theorem ordinary (hu : site i.val j) (hv : site k.val t) (hr : site (1200-k.val) t)
    (h : i.val+115 ≤ k.val+shift j+shift t)
    (hs : coord (redAt k t)-coord (redAt i j) < 200) :
    0 ≤ potential (redAt i j) + (shortFee (redAt i j) (redAt k t):ℤ) +
      redCost potential (redAt k t) := by
  by_cases h1 : i.val = 1065 ∧ j.val = 0
  · have hi : i = 1065 := Fin.ext h1.1
    have hj : j = 0 := Fin.ext h1.2
    subst i j
    apply critical_end hr
    change 1065+115 ≤ k.val+0+shift t at h
    omega
  by_cases h2 : k.val = 135 ∧ t.val = 0
  · have hk : k = 135 := Fin.ext h2.1
    have ht : t = 0 := Fin.ext h2.2
    subst k t
    apply critical_start hu
    change i.val+115 ≤ 135+shift j+0 at h
    omega
  have hc := shift_max j
  have ha := (due_out hu).2.2.2 h1
  have hb := due_general hv (by omega) h2
  have hd := credit_mono (ordered h).1 (ordered h).2
  have he := overlap i k j t hs
  unfold left100 at ha
  unfold right100 at hb
  omega

theorem reserve (hu : site i.val j) (hv : site k.val t)
    (h : i.val+115 ≤ k.val+shift j+shift t)
    (hs : coord (redAt k t)-coord (redAt i j) < 200) :
    0 ≤ potential (redAt i j) + (shortFee (redAt i j) (redAt k t):ℤ) +
      (potential (mirror (redAt k t)) - edgeTarget (redAt i j) (redAt k t)) := by
  have hx := (due_out hu).2.2.1
  have hy := due_reverse hv
  have he := overlap i k j t hs
  have hw := marked_levels i j k t
  unfold left100 at hx
  unfold reverse100 at hy
  split at hw
  · rename_i hh
    have ht := hy.2 hh.2
    have hm := credit_mono (show outIndex i.val j ≤ min (inIndex k.val t) 744 from
      le_min (ordered h).1 (by unfold outIndex;omega)) (by omega)
    omega
  have ht := credit_mono (ordered h).1 (ordered h).2
  omega

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexComplete -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem coarse_pairs : DD := by
  intro u v hl hs hu hv
  obtain ⟨i,j,rfl⟩ := grey hu
  obtain ⟨k,t,rfl⟩ := grey hv
  have hp := indices hl hs
  have ho := ordinary (every i j) (every k t) (every (reflect k) t) hp hs
  have hr := reserve (every i j) (every k t) hp hs
  unfold smallTest complement
  omega

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end
