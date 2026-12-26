/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHShare

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open Saving.Hard.Price.Acc
set_option maxHeartbeats 80000000
set_option maxRecDepth 12000
set_option Elab.async false

/-- Integer hundredths of risk forced by the overlapping binary experiment. -/
def levy (i : Nat) : Nat :=
  (if i < 173 then (if i < 147 then (if i < 128 then (if i < 109 then 30 else (if i < 121 then 29 else 28)) else (if i < 139 then (if i < 134 then 27 else 26) else (if i < 143 then 25 else 24))) else (if i < 161 then (if i < 155 then (if i < 151 then 23 else 22) else (if i < 158 then 21 else 20)) else (if i < 167 then (if i < 164 then 19 else 18) else (if i < 170 then 17 else 16)))) else (if i < 192 then (if i < 183 then (if i < 178 then (if i < 175 then 15 else 14) else (if i < 180 then 13 else 12)) else (if i < 187 then (if i < 185 then 11 else 10) else (if i < 189 then 9 else 8))) else (if i < 205 then (if i < 197 then (if i < 195 then 7 else 6) else (if i < 201 then 5 else 4)) else (if i < 216 then (if i < 209 then 3 else 2) else (if i < 227 then 1 else 0)))))


def table (i : Nat) :=
  ∀ b : Fin 6, 2*(5*i/2+b.val) < 5*(i+2) → levy i * 10000000 + 1 ≤ credit 22 (5*i/2+b.val)
instance (i : Nat) : Decidable (table i) := by unfold table; infer_instance
private theorem edge101 : ∀ v : Fin 7, table (101+v.val) := by decide +kernel
private theorem edge108 : ∀ v : Fin 7, table (108+v.val) := by decide +kernel
private theorem edge115 : ∀ v : Fin 7, table (115+v.val) := by decide +kernel
private theorem edge122 : ∀ v : Fin 7, table (122+v.val) := by decide +kernel
private theorem edge129 : ∀ v : Fin 7, table (129+v.val) := by decide +kernel
private theorem edge136 : ∀ v : Fin 7, table (136+v.val) := by decide +kernel
private theorem edge143 : ∀ v : Fin 7, table (143+v.val) := by decide +kernel
private theorem edge150 : ∀ v : Fin 7, table (150+v.val) := by decide +kernel
private theorem edge157 : ∀ v : Fin 7, table (157+v.val) := by decide +kernel
private theorem edge164 : ∀ v : Fin 7, table (164+v.val) := by decide +kernel
private theorem edge171 : ∀ v : Fin 7, table (171+v.val) := by decide +kernel
private theorem edge178 : ∀ v : Fin 7, table (178+v.val) := by decide +kernel
private theorem edge185 : ∀ v : Fin 7, table (185+v.val) := by decide +kernel
private theorem edge192 : ∀ v : Fin 7, table (192+v.val) := by decide +kernel
private theorem edge199 : ∀ v : Fin 7, table (199+v.val) := by decide +kernel
private theorem edge206 : ∀ v : Fin 7, table (206+v.val) := by decide +kernel
private theorem edge213 : ∀ v : Fin 7, table (213+v.val) := by decide +kernel
private theorem edge220 : ∀ v : Fin 7, table (220+v.val) := by decide +kernel

theorem checked {i : Nat} (hi : 101 ≤ i) (hu : i < 227) : table i := by
  by_cases h101 : i < 108
  · have h : table (101+(i-101)) := edge101 ⟨i-101,by omega⟩
    rwa [Nat.add_sub_of_le (show 101 ≤ i by omega)] at h
  by_cases h108 : i < 115
  · have h : table (108+(i-108)) := edge108 ⟨i-108,by omega⟩
    rwa [Nat.add_sub_of_le (show 108 ≤ i by omega)] at h
  by_cases h115 : i < 122
  · have h : table (115+(i-115)) := edge115 ⟨i-115,by omega⟩
    rwa [Nat.add_sub_of_le (show 115 ≤ i by omega)] at h
  by_cases h122 : i < 129
  · have h : table (122+(i-122)) := edge122 ⟨i-122,by omega⟩
    rwa [Nat.add_sub_of_le (show 122 ≤ i by omega)] at h
  by_cases h129 : i < 136
  · have h : table (129+(i-129)) := edge129 ⟨i-129,by omega⟩
    rwa [Nat.add_sub_of_le (show 129 ≤ i by omega)] at h
  by_cases h136 : i < 143
  · have h : table (136+(i-136)) := edge136 ⟨i-136,by omega⟩
    rwa [Nat.add_sub_of_le (show 136 ≤ i by omega)] at h
  by_cases h143 : i < 150
  · have h : table (143+(i-143)) := edge143 ⟨i-143,by omega⟩
    rwa [Nat.add_sub_of_le (show 143 ≤ i by omega)] at h
  by_cases h150 : i < 157
  · have h : table (150+(i-150)) := edge150 ⟨i-150,by omega⟩
    rwa [Nat.add_sub_of_le (show 150 ≤ i by omega)] at h
  by_cases h157 : i < 164
  · have h : table (157+(i-157)) := edge157 ⟨i-157,by omega⟩
    rwa [Nat.add_sub_of_le (show 157 ≤ i by omega)] at h
  by_cases h164 : i < 171
  · have h : table (164+(i-164)) := edge164 ⟨i-164,by omega⟩
    rwa [Nat.add_sub_of_le (show 164 ≤ i by omega)] at h
  by_cases h171 : i < 178
  · have h : table (171+(i-171)) := edge171 ⟨i-171,by omega⟩
    rwa [Nat.add_sub_of_le (show 171 ≤ i by omega)] at h
  by_cases h178 : i < 185
  · have h : table (178+(i-178)) := edge178 ⟨i-178,by omega⟩
    rwa [Nat.add_sub_of_le (show 178 ≤ i by omega)] at h
  by_cases h185 : i < 192
  · have h : table (185+(i-185)) := edge185 ⟨i-185,by omega⟩
    rwa [Nat.add_sub_of_le (show 185 ≤ i by omega)] at h
  by_cases h192 : i < 199
  · have h : table (192+(i-192)) := edge192 ⟨i-192,by omega⟩
    rwa [Nat.add_sub_of_le (show 192 ≤ i by omega)] at h
  by_cases h199 : i < 206
  · have h : table (199+(i-199)) := edge199 ⟨i-199,by omega⟩
    rwa [Nat.add_sub_of_le (show 199 ≤ i by omega)] at h
  by_cases h206 : i < 213
  · have h : table (206+(i-206)) := edge206 ⟨i-206,by omega⟩
    rwa [Nat.add_sub_of_le (show 206 ≤ i by omega)] at h
  by_cases h213 : i < 220
  · have h : table (213+(i-213)) := edge213 ⟨i-213,by omega⟩
    rwa [Nat.add_sub_of_le (show 213 ≤ i by omega)] at h
  have h : table (220+(i-220)) := edge220 ⟨i-220,by omega⟩
  rwa [Nat.add_sub_of_le (show 220 ≤ i by omega)] at h

theorem terminal {i : Nat} (hi : 227 ≤ i) : levy i = 0 := by
  unfold levy
  
  all_goals repeat' first | split | omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
