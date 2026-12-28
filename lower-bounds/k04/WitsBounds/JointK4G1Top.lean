module
public import WitsBounds.JointK4G1W0
public import WitsBounds.JointK4G1W1
public import WitsBounds.JointK4G1W2
public import WitsBounds.JointK4G1W3
public import WitsBounds.JointK4G1W4
public import WitsBounds.JointK4G1W5
public import WitsBounds.JointK4G1W6
public import WitsBounds.JointK4G1W7
public import WitsBounds.JointK4G1W8
public import WitsBounds.JointK4G1W9
public import WitsBounds.JointK4G1W10
public import WitsBounds.JointK4G1W11
public import WitsBounds.JointK4G1W12
public import WitsBounds.JointK4G1W13
public import WitsBounds.JointK4G1W14
public import WitsBounds.JointK4G1W15
public import WitsBounds.JointK4G1W16
public import WitsBounds.JointK4G1W17
public import WitsBounds.JointK4G1W18
public import WitsBounds.JointK4G1W19
public import WitsBounds.JointK4G1W20
public import WitsBounds.JointK4G1W21
public import WitsBounds.JointK4G1W22
public import WitsBounds.JointK4G1W23
public import WitsBounds.JointK4G1W24
public import WitsBounds.JointK4G1W25
public import WitsBounds.JointK4G1W26
public import WitsBounds.JointK4G1W27
public import WitsBounds.JointK4G1W28
public import WitsBounds.Select44
@[expose] public section
#k4g1vec_layer 56 96
#k4g1vec_layer 55 98
#k4g1vec_layer 54 93
#k4g1vec_layer 53 89
#k4g1vec_layer 52 87
#k4g1vec_layer 51 85
#k4g1vec_layer 50 83
#k4g1vec_layer 49 80
#k4g1vec_layer 48 78
#k4g1vec_layer 47 75
#k4g1vec_layer 46 72
#k4g1vec_layer 45 70
#k4g1vec_layer 44 67
#k4g1vec_layer 43 64
#k4g1vec_layer 42 62
#k4g1vec_layer 41 60
#k4g1vec_layer 40 58
#k4g1vec_layer 39 56
#k4g1vec_layer 38 54
#k4g1vec_layer 37 52
#k4g1vec_layer 36 51
#k4g1vec_layer 35 50
#k4g1vec_layer 34 49
#k4g1vec_layer 33 48
#k4g1vec_layer 32 47
#k4g1vec_layer 31 46
#k4g1vec_layer 30 45
#k4g1vec_layer 29 44
#k4g1vec_layer 28 42
#k4g1vec_layer 27 41
#k4g1vec_layer 26 40
#k4g1vec_layer 25 38
#k4g1vec_layer 24 37
#k4g1vec_layer 23 35
#k4g1vec_layer 22 34
#k4g1vec_layer 21 32
#k4g1vec_layer 20 30
#k4g1vec_layer 19 28
#k4g1vec_layer 18 25
#k4g1vec_layer 17 23
#k4g1vec_layer 16 21
#k4g1vec_layer 15 19
#k4g1vec_layer 14 17
#k4g1vec_layer 13 16
#k4g1vec_layer 12 14
#k4g1vec_layer 11 12
#k4g1vec_layer 10 10
#k4g1vec_layer 9 8
#k4g1vec_layer 8 6
#k4g1vec_layer 7 5
#k4g1vec_layer 6 3
#k4g1vec_layer 5 2
#k4g1vec_layer 4 2
#k4g1vec_layer 3 1
#k4g1vec_layer 2 1
#k4g1vec_layer 1 1
#k4g1vec_layer 0 1
namespace ContactsV3.Row.FewK4G1P0.Fleet.V4
open ContactsV3.Row.Compact4.Vec
theorem allFour : AllY (Q4 0) NT0 := by
  have h := layer57
  have h := layer56 h
  have h := layer55 h
  have h := layer54 h
  have h := layer53 h
  have h := layer52 h
  have h := layer51 h
  have h := layer50 h
  have h := layer49 h
  have h := layer48 h
  have h := layer47 h
  have h := layer46 h
  have h := layer45 h
  have h := layer44 h
  have h := layer43 h
  have h := layer42 h
  have h := layer41 h
  have h := layer40 h
  have h := layer39 h
  have h := layer38 h
  have h := layer37 h
  have h := layer36 h
  have h := layer35 h
  have h := layer34 h
  have h := layer33 h
  have h := layer32 h
  have h := layer31 h
  have h := layer30 h
  have h := layer29 h
  have h := layer28 h
  have h := layer27 h
  have h := layer26 h
  have h := layer25 h
  have h := layer24 h
  have h := layer23 h
  have h := layer22 h
  have h := layer21 h
  have h := layer20 h
  have h := layer19 h
  have h := layer18 h
  have h := layer17 h
  have h := layer16 h
  have h := layer15 h
  have h := layer14 h
  have h := layer13 h
  have h := layer12 h
  have h := layer11 h
  have h := layer10 h
  have h := layer9 h
  have h := layer8 h
  have h := layer7 h
  have h := layer6 h
  have h := layer5 h
  have h := layer4 h
  have h := layer3 h
  have h := layer2 h
  have h := layer1 h
  have h := layer0 h
  exact h
end ContactsV3.Row.FewK4G1P0.Fleet.V4
open Four.Row ContactsV3.Row.Compact4 ContactsV3.Row.Compact4.Vec
namespace ContactsV3.Row.FewK4G1P0.Fleet
theorem compactRoot (xs : List Nat) (p : Four.Row.Legal grid 0 [] xs) :
    45785894141 ≤ ContactsV3.Row.cost grid links 0 [] xs := by
  exact top4 (g := grid) (l := links) (j := 0) (goal := 45785894141)
    (t := _root_.ContactsV3.Row.FewK4G1P0.Fleet.V4.NT0) (fun k => (_root_.ContactsV3.Row.FewK4G1P0.Fleet.V4.allFour k).1.2)
    (by decide +kernel) (by decide +kernel) xs p
end ContactsV3.Row.FewK4G1P0.Fleet
namespace ContactsV3.Row.FewK4G1P12.Fleet
theorem compactRoot (xs : List Nat) (p : Four.Row.Legal grid 0 [] xs) :
    45753557200 ≤ ContactsV3.Row.cost grid links 0 [] xs := by
  exact top4 (g := grid) (l := links) (j := 1) (goal := 45753557200)
    (t := _root_.ContactsV3.Row.FewK4G1P0.Fleet.V4.NT0) (fun k => (_root_.ContactsV3.Row.FewK4G1P0.Fleet.V4.allFour k).2.1.2)
    (by decide +kernel) (by decide +kernel) xs p
end ContactsV3.Row.FewK4G1P12.Fleet
