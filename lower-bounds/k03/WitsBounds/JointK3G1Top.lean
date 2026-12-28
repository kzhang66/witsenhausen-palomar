module
public import WitsBounds.JointK3G1W0
public import WitsBounds.JointK3G1W1
public import WitsBounds.JointK3G1W2
public import WitsBounds.JointK3G1W3
public import WitsBounds.JointK3G1W4
public import WitsBounds.JointK3G1W5
public import WitsBounds.JointK3G1W6
public import WitsBounds.JointK3G1W7
public import WitsBounds.JointK3G1W8
public import WitsBounds.JointK3G1W9
public import WitsBounds.JointK3G1W10
public import WitsBounds.JointK3G1W11
public import WitsBounds.JointK3G1W12
public import WitsBounds.JointK3G1W13
public import WitsBounds.JointK3G1W14
public import WitsBounds.JointK3G1W15
public import WitsBounds.JointK3G1W16
public import WitsBounds.JointK3G1W17
public import WitsBounds.JointK3G1W18
public import WitsBounds.JointK3G1W19
public import WitsBounds.JointK3G1W20
public import WitsBounds.JointK3G1W21
public import WitsBounds.JointK3G1W22
public import WitsBounds.JointK3G1W23
public import WitsBounds.JointK3G1W24
public import WitsBounds.JointK3G1W25
public import WitsBounds.JointK3G1W26
public import WitsBounds.JointK3G1W27
public import WitsBounds.Select43
@[expose] public section
#k3g1vec_layer 54 53
#k3g1vec_layer 53 58
#k3g1vec_layer 52 57
#k3g1vec_layer 51 56
#k3g1vec_layer 50 54
#k3g1vec_layer 49 53
#k3g1vec_layer 48 52
#k3g1vec_layer 47 51
#k3g1vec_layer 46 50
#k3g1vec_layer 45 48
#k3g1vec_layer 44 47
#k3g1vec_layer 43 45
#k3g1vec_layer 42 44
#k3g1vec_layer 41 43
#k3g1vec_layer 40 41
#k3g1vec_layer 39 40
#k3g1vec_layer 38 39
#k3g1vec_layer 37 38
#k3g1vec_layer 36 37
#k3g1vec_layer 35 36
#k3g1vec_layer 34 35
#k3g1vec_layer 33 34
#k3g1vec_layer 32 34
#k3g1vec_layer 31 33
#k3g1vec_layer 30 33
#k3g1vec_layer 29 32
#k3g1vec_layer 28 31
#k3g1vec_layer 27 30
#k3g1vec_layer 26 30
#k3g1vec_layer 25 29
#k3g1vec_layer 24 27
#k3g1vec_layer 23 26
#k3g1vec_layer 22 25
#k3g1vec_layer 21 23
#k3g1vec_layer 20 21
#k3g1vec_layer 19 19
#k3g1vec_layer 18 17
#k3g1vec_layer 17 15
#k3g1vec_layer 16 13
#k3g1vec_layer 15 12
#k3g1vec_layer 14 10
#k3g1vec_layer 13 9
#k3g1vec_layer 12 7
#k3g1vec_layer 11 7
#k3g1vec_layer 10 6
#k3g1vec_layer 9 5
#k3g1vec_layer 8 5
#k3g1vec_layer 7 4
#k3g1vec_layer 6 3
#k3g1vec_layer 5 2
#k3g1vec_layer 4 1
#k3g1vec_layer 3 1
#k3g1vec_layer 2 1
#k3g1vec_layer 1 1
#k3g1vec_layer 0 1
namespace ContactsV3.Row.FewK3G1P0.Fleet.V4
open ContactsV3.Row.Compact3.Vec
theorem allFour : AllY (Q4 0) NT0 := by
  have h := layer55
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
end ContactsV3.Row.FewK3G1P0.Fleet.V4
open Four.Row ContactsV3.Row.Compact3 ContactsV3.Row.Compact3.Vec
namespace ContactsV3.Row.FewK3G1P0.Fleet
theorem compactRoot (xs : List Nat) (p : Four.Row.Legal grid 0 [] xs) :
    31262246407 ≤ ContactsV3.Row.cost grid links 0 [] xs := by
  exact top4 (g := grid) (l := links) (j := 0) (goal := 31262246407)
    (t := _root_.ContactsV3.Row.FewK3G1P0.Fleet.V4.NT0) (fun k => (_root_.ContactsV3.Row.FewK3G1P0.Fleet.V4.allFour k).1.2)
    (by decide +kernel) (by decide +kernel) xs p
end ContactsV3.Row.FewK3G1P0.Fleet
