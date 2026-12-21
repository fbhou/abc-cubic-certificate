import ABC3.TwelveSheet
namespace ABC3.Twelve.FiniteCost
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def coeff2 : Factors := ⟨2,[0,0,1,1,3,3,4,4,7,7,8,8,10,10,11,11,15,15,16,16,18,18,19,19,22,22,23,23,25,25,26,26,31,31,32,32,34,34,35,35,38,38],
[(⟨0,0⟩,⟨0,0⟩),
(⟨120,30⟩,⟨150,45⟩),
(⟨240,90⟩,⟨300,105⟩),
(⟨360,30⟩,⟨450,45⟩),
(⟨480,150⟩,⟨600,195⟩),
(⟨600,150⟩,⟨750,225⟩)]⟩
theorem checked2 : coeff2.checked := by decide +kernel

def coeff3 : Factors := ⟨3,[0,0,0,1,1,1,2,2,2,4,4,4,5,5,5,6,6,6,8,8,8,9,9,9,10,10,10,13,13,13,14,14,14,15,15,15,17,17,17,18,18,18],
[(⟨0,0⟩,⟨0,0⟩),
(⟨60,0⟩,⟨60,0⟩),
(⟨180,60⟩,⟨180,30⟩),
(⟨240,120⟩,⟨240,60⟩),
(⟨300,60⟩,⟨300,60⟩),
(⟨480,120⟩,⟨420,90⟩)]⟩
theorem checked3 : coeff3.checked := by decide +kernel

def factors (p : Nat) := if p=2 then coeff2 else coeff3
def mask (r : Shift) : Bool := transTest r.input r.translated && r.test coeff2 && r.test coeff3
structure Checked where
  info : Shift
  valid : mask info
def tab1_0 : Shift := ⟨1,0,[1],[1]⟩
theorem rec1_0 : mask tab1_0 := by decide +kernel
def tab1_1 : Shift := ⟨1,1,[13,11],[24,11]⟩
theorem rec1_1 : mask tab1_1 := by decide +kernel
def tab1_2 : Shift := ⟨1,2,[325,1150,253],[1728,1656,253]⟩
theorem rec1_2 : mask tab1_2 := by decide +kernel
def tab1_3 : Shift := ⟨1,3,[2405,19425,17871,1771],[41472,60480,23184,1771]⟩
theorem rec1_3 : mask tab1_3 := by decide +kernel
def tab1_4 : Shift := ⟨1,4,[16835,243460,511266,211876,11891],[995328,1949184,1218240,259440,11891]⟩
theorem rec1_4 : mask tab1_4 := by decide +kernel
def tab1_5 : Shift := ⟨1,5,[1026935,23303525,87621254,82884970,19452595,701569],[214990848,528519168,460007424,167711040,22960440,701569]⟩
theorem rec1_5 : mask tab1_5 := by decide +kernel
def verified1 : List Checked := [
⟨tab1_0,rec1_0⟩, ⟨tab1_1,rec1_1⟩, ⟨tab1_2,rec1_2⟩, ⟨tab1_3,rec1_3⟩, ⟨tab1_4,rec1_4⟩, ⟨tab1_5,rec1_5⟩]
def tab5_0 : Shift := ⟨5,0,[1],[1]⟩
theorem rec5_0 : mask tab5_0 := by decide +kernel
def tab5_1 : Shift := ⟨5,1,[17,7],[24,7]⟩
theorem rec5_1 : mask tab5_1 := by decide +kernel
def verified5 : List Checked := [
⟨tab5_0,rec5_0⟩, ⟨tab5_1,rec5_1⟩]
def checked : Nat → List Checked
 | 1 => verified1
 | 5 => verified5
 | _ => []
def translated (j i : Nat) := (checked j)[i]?.getD ⟨tab1_0,rec1_0⟩
end ABC3.Twelve.FiniteCost
