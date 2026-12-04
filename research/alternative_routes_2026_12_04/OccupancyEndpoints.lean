import Std

namespace Erdos708.OccupancyEndpoints

def margin : Rat := 1 + 1/4096

def smallHighMass (a : Rat) : Rat :=
  (1+a)*(1-(a+41/100)/3)

def lowUnitMass (a : Rat) : Rat :=
  (1+a)*(1-47*a/100)

def correction (a : Rat) : Rat :=
  ((1+a)*(129/100-a)/3)^2/(2*(13/30))

theorem largeLowMass : margin < (1+5/4+(5/4-7/10)^2/2)*(13/30) := by
  decide +kernel

theorem smallHighMassEndpoints :
    margin < smallHighMass (109/100) ∧ margin < smallHighMass (5/4) := by
  decide +kernel

theorem lowUnitMassEndpoints :
    margin < lowUnitMass (4/5)-correction 1 ∧
    margin < lowUnitMass 1-correction 1 := by
  decide +kernel

theorem upperEdgeEndpoints :
    margin < smallHighMass 1-correction 1 ∧
    margin < smallHighMass (5/4)-correction (5/4) := by
  decide +kernel

#print axioms largeLowMass
#print axioms smallHighMassEndpoints
#print axioms lowUnitMassEndpoints
#print axioms upperEdgeEndpoints
end Erdos708.OccupancyEndpoints
