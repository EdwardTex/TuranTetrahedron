import Std
namespace Directions

-- Array entries correspond to the orientations of the six unordered
-- pairs. A word plus one bit per pair describes a completed tournament.
def pairs := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def arcs (mask : Nat) := pairs.zipIdx.map fun (p,i) =>
  if mask.testBit i then p else (p.2,p.1)
def targets (mask i : Nat) := ((arcs mask).filter (fun p => p.1 == i)).map Prod.snd
def subtype (m n i : Nat) := ((targets m i).filter (fun j => (targets n i).contains j)).length

-- For this finite check a tournament is used for each time slot.
-- A time-independent forced direction consumes one arc in each.
-- Merely having both early and late targets does not require each
-- individual tournament to have all degrees positive. See the report.
def possible (m n : Nat) :=
  (List.range 4).all (fun i => (targets m i).length + (targets n i).length >= 2) &&
  subtype m n 0 >= 2 && subtype m n 1 >= 2 &&
  (arcs m).contains (0,1) && (arcs n).contains (0,1) &&
  (arcs m).contains (0,2) && (arcs n).contains (0,2)

def desired (m : Nat) := [(0,1),(0,2),(1,2),(1,3),(2,3),(3,0)].all
  fun p => (arcs m).contains p
def allowed := (List.range 64).filter fun m =>
  (arcs m).contains (0,1) && (arcs m).contains (0,2) &&
  (arcs m).contains (1,2) && (arcs m).contains (1,3)

theorem two : (allowed.all fun m => allowed.all fun n =>
    !(possible m n) || (desired m && desired n)) = true := by decide +kernel
end Directions
#print axioms Directions.two
