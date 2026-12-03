import Lean

namespace DoubledTriples

def blocks : List Nat := [35,38,44,56,49,11,13,21,22,26]

def traceTest (retained : List Nat) (s : Nat) : Bool :=
  retained.any (fun t => s &&& t == t) ||
    retained.any (fun a => retained.any (fun b =>
      a != b && (a &&& b == a &&& s) && (a &&& b == b &&& s)))

def table : Bool := blocks.all (fun a => blocks.all (fun b =>
  (a == b) || (List.range 64).all (fun s =>
    s == 0 || s == a || s == b || traceTest (blocks.filter (fun x => x != a && x != b)) s)))

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000 in
theorem omission_table : table = true := by decide

end DoubledTriples
#print axioms DoubledTriples.omission_table
