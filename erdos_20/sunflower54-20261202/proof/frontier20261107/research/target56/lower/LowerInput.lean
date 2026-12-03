import Init
namespace VerifiedWitness
def rows : List Nat := [15, 23, 43, 51, 29, 57, 46, 54, 60, 197, 325, 389, 225, 353, 417, 228, 356, 420, 202, 330, 210, 338, 394, 402, 216, 344, 408, 7680, 11776, 22016, 26112, 14848, 29184, 23552, 27648, 30720, 100864, 166400, 199168, 115200, 180736, 213504, 116736, 182272, 215040, 103424, 168960, 107520, 173056, 201728, 205824, 110592, 176128, 208896]
def fourUniform (m : Nat) : Bool :=
  m < 2^18 && ((List.range 18).filter (fun i => m.testBit i)).length == 4
def acceptable (a b c : Nat) : Bool :=
  (a &&& b) != (a &&& c) || (a &&& c) != (b &&& c)
def pairsWith (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => bs.all (acceptable a b) && pairsWith a bs
def everyTriple : List Nat → Bool
  | [] => true
  | a :: rest => pairsWith a rest && everyTriple rest
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
theorem witnessChecks : rows.length = 54 ∧ rows.Nodup ∧
    rows.all fourUniform = true ∧ everyTriple rows = true := by decide
end VerifiedWitness
#print axioms VerifiedWitness.witnessChecks
