import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic

namespace IntersectingDegreeSeven

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

-- A ten-point witness for the point-degree cap seven.
def row (i : Fin 17) : Finset (Fin 10) :=
  match i.val with
  | 0 => {0, 2, 3, 9}
  | 1 => {1, 2, 5, 9}
  | 2 => {3, 6, 7, 9}
  | 3 => {4, 5, 8, 9}
  | 4 => {4, 6, 8, 9}
  | 5 => {5, 7, 8, 9}
  | 6 => {6, 7, 8, 9}
  | 7 => {0, 1, 5, 6}
  | 8 => {1, 2, 5, 6}
  | 9 => {0, 3, 5, 6}
  | 10 => {2, 4, 5, 6}
  | 11 => {0, 1, 4, 7}
  | 12 => {0, 2, 4, 7}
  | 13 => {1, 3, 4, 7}
  | 14 => {0, 2, 3, 8}
  | 15 => {1, 2, 3, 8}
  | _ => {1, 3, 4, 8}


theorem uniform : ∀ i : Fin 17, (row i).card = 4 := by decide

theorem distinct_rows : ∀ i j : Fin 17, i ≠ j → row i ≠ row j := by decide

theorem intersecting : ∀ i j : Fin 17, (row i ∩ row j).Nonempty := by decide

theorem point_degree_le_seven : ∀ x : Fin 10,
    (Finset.univ.filter fun i : Fin 17 => x ∈ row i).card ≤ 7 := by decide

def miss (i j k : Fin 17) : Prop :=
  ¬(row i ∩ row j = row i ∩ row k ∧ row i ∩ row j = row j ∩ row k)

instance (i j k : Fin 17) : Decidable (miss i j k) := by unfold miss; infer_instance

private theorem block0 : ∀ i k : Fin 17, (0 : Fin 17) ≠ i → (0 : Fin 17) ≠ k → i ≠ k → miss 0 i k := by decide
private theorem block1 : ∀ i k : Fin 17, (1 : Fin 17) ≠ i → (1 : Fin 17) ≠ k → i ≠ k → miss 1 i k := by decide
private theorem block2 : ∀ i k : Fin 17, (2 : Fin 17) ≠ i → (2 : Fin 17) ≠ k → i ≠ k → miss 2 i k := by decide
private theorem block3 : ∀ i k : Fin 17, (3 : Fin 17) ≠ i → (3 : Fin 17) ≠ k → i ≠ k → miss 3 i k := by decide
private theorem block4 : ∀ i k : Fin 17, (4 : Fin 17) ≠ i → (4 : Fin 17) ≠ k → i ≠ k → miss 4 i k := by decide
private theorem block5 : ∀ i k : Fin 17, (5 : Fin 17) ≠ i → (5 : Fin 17) ≠ k → i ≠ k → miss 5 i k := by decide
private theorem block6 : ∀ i k : Fin 17, (6 : Fin 17) ≠ i → (6 : Fin 17) ≠ k → i ≠ k → miss 6 i k := by decide
private theorem block7 : ∀ i k : Fin 17, (7 : Fin 17) ≠ i → (7 : Fin 17) ≠ k → i ≠ k → miss 7 i k := by decide
private theorem block8 : ∀ i k : Fin 17, (8 : Fin 17) ≠ i → (8 : Fin 17) ≠ k → i ≠ k → miss 8 i k := by decide
private theorem block9 : ∀ i k : Fin 17, (9 : Fin 17) ≠ i → (9 : Fin 17) ≠ k → i ≠ k → miss 9 i k := by decide
private theorem block10 : ∀ i k : Fin 17, (10 : Fin 17) ≠ i → (10 : Fin 17) ≠ k → i ≠ k → miss 10 i k := by decide
private theorem block11 : ∀ i k : Fin 17, (11 : Fin 17) ≠ i → (11 : Fin 17) ≠ k → i ≠ k → miss 11 i k := by decide
private theorem block12 : ∀ i k : Fin 17, (12 : Fin 17) ≠ i → (12 : Fin 17) ≠ k → i ≠ k → miss 12 i k := by decide
private theorem block13 : ∀ i k : Fin 17, (13 : Fin 17) ≠ i → (13 : Fin 17) ≠ k → i ≠ k → miss 13 i k := by decide
private theorem block14 : ∀ i k : Fin 17, (14 : Fin 17) ≠ i → (14 : Fin 17) ≠ k → i ≠ k → miss 14 i k := by decide
private theorem block15 : ∀ i k : Fin 17, (15 : Fin 17) ≠ i → (15 : Fin 17) ≠ k → i ≠ k → miss 15 i k := by decide
private theorem block16 : ∀ i k : Fin 17, (16 : Fin 17) ≠ i → (16 : Fin 17) ≠ k → i ≠ k → miss 16 i k := by decide

theorem sunflower_free (i j k : Fin 17) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : miss i j k := by
  fin_cases i
  · exact block0 j k a b c
  · exact block1 j k a b c
  · exact block2 j k a b c
  · exact block3 j k a b c
  · exact block4 j k a b c
  · exact block5 j k a b c
  · exact block6 j k a b c
  · exact block7 j k a b c
  · exact block8 j k a b c
  · exact block9 j k a b c
  · exact block10 j k a b c
  · exact block11 j k a b c
  · exact block12 j k a b c
  · exact block13 j k a b c
  · exact block14 j k a b c
  · exact block15 j k a b c
  · exact block16 j k a b c

#print axioms uniform
#print axioms distinct_rows
#print axioms intersecting
#print axioms point_degree_le_seven
#print axioms sunflower_free

end IntersectingDegreeSeven
