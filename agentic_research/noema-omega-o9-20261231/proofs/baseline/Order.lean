import Std
namespace Order8
theorem stable (a b : Int) (i j : Nat) (h : i < j) :
    (0 ≤ b - a) ↔ (a < b ∨ (a = b ∧ i < j)) := by omega

theorem bucket_order (a b d : Int) (i j : Nat) (h : i < j) (pos : 0 < d) :
    (0 ≤ b - a) ↔
    (a / d < b / d ∨ (a / d = b / d ∧ (a < b ∨ (a = b ∧ i < j)))) := by
  have ordered : a ≤ b → a / d ≤ b / d :=
    fun hab => Int.ediv_le_ediv pos hab
  have reverse : b ≤ a → b / d ≤ a / d :=
    fun hba => Int.ediv_le_ediv pos hba
  omega
#print axioms stable
#print axioms bucket_order
end Order8
