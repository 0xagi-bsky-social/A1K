import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

namespace FourSetPeaks

variable {α : Type*} [DecidableEq α]

def share (P : Finset α) (F : Finset (Finset α)) (x : α) : ℕ :=
  ∑ A ∈ F, if x ∈ A then 12 / (P ∩ A).card else 0

theorem shares_le (P : Finset α) (F : Finset (Finset α)) :
    ∑ x ∈ P, share P F x ≤ F.card * 12 := by
  classical
  unfold share
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _A ∈ F, 12 := by
      apply Finset.sum_le_sum
      intro A _
      rw [← Finset.sum_filter]
      have hf : P.filter (fun x => x ∈ A) = P ∩ A := by ext; simp
      rw [hf]
      simp only [Finset.sum_const]
      change (P ∩ A).card * (12 / (P ∩ A).card) ≤ 12
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    _ = _ := by simp

theorem exists_small_share (P : Finset α) (F : Finset (Finset α)) (hP : P.Nonempty) :
    ∃ x ∈ P, P.card * share P F x ≤ F.card * 12 := by
  classical
  by_contra! h
  have lt := Finset.sum_lt_sum_of_nonempty hP h
  simp only [Finset.sum_const, ← Finset.mul_sum] at lt
  change P.card * (F.card * 12) < P.card * (∑ x ∈ P, share P F x) at lt
  exact (not_lt_of_ge (Nat.mul_le_mul_left P.card (shares_le P F))) lt

end FourSetPeaks
#print axioms FourSetPeaks.shares_le
#print axioms FourSetPeaks.exists_small_share
