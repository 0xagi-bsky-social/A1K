import FullShore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace FourSetCredit
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

def coefficient (j : ℕ) : ℕ := 3 + (if j = 1 then 3 else 0) - (if j = 3 then 1 else 0)

def credit (A B : Finset α) (x : α) : ℕ :=
  if x ∈ B then coefficient (A ∩ B).card else 0

theorem pair_credit (A B : Finset α) (a4 : A.card = 4) (b4 : B.card = 4) :
    (∑ x ∈ A, credit A B x) =
      (if Disjoint A B then 0 else 6) + (if A = B then 6 else 0) := by
  classical
  have split : (∑ x ∈ A, credit A B x) = (A ∩ B).card * coefficient (A ∩ B).card := by
    unfold credit
    rw [← Finset.sum_filter]
    have eq : A.filter (fun x => x ∈ B) = A ∩ B := by ext x; simp
    simp [eq]
  rw [split]
  by_cases ab : A = B
  · subst B
    have ne : A ≠ ∅ := (Finset.card_ne_zero.mp (by omega : A.card ≠ 0)).ne_empty
    simp [ne,a4,coefficient]
  by_cases dis : Disjoint A B
  · simp [Finset.disjoint_iff_inter_eq_empty.mp dis,dis,ab]
  have nz : (A ∩ B).card ≠ 0 := by
    intro hz
    exact dis (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz))
  have leA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have lt : (A ∩ B).card < 4 := by
    by_contra h
    have h1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact ab (h1.symm.trans h2)
  have vals : (A ∩ B).card = 1 ∨ (A ∩ B).card = 2 ∨ (A ∩ B).card = 3 := by omega
  rcases vals with z|z|z <;> simp [z,dis,ab,coefficient]

theorem row_credit (F : Finset (Finset α)) (A : Finset α) (hA : A ∈ F)
    (uniform : ∀ B ∈ F, B.card = 4) :
    (∑ x ∈ A, ∑ B ∈ F, credit A B x) = 6 * (F.card + 1 - (FourSetShore.nbr F A).card) := by
  classical
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_congr rfl (fun B hB => pair_credit A B (uniform A hA) (uniform B hB))]
  rw [Finset.sum_add_distrib]
  have hits : (∑ B ∈ F, if Disjoint A B then 0 else 6) = (F.filter (fun B => ¬ Disjoint A B)).card * 6 := by
    calc
      _ = ∑ B ∈ F, if ¬ Disjoint A B then 6 else 0 := by
        apply Finset.sum_congr rfl; intro B hb; by_cases h : Disjoint A B <;> simp [h]
      _ = _ := by rw [← Finset.sum_filter]; simp
  have counts := Finset.filter_card_add_filter_neg_card_eq_card (s := F) (p := fun B => Disjoint A B)
  rw [hits]
  have self : (∑ B ∈ F, if A = B then 6 else 0) = 6 := by simp [hA]
  rw [self]
  unfold FourSetShore.nbr
  omega

#print axioms pair_credit
#print axioms row_credit
end FourSetCredit
