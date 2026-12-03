import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

namespace FourSetGraph

/-- A graph with a sufficiently small total degree deficit has an edge from a
maximum-degree vertex to a vertex within one unit of the same ceiling. -/
theorem full_meets_near {V : Type*} [DecidableEq V] (s : Finset V)
    (nbr : V → Finset V) (k : ℕ) (inside : ∀ x ∈ s, nbr x ⊆ s)
    (cap : ∀ x ∈ s, (nbr x).card ≤ k)
    (indep : ∀ f ⊆ s, (∀ x ∈ f, ∀ y ∈ f, x ≠ y → y ∉ nbr x) → f.card ≤ k)
    (budget : (∑ x ∈ s, (k - (nbr x).card)) < s.card) :
    ∃ x ∈ s, ∃ y ∈ nbr x, (nbr x).card = k ∧ k ≤ (nbr y).card + 1 := by
  classical
  let f := s.filter (fun x => (nbr x).card = k)
  have fs : f ⊆ s := Finset.filter_subset _ _
  have zero : f.Nonempty := by
    by_contra empty
    have h : ∀ x ∈ s, 1 ≤ k - (nbr x).card := by
      intro x hx
      have cx := cap x hx
      have ne : (nbr x).card ≠ k := fun e => empty ⟨x, Finset.mem_filter.mpr ⟨hx,e⟩⟩
      omega
    have hh := Finset.sum_le_sum h
    simp at hh
    omega
  by_contra contra
  have no : ∀ x ∈ f, ∀ y ∈ nbr x, (nbr y).card + 1 < k := by
    intro x hx y hy
    obtain ⟨xs, xd⟩ := Finset.mem_filter.mp hx
    by_contra h
    exact contra ⟨x,xs,y,hy,xd,by omega⟩
  have fc : f.card ≤ k := by
    apply indep f fs
    intro x hx y hy _ hit
    have a := no x hx y hit
    have b := (Finset.mem_filter.mp hy).2
    omega
  obtain ⟨x,hx⟩ := zero
  obtain ⟨xs,xd⟩ := Finset.mem_filter.mp hx
  let low := s \ f
  have members : nbr x ⊆ low := by
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨inside x xs hy,?_⟩
    intro yf
    have a := no x hx y hy
    have b := (Finset.mem_filter.mp yf).2
    omega
  have base (y : V) (hy : y ∈ s) :
      (if y ∈ low then 1 else 0) + (if y ∈ nbr x then 1 else 0) ≤ k - (nbr y).card := by
    by_cases h : y ∈ nbr x
    · have hl := members h
      have a := no x hx y h
      simp [h,hl]
      omega
    · by_cases hl : y ∈ low
      · have nf := (Finset.mem_sdiff.mp hl).2
        have ne : (nbr y).card ≠ k := fun eq => nf (Finset.mem_filter.mpr ⟨hy,eq⟩)
        have cy := cap y hy
        simp [h,hl]
        omega
      · simp [h,hl]
  have sums := Finset.sum_le_sum base
  rw [Finset.sum_add_distrib] at sums
  have lowSub : low ⊆ s := Finset.sdiff_subset
  have count (a : Finset V) (ha : a ⊆ s) :
      (∑ y ∈ s, if y ∈ a then (1 : ℕ) else 0) = a.card := by
    rw [← Finset.sum_filter]
    have hf : s.filter (fun y => y ∈ a) = a := by
      ext y
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨ha h,h⟩⟩
    simp [hf]
  rw [count low lowSub, count (nbr x) (inside x xs), xd] at sums
  have part : low.card = s.card - f.card := Finset.card_sdiff_of_subset fs
  have bound := Finset.card_le_card fs
  omega

end FourSetGraph
#print axioms FourSetGraph.full_meets_near
