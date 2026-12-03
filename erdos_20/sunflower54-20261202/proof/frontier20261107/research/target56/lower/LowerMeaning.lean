import LowerInput
namespace VerifiedWitness

private theorem pair_iff (a : Nat) (xs : List Nat) :
    pairsWith a xs = true ↔ xs.Pairwise (fun b c => acceptable a b c = true) := by
  induction xs with
  | nil => simp [pairsWith]
  | cons b bs ih => simp [pairsWith, List.pairwise_cons, ih]

/-- Each row precedes a list whose ordered pairs must form valid triples with it. -/
def OrderedFree : List Nat → Prop
  | [] => True
  | a :: xs => xs.Pairwise (fun b c => acceptable a b c = true) ∧ OrderedFree xs

theorem meaning (xs : List Nat) : everyTriple xs = true ↔ OrderedFree xs := by
  induction xs with
  | nil => simp [everyTriple, OrderedFree]
  | cons a as ih => simp [everyTriple, OrderedFree, pair_iff, ih]

theorem supplied_family :
    rows.length = 54 ∧ rows.Nodup ∧ (∀ m ∈ rows, fourUniform m = true) ∧ OrderedFree rows := by
  rcases witnessChecks with ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨h₁,h₂,List.all_eq_true.mp h₃,(meaning rows).mp h₄⟩

end VerifiedWitness
#print axioms VerifiedWitness.supplied_family
