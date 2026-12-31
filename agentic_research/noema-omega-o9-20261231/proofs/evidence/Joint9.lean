namespace Joint9
variable {W K Y : Type}

def Safe (key : W → K) (ok : W → Y → Prop) (d : K → Y) :=
  ∀ w, ok w (d (key w))

theorem transfer (a : W → K) (b : W → Y) (d : K → Y)
    (exact : ∀ w, d (a w) = b w) (x y : W) (same : a x = a y) :
    b x = b y := by
  rw [← exact x, ← exact y, same]

theorem block (a : W → K) (ok : W → Y → Prop) (k : K)
    (fails : ∀ y, ∃ x, a x = k ∧ ¬ ok x y) :
    ¬ ∃ d, Safe a ok d := by
  rintro ⟨d, hd⟩
  obtain ⟨x,hk,hn⟩ := fails (d k)
  have h := hd x
  rw [hk] at h
  exact hn h

example (a : W → K) (ok : W → Y → Prop) (k : K)
    (p : ∀ y, ∃ x, a x = k ∧ ¬ ok x y) :
    ¬ ∃ d : K → Y, ∀ w, ok w (d (a w)) :=
  block a ok k p
#print axioms Joint9.transfer
#print axioms Joint9.block
end Joint9
