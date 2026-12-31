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

namespace Joint9
variable {W K R Y : Type}

def Permitted (a : W → K) (ok : W → Y → Prop) (k : K) (y : Y) : Prop :=
  ∀ x, a x = k → ok x y

theorem withdrawal (a : W → K) (project : K → R) (ok : W → Y → Prop)
    (k : K) (y : Y) (new : Permitted (fun x => project (a x)) ok (project k) y) :
    Permitted a ok k y := by
  intro x h
  exact new x (congrArg project h)

theorem invalidate (a : W → K) (project : K → R) (ok : W → Y → Prop)
    (k : K) (y : Y) (w : W) (same : project (a w) = project k)
    (rejects : ¬ ok w y) :
    ¬ Permitted (fun x => project (a x)) ok (project k) y := by
  intro h
  exact rejects (h w same)

example (a : W → K) (project : K → R) (ok : W → Y → Prop) (k : K) (y : Y)
    (h : ∀ w, project (a w) = project k → ok w y) :
    ∀ w, a w = k → ok w y := withdrawal a project ok k y h

theorem continuation {P S T : Type} (f : P → S → Y) (state : P → T)
    (resume : T → S → Y)
    (spec : ∀ p s, resume (state p) s = f p s)
    (p q : P) (same : state p = state q) : ∀ s, f p s = f q s := by
  intro s
  rw [← spec p s, ← spec q s, same]

#print axioms Joint9.withdrawal
#print axioms Joint9.invalidate
#print axioms Joint9.continuation
end Joint9
